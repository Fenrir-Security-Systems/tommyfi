#!/bin/bash

SCRIPT_DIR="$( cd "$(dirname "${BASH_SOURCE[0]}")" & pwd)"
DATA_DIR="$SCRIPT_DIR/tommyfi_data"
FAVOURITES_DB="$DATA_DIR/favourites.csv"
USERS_DB="$DATA_DIR/users.csv"
PLAYLISTS_ROOT="$DATA_DIR/playlists"
EQ_DIR="$SCRIPT_DIR/eq_profiles"
YT_SEARCH="$SCRIPT_DIR/ytsearch.sh"
NOWPLAYING_UI="$SCRIPT_DIR/nowplaying_ui.py"
TOMMYFI_TUI="$SCRIPT_DIR/tommyfi_tui.py"
BEATS_UI="$SCRIPT_DIR/beatmaker_ui.py"
MIXER_UI="$SCRIPT_DIR/mixer_ui.py"

if [[ "${1:-}" == "--mixer" ]]; then
    shift
    exec python3 "$MIXER_UI" "$@"
fi
if [[ "${1:-}" == "--beats" ]]; then
    shift
    exec python3 "$BEATS_UI" "$@"
fi
if [[ "${1:-}" != "--cli" && -t 0 && -t 1 && -f "$TOMMYFI_TUI" ]] && command -v python3 >/dev/null 2>&1; then
    exec python3 "$TOMMYFI_TUI" "$@"
fi
if [[ "${1:-}" == "--cli" ]]; then
    shift
fi
HISTORY_FILE=""
EQ_STATE_FILE=""
ACTIVE_EQ="off"
ACTIVE_EQ_AF=""
USERNAME=""
USER_ROLE="user"
LAST_ADDED_TITLE=""
LAST_ADDED_URL=""
PICKED_TITLE=""
PICKED_URL=""
CREATED_PL_NAME=""
MPV_REASON_LUA=""
LAST_END_REASON=""
LAST_MPV_RC=0
PENDING_ACTION=""
NEXT_YT_TITLE=""
NEXT_YT_URL=""

declare -A playlist
declare -A AUTOPLAY_SEEN
declare -a AUTOPLAY_QUEUE_TITLES
declare -a AUTOPLAY_QUEUE_URLS

cleanup_tmp() {
    if [[ -n "$MPV_REASON_LUA" && -f "$MPV_REASON_LUA" ]]; then
        rm -f "$MPV_REASON_LUA"
    fi
}
trap cleanup_tmp EXIT

init_mpv_lua() {
    if [[ -n "$MPV_REASON_LUA" && -f "$MPV_REASON_LUA" ]]; then
        return 0
    fi
    MPV_REASON_LUA="$(mktemp "${TMPDIR:-/tmp}/tommyfi_reason.XXXXXX.lua")"
    cat > "$MPV_REASON_LUA" << 'EOF'
local reason_file = mp.get_opt("tommyfi_reason")
local override_reason = nil

local function write_reason(r)
    if not reason_file or reason_file == "" then return end
    local f = io.open(reason_file, "w")
    if f then
        f:write(r)
        f:close()
    end
end

local function skip_track(direction)
    override_reason = direction
    write_reason(direction)
    mp.command("quit")
end

mp.add_forced_key_binding("n", "tommyfi-next", function() skip_track("next") end)
mp.add_forced_key_binding(">", "tommyfi-next-gt", function() skip_track("next") end)
mp.add_forced_key_binding("b", "tommyfi-prev", function() skip_track("prev") end)
mp.add_forced_key_binding("<", "tommyfi-prev-lt", function() skip_track("prev") end)

mp.register_event("end-file", function(e)
    write_reason(override_reason or e.reason or "unknown")
end)
EOF
}

load_songs() {
    playlist=()
    mkdir -p "$DATA_DIR"
    [[ -f "$FAVOURITES_DB" ]] || touch "$FAVOURITES_DB"
    while IFS=';' read -r id title url; do
        if [[ -n "$title" && -n "$url" ]]; then
            playlist["$title"]="$url"
        fi
    done < "$FAVOURITES_DB"
}

extract_yt_id() {
    local u=$1
    if [[ "$u" =~ [?\&]v=([A-Za-z0-9_-]{11}) ]]; then
        printf '%s' "${BASH_REMATCH[1]}"
    elif [[ "$u" =~ youtu\.be/([A-Za-z0-9_-]{11}) ]]; then
        printf '%s' "${BASH_REMATCH[1]}"
    fi
}

add_track_to_csv() {
    local csv_file=$1
    local song_name=${2//;/ }
    song_name=${song_name//$'\t'/ }
    song_name=${song_name//$'\r'/}
    song_name=${song_name//$'\n'/}
    local song_url=${3//$'\t'/ }
    song_url=${song_url//$'\r'/}
    song_url=${song_url//$'\n'/}

    LAST_ADDED_TITLE=""
    LAST_ADDED_URL=""

    if [[ -z "$song_name" || -z "$song_url" ]]; then
        return 1
    fi

    mkdir -p "$(dirname "$csv_file")"
    [[ -f "$csv_file" ]] || touch "$csv_file"

    local target_yt_id existing_yt_id
    target_yt_id="$(extract_yt_id "$song_url")"

    local max_id=0
    local found=0
    local id title url
    while IFS=';' read -r id title url || [[ -n "$id$title$url" ]]; do
        if [[ "$id" =~ ^[0-9]+$ ]] && (( id > max_id )); then
            max_id=$id
        fi
        [[ -n "$title" || -n "$url" ]] || continue
        if [[ "$title" == "$song_name" ]]; then
            found=1
        elif [[ -n "$url" && "$url" == "$song_url" ]]; then
            found=1
        elif [[ -n "$target_yt_id" && -n "$url" ]]; then
            existing_yt_id="$(extract_yt_id "$url")"
            if [[ -n "$existing_yt_id" && "$existing_yt_id" == "$target_yt_id" ]]; then
                found=1
            fi
        fi
    done < "$csv_file"

    if (( found )); then
        return 2
    fi

    local new_id=$((max_id + 1))
    printf '%s;%s;%s\n' "$new_id" "$song_name" "$song_url" >> "$csv_file"
    LAST_ADDED_TITLE="$song_name"
    LAST_ADDED_URL="$song_url"
    return 0
}

add_to_favourites() {
    local rc=0
    add_track_to_csv "$FAVOURITES_DB" "$1" "$2" || rc=$?
    if (( rc == 0 )); then
        playlist["$LAST_ADDED_TITLE"]="$LAST_ADDED_URL"
        printf "Added '%s' to favourites.\n" "$LAST_ADDED_TITLE"
    fi
    return "$rc"
}

build_eq_af() {
    local eq_file=$1
    [[ -f "$eq_file" ]] || return 1
    LC_ALL=C awk -F= '
        function clamp(v) {
            if (v < -12.0) return -12.0
            if (v > 12.0) return 12.0
            return v
        }
        function addf(part) {
            if (chain != "") chain = chain ","
            chain = chain part
        }
        BEGIN {
            freqs[1]=31; freqs[2]=62; freqs[3]=125; freqs[4]=250; freqs[5]=500
            freqs[6]=1000; freqs[7]=2000; freqs[8]=4000; freqs[9]=8000; freqs[10]=16000
            preamp_auto=1; preamp_db=0.0; bs2b=0; loudnorm=0; chain=""
        }
        /^[[:space:]]*($|#)/ { next }
        {
            sub(/\r$/, "")
            key=$1
            val=substr($0, index($0, "=") + 1)
            if (key == "preamp_mode") preamp_auto = (val != "manual")
            else if (key == "preamp_db") preamp_db = clamp(val + 0.0)
            else if (key == "bs2b") bs2b = (val + 0 != 0)
            else if (key == "loudnorm") loudnorm = (val + 0 != 0)
            else if (key == "bands") {
                n = split(val, arr, /[[:space:]]+/)
                for (i = 1; i <= 10 && i <= n; i++) {
                    bands[i] = clamp(arr[i] + 0.0)
                }
            }
        }
        END {
            if (preamp_auto) {
                maxb = 0.0
                for (i = 1; i <= 10; i++) {
                    if (bands[i] > maxb) maxb = bands[i]
                }
                preamp = (maxb > 0.0) ? -maxb : 0.0
            } else {
                preamp = preamp_db
            }
            if (preamp > 0.05 || preamp < -0.05) {
                addf(sprintf("volume=volume=%.2fdB", preamp))
            }
            for (i = 1; i <= 10; i++) {
                g = bands[i]
                if (g > 0.05 || g < -0.05) {
                    addf(sprintf("equalizer=f=%d:t=q:w=1.41:g=%.2f", freqs[i], g))
                }
            }
            if (bs2b) addf("bs2b")
            if (loudnorm) addf("loudnorm")
            if (chain != "") printf "lavfi=[%s]", chain
        }
    ' "$eq_file"
}

load_eq_profile() {
    local requested=$1
    local persist=${2:-1}
    local norm
    norm=$(tr '[:upper:]' '[:lower:]' <<<"$requested" | tr ' -' '__' | tr -cd 'a-z0-9_')

    if [[ -z "$norm" || "$norm" == "off" || "$norm" == "bypass" || "$norm" == "none" ]]; then
        ACTIVE_EQ="off"
        ACTIVE_EQ_AF=""
        if (( persist )) && [[ -n "$EQ_STATE_FILE" ]]; then
            mkdir -p "$(dirname "$EQ_STATE_FILE")"
            printf 'off\n' > "$EQ_STATE_FILE"
        fi
        return 0
    fi

    local eq_file="$EQ_DIR/$norm.eq"
    if [[ ! -f "$eq_file" ]]; then
        printf "EQ profile '%s' not found in %s.\n" "$requested" "$EQ_DIR"
        return 1
    fi

    local af=""
    af="$(build_eq_af "$eq_file")"
    ACTIVE_EQ="$norm"
    ACTIVE_EQ_AF="$af"
    if (( persist )) && [[ -n "$EQ_STATE_FILE" ]]; then
        mkdir -p "$(dirname "$EQ_STATE_FILE")"
        printf '%s\n' "$norm" > "$EQ_STATE_FILE"
    fi
    return 0
}

load_eq_state() {
    local safe_user
    safe_user="$(sanitize_name "$USERNAME")"
    [[ -n "$safe_user" ]] || safe_user="default"
    EQ_STATE_FILE="$DATA_DIR/$safe_user.eq"
    ACTIVE_EQ="off"
    ACTIVE_EQ_AF=""
    if [[ -f "$EQ_STATE_FILE" ]]; then
        local saved=""
        IFS= read -r saved < "$EQ_STATE_FILE" || true
        if [[ -n "$saved" ]]; then
            load_eq_profile "$saved" 0 >/dev/null 2>&1 || { ACTIVE_EQ="off"; ACTIVE_EQ_AF=""; }
        fi
    fi
}

eq_menu() {
    local requested=$1
    if [[ -n "$requested" ]]; then
        if load_eq_profile "$requested" 1; then
            if [[ "$ACTIVE_EQ" == "off" ]]; then
                echo "EQ disabled (bypass)."
            else
                printf "EQ set to '%s'.\n" "$ACTIVE_EQ"
            fi
        fi
        return
    fi

    if [[ ! -d "$EQ_DIR" ]]; then
        printf "EQ directory not found: %s\n" "$EQ_DIR"
        return
    fi

    local -a eq_names=()
    local f name desc marker i=1
    printf '\n=== EQ Profiles (current: %s) ===\n' "$ACTIVE_EQ"
    marker=" "
    [[ "$ACTIVE_EQ" == "off" ]] && marker="*"
    printf ' %s  0) off (bypass)\n' "$marker"

    for f in "$EQ_DIR"/*.eq; do
        [[ -f "$f" ]] || continue
        name="$(basename "$f" .eq)"
        desc="$(sed -n '1s/^#[[:space:]]*tommyfi EQ profile:[[:space:]]*//p' "$f")"
        marker=" "
        [[ "$ACTIVE_EQ" == "$name" ]] && marker="*"
        if [[ -n "$desc" ]]; then
            printf ' %s %2d) %s\n' "$marker" "$i" "$desc"
        else
            printf ' %s %2d) %s\n' "$marker" "$i" "$name"
        fi
        eq_names+=("$name")
        ((i++))
    done

    local pick
    read -r -p "Pick EQ number (or Enter to keep '$ACTIVE_EQ'): " pick
    if [[ -z "$pick" ]]; then
        return
    elif [[ "$pick" == "0" || "$pick" == "off" ]]; then
        load_eq_profile "off" 1
        echo "EQ disabled (bypass)."
    elif [[ "$pick" =~ ^[0-9]+$ ]] && (( pick >= 1 && pick <= ${#eq_names[@]} )); then
        local idx=$((pick - 1))
        if load_eq_profile "${eq_names[$idx]}" 1; then
            printf "EQ set to '%s'.\n" "$ACTIVE_EQ"
        fi
    else
        echo "Invalid EQ selection."
    fi
}

handle_user() {
    read -p "Enter your name (tag): " USERNAME
    HISTORY_FILE="$DATA_DIR/$USERNAME.history"

    local role_from_db=$(grep "^$USERNAME;" "$USERS_DB" | cut -d';' -f2)
    if [[ -n "$role_from_db" ]]; then
        USER_ROLE="$role_from_db"
    else
        USER_ROLE="user"
    fi
    load_eq_state
    echo "Welcome, $USERNAME! Your role is: $USER_ROLE | EQ: $ACTIVE_EQ"
    sleep 1

    mkdir -p "$DATA_DIR"

    if [ -f "$HISTORY_FILE" ]; then
        echo "Welcome back, $USERNAME! Here is your listening history:"
        show_history
    else
        echo "Welcome, $USERNAME! Let's create your listening history."
        touch "$HISTORY_FILE"
    fi
}

show_history() {
    if [[ ! -f "$HISTORY_FILE" || ! -s "$HISTORY_FILE" ]]; then
        echo "Your listening history is empty."
        return
    fi

    local -a h_titles=()
    local -a h_urls=()
    local i=1
    local raw_line h_title h_url tag

    while IFS= read -r raw_line || [[ -n "$raw_line" ]]; do
        [[ -n "$raw_line" ]] || continue
        if [[ "$raw_line" == *$'\t'* ]]; then
            h_title="${raw_line%%$'\t'*}"
            h_url="${raw_line#*$'\t'}"
            tag="yt"
            if [[ -n "${playlist[$h_title]+x}" && "${playlist[$h_title]}" == "$h_url" ]]; then
                tag="fav"
            fi
        else
            h_title="$raw_line"
            h_url="${playlist[$h_title]:-}"
            if [[ -n "$h_url" ]]; then
                tag="fav"
            else
                tag="no url"
            fi
        fi

        printf '%2d) %s [%s]\n' "$i" "$h_title" "$tag"
        h_titles+=("$h_title")
        h_urls+=("$h_url")
        ((i++))
    done < "$HISTORY_FILE"

    if [[ "${#h_titles[@]}" -eq 0 ]]; then
        echo "Your listening history is empty."
        return
    fi

    local pick
    read -r -p "Enter the number of a song to play, or press Enter to continue: " pick
    if [[ "$pick" =~ ^[0-9]+$ ]] && (( pick >= 1 && pick <= ${#h_titles[@]} )); then
        local idx=$((pick - 1))
        if [[ -n "${h_urls[$idx]}" ]]; then
            autoplay_from_track "${h_titles[$idx]}" "${h_urls[$idx]}"
        else
            echo "No saved URL for '${h_titles[$idx]}' (old history entry)."
            read -r -p "Search YouTube for it instead? [y/N]: " ans
            if [[ "$ans" == "y" || "$ans" == "Y" ]]; then
                online_search "${h_titles[$idx]}"
            fi
        fi
    fi
}

update_history() {
    local song_name=${1//$'\t'/ }
    local song_url=${2//$'\t'/ }
    song_name=${song_name//$'\r'/}
    song_url=${song_url//$'\r'/}

    local tmp_file="$HISTORY_FILE.tmp"
    local entry="$song_name"
    if [[ -n "$song_url" ]]; then
        entry="${song_name}"$'\t'"${song_url}"
    fi

    {
        printf '%s\n' "$entry"
        if [[ -f "$HISTORY_FILE" ]]; then
            local raw_line old_title old_url
            local count=1
            while IFS= read -r raw_line || [[ -n "$raw_line" ]]; do
                [[ -n "$raw_line" ]] || continue
                if [[ "$raw_line" == *$'\t'* ]]; then
                    old_title="${raw_line%%$'\t'*}"
                    old_url="${raw_line#*$'\t'}"
                else
                    old_title="$raw_line"
                    old_url=""
                fi
                # Exact string dedupe (safe for titles with (), [], *, unicode)
                [[ "$old_title" == "$song_name" ]] && continue
                [[ -n "$song_url" && -n "$old_url" && "$old_url" == "$song_url" ]] && continue
                printf '%s\n' "$raw_line"
                ((count++))
                if (( count >= 20 )); then
                    break
                fi
            done < "$HISTORY_FILE"
        fi
    } > "$tmp_file" && mv "$tmp_file" "$HISTORY_FILE"
}

play_url() {
    local song_title=$1
    local song_url=$2
    local play_context=${3:-""}
    local reason_file=""
    local action_file=""
    local mpv_rc=0
    LAST_END_REASON=""
    LAST_MPV_RC=0
    PENDING_ACTION=""

    init_mpv_lua
    reason_file="$(mktemp "${TMPDIR:-/tmp}/tommyfi_end.XXXXXX")"
    action_file="$(mktemp "${TMPDIR:-/tmp}/tommyfi_act.XXXXXX")"

    if [[ -t 0 && -t 1 && -f "$NOWPLAYING_UI" ]] && command -v python3 >/dev/null 2>&1; then
        local pl_dir
        pl_dir="$(get_playlists_dir)"
        local -a ui_args=(
            --title "$song_title"
            --url "$song_url"
            --eq "$ACTIVE_EQ"
            --context "$play_context"
            --reason-file "$reason_file"
            --lua-script "$MPV_REASON_LUA"
            --fav-db "$FAVOURITES_DB"
            --playlists-dir "$pl_dir"
            --yt-search "$YT_SEARCH"
            --action-file "$action_file"
        )
        if [[ -n "$ACTIVE_EQ_AF" ]]; then
            ui_args+=(--eq-af "$ACTIVE_EQ_AF")
        fi
        if ! command -v deno >/dev/null 2>&1 && command -v node >/dev/null 2>&1; then
            ui_args+=(--use-node-js)
        fi
        python3 "$NOWPLAYING_UI" "${ui_args[@]}" || mpv_rc=$?
    else
        printf "playing: %s\n" "$song_title"
        printf "Controls: [n/>] Next  [b/<] Prev  [q] Stop autoplay  |  EQ: %s\n" "$ACTIVE_EQ"
        local -a mpv_opts=(
            --no-video
            --ytdl-format="bestaudio[acodec=opus]/bestaudio/best"
            --script="$MPV_REASON_LUA"
            --script-opts="tommyfi_reason=$reason_file"
        )
        if [[ -n "$ACTIVE_EQ_AF" ]]; then
            mpv_opts+=(--af="$ACTIVE_EQ_AF")
        fi
        if ! command -v deno >/dev/null 2>&1 && command -v node >/dev/null 2>&1; then
            mpv_opts+=(--ytdl-raw-options=js-runtimes=node)
        fi
        mpv "${mpv_opts[@]}" "$song_url" || mpv_rc=$?
        if (( mpv_rc == 2 )); then
            printf "Retrying via HLS (m3u8) stream...\n"
            : > "$reason_file"
            mpv_rc=0
            local -a fallback_opts=(
                --no-video
                --ytdl-format="bestaudio[protocol^=m3u8]/bestaudio/best"
                --script="$MPV_REASON_LUA"
                --script-opts="tommyfi_reason=$reason_file"
            )
            if [[ -n "$ACTIVE_EQ_AF" ]]; then
                fallback_opts+=(--af="$ACTIVE_EQ_AF")
            fi
            if ! command -v deno >/dev/null 2>&1 && command -v node >/dev/null 2>&1; then
                fallback_opts+=(--ytdl-raw-options=js-runtimes=node)
            fi
            mpv "${fallback_opts[@]}" "$song_url" || mpv_rc=$?
        fi
    fi
    if [[ -s "$reason_file" ]]; then
        LAST_END_REASON="$(<"$reason_file")"
    fi
    if [[ -s "$action_file" ]]; then
        PENDING_ACTION="$(<"$action_file")"
    fi
    rm -f "$reason_file" "$action_file"
    LAST_MPV_RC=$mpv_rc

    if [[ "$LAST_END_REASON" == "jump" && -n "$PENDING_ACTION" ]]; then
        update_history "$song_title" "$song_url"
    elif (( mpv_rc == 0 )); then
        if [[ "$LAST_END_REASON" != "next" && "$LAST_END_REASON" != "prev" && "$LAST_END_REASON" != "jump" ]]; then
            add_to_favourites "$song_title" "$song_url" || true
        fi
        update_history "$song_title" "$song_url"
    else
        printf "Playback failed (mpv exit %d); not added to favourites.\n" "$mpv_rc"
    fi
}

autoplay_track_key() {
    local title=$1
    local url=$2
    local yt_id
    yt_id="$(extract_yt_id "$url")"
    if [[ -n "$yt_id" ]]; then
        printf 'yt:%s' "$yt_id"
    elif [[ -n "$url" ]]; then
        printf 'url:%s' "$url"
    else
        printf 'title:%s' "$title"
    fi
}

autoplay_mark_seen() {
    local key
    key="$(autoplay_track_key "$1" "$2")"
    AUTOPLAY_SEEN["$key"]=1
}

autoplay_is_seen() {
    local key
    key="$(autoplay_track_key "$1" "$2")"
    [[ -n "${AUTOPLAY_SEEN[$key]+x}" ]]
}

autoplay_fill_queue() {
    local seed_title=$1
    local seed_url=$2
    local seed_yt_id
    seed_yt_id="$(extract_yt_id "$seed_url")"

    local results=""
    if [[ -n "$seed_yt_id" ]] && command -v yt-dlp >/dev/null 2>&1; then
        results="$(yt-dlp --flat-playlist --no-warnings --playlist-end 20 \
            --print $'%(id)s\t%(title|Unknown Title)s\t%(channel|Unknown Channel)s\t%(duration_string|?:??)s' \
            "https://www.youtube.com/watch?v=${seed_yt_id}&list=RD${seed_yt_id}" 2>/dev/null || true)"
    fi

    local id title channel dur url
    local added=0
    if [[ -n "$results" ]]; then
        while IFS=$'\t' read -r id title channel dur; do
            [[ -n "$id" ]] || continue
            url="https://www.youtube.com/watch?v=${id}"
            if ! autoplay_is_seen "$title" "$url"; then
                AUTOPLAY_QUEUE_TITLES+=("$title")
                AUTOPLAY_QUEUE_URLS+=("$url")
                ((added++))
            fi
        done <<< "$results"
    fi

    # Fallback to ytsearch if radio mix returned nothing new
    if (( added == 0 )) && [[ -n "$seed_title" && -x "$YT_SEARCH" ]]; then
        results="$("$YT_SEARCH" -n 10 "$seed_title" 2>/dev/null || true)"
        if [[ -n "$results" ]]; then
            while IFS=$'\t' read -r id title channel dur url; do
                [[ -n "$url" ]] || continue
                if ! autoplay_is_seen "$title" "$url"; then
                    AUTOPLAY_QUEUE_TITLES+=("$title")
                    AUTOPLAY_QUEUE_URLS+=("$url")
                    ((added++))
                fi
            done <<< "$results"
        fi
    fi
}

autoplay_next_yt() {
    local seed_title=$1
    local seed_url=$2
    NEXT_YT_TITLE=""
    NEXT_YT_URL=""

    while [[ "${#AUTOPLAY_QUEUE_TITLES[@]}" -gt 0 ]]; do
        local cand_title="${AUTOPLAY_QUEUE_TITLES[0]}"
        local cand_url="${AUTOPLAY_QUEUE_URLS[0]}"
        AUTOPLAY_QUEUE_TITLES=("${AUTOPLAY_QUEUE_TITLES[@]:1}")
        AUTOPLAY_QUEUE_URLS=("${AUTOPLAY_QUEUE_URLS[@]:1}")
        if ! autoplay_is_seen "$cand_title" "$cand_url"; then
            NEXT_YT_TITLE="$cand_title"
            NEXT_YT_URL="$cand_url"
            return 0
        fi
    done

    autoplay_fill_queue "$seed_title" "$seed_url"

    while [[ "${#AUTOPLAY_QUEUE_TITLES[@]}" -gt 0 ]]; do
        local cand_title="${AUTOPLAY_QUEUE_TITLES[0]}"
        local cand_url="${AUTOPLAY_QUEUE_URLS[0]}"
        AUTOPLAY_QUEUE_TITLES=("${AUTOPLAY_QUEUE_TITLES[@]:1}")
        AUTOPLAY_QUEUE_URLS=("${AUTOPLAY_QUEUE_URLS[@]:1}")
        if ! autoplay_is_seen "$cand_title" "$cand_url"; then
            NEXT_YT_TITLE="$cand_title"
            NEXT_YT_URL="$cand_url"
            return 0
        fi
    done
    return 1
}

shuffle_arrays() {
    local -n _src_t=$1
    local -n _src_u=$2
    local -n _dst_t=$3
    local -n _dst_u=$4
    _dst_t=()
    _dst_u=()

    local n="${#_src_t[@]}"
    if (( n == 0 )); then
        return
    fi

    local -a idxs=()
    local i j tmp
    for (( i=0; i<n; i++ )); do
        idxs+=("$i")
    done
    # Fisher-Yates shuffle
    for (( i=n-1; i>0; i-- )); do
        j=$(( RANDOM % (i + 1) ))
        tmp="${idxs[$i]}"
        idxs[i]="${idxs[$j]}"
        idxs[j]="$tmp"
    done

    for i in "${idxs[@]}"; do
        _dst_t+=("${_src_t[$i]}")
        _dst_u+=("${_src_u[$i]}")
    done
}

play_playlist_by_name() {
    local pl_name=$1
    local start_idx=${2:-0}
    local do_shuffle=${3:-0}
    local pl_dir
    pl_dir="$(get_playlists_dir)"
    local pl_file="$pl_dir/$pl_name.csv"
    if [[ ! -f "$pl_file" ]]; then
        printf "Playlist '%s' not found.\n" "$pl_name"
        return 1
    fi
    local -a p_titles=()
    local -a p_urls=()
    local id title url
    while IFS=';' read -r id title url || [[ -n "$id$title$url" ]]; do
        if [[ -n "$title" && -n "$url" ]]; then
            p_titles+=("$title")
            p_urls+=("$url")
        fi
    done < "$pl_file"
    if [[ "${#p_titles[@]}" -eq 0 ]]; then
        printf "Playlist '%s' is empty.\n" "$pl_name"
        return 1
    fi
    if (( do_shuffle )); then
        local -a shuf_t=()
        local -a shuf_u=()
        shuffle_arrays p_titles p_urls shuf_t shuf_u
        autoplay_playlist "$pl_name (shuffled)" shuf_t shuf_u 0 1
    else
        autoplay_playlist "$pl_name" p_titles p_urls "$start_idx" 1
    fi
}

dispatch_pending_action() {
    while [[ -n "$PENDING_ACTION" ]]; do
        local action="$PENDING_ACTION"
        PENDING_ACTION=""
        local kind rest
        kind="${action%%$'\t'*}"
        rest="${action#*$'\t'}"
        case "$kind" in
            track)
                local t u
                t="${rest%%$'\t'*}"
                u="${rest#*$'\t'}"
                if [[ -n "$t" && -n "$u" ]]; then
                    autoplay_from_track "$t" "$u"
                fi
                ;;
            playlist)
                local pl_name rem start_idx do_shuffle
                pl_name="${rest%%$'\t'*}"
                rem="${rest#*$'\t'}"
                start_idx="${rem%%$'\t'*}"
                do_shuffle="${rem#*$'\t'}"
                play_playlist_by_name "$pl_name" "${start_idx:-0}" "${do_shuffle:-0}"
                ;;
            cmd)
                if [[ -n "$rest" && "$rest" != "!menu" ]]; then
                    process_search_input "$rest"
                fi
                ;;
        esac
    done
}

autoplay_playlist() {
    local pl_name=$1
    local -n _pl_titles_ref=$2
    local -n _pl_urls_ref=$3
    local start_idx=${4:-0}
    local is_playlist=${5:-1}
    local pl_len="${#_pl_titles_ref[@]}"
    if (( pl_len == 0 || start_idx >= pl_len )); then
        return
    fi

    AUTOPLAY_SEEN=()
    AUTOPLAY_QUEUE_TITLES=()
    AUTOPLAY_QUEUE_URLS=()

    local -a session_titles=("${_pl_titles_ref[@]}")
    local -a session_urls=("${_pl_urls_ref[@]}")
    local pos=$start_idx
    local announced_yt=0
    local consecutive_fails=0
    local last_title="${session_titles[$pos]}"
    local last_url="${session_urls[$pos]}"

    while true; do
        # If past the end of the session queue, fetch next related YouTube track
        if (( pos >= ${#session_titles[@]} )); then
            if (( is_playlist && ! announced_yt )); then
                printf "[Autoplay] End of playlist '%s' — switching to YouTube autoplay...\n" "$pl_name"
                announced_yt=1
            fi
            printf "[Autoplay] Finding next related song on YouTube...\n"
            if ! autoplay_next_yt "$last_title" "$last_url"; then
                echo "[Autoplay] No more related songs found."
                return
            fi
            session_titles+=("$NEXT_YT_TITLE")
            session_urls+=("$NEXT_YT_URL")
        fi

        local cur_title="${session_titles[$pos]}"
        local cur_url="${session_urls[$pos]}"
        last_title="$cur_title"
        last_url="$cur_url"
        autoplay_mark_seen "$cur_title" "$cur_url"

        local play_ctx=""
        if (( is_playlist && pos < pl_len )); then
            play_ctx="Playlist '${pl_name}' ($((pos + 1))/${pl_len})"
            printf "[Autoplay] Playlist '%s' (%d/%d): %s\n" "$pl_name" "$((pos + 1))" "$pl_len" "$cur_title"
        elif (( pos > 0 || is_playlist )); then
            play_ctx="YouTube Autoplay"
            printf "[Autoplay] Up next from YouTube: %s\n" "$cur_title"
        fi

        play_url "$cur_title" "$cur_url" "$play_ctx"

        if [[ "$LAST_END_REASON" == "jump" && -n "$PENDING_ACTION" ]]; then
            if (( ${IN_DISPATCH_LOOP:-0} )); then
                return
            fi
            local IN_DISPATCH_LOOP=1
            dispatch_pending_action
            return
        elif [[ "$LAST_END_REASON" == "quit" || "$LAST_END_REASON" == "stop" ]] || (( LAST_MPV_RC == 4 || LAST_MPV_RC == 130 )); then
            echo "Autoplay stopped."
            return
        elif [[ "$LAST_END_REASON" == "prev" ]]; then
            consecutive_fails=0
            if (( pos > 0 )); then
                pos=$((pos - 1))
                printf "[Autoplay] Going back to previous song...\n"
            else
                printf "[Autoplay] Already at the first song — replaying.\n"
            fi
        elif [[ "$LAST_END_REASON" == "next" ]]; then
            consecutive_fails=0
            printf "[Autoplay] Skipping to next song...\n"
            pos=$((pos + 1))
        elif (( LAST_MPV_RC == 0 )) && [[ "$LAST_END_REASON" == "eof" ]]; then
            consecutive_fails=0
            pos=$((pos + 1))
        elif (( LAST_MPV_RC == 0 )); then
            echo "Autoplay stopped."
            return
        else
            ((consecutive_fails++))
            if (( consecutive_fails >= 3 )); then
                echo "[Autoplay] Stopping after multiple playback failures."
                return
            fi
            echo "[Autoplay] Skipping unplayable track..."
            pos=$((pos + 1))
        fi
    done
}

autoplay_from_track() {
    local -a _single_t=("$1")
    local -a _single_u=("$2")
    autoplay_playlist "" _single_t _single_u 0 0
}

shuffle_favourites() {
    if [[ "${#playlist[@]}" -eq 0 ]]; then
        echo "Your favourites list is empty."
        return
    fi
    local -a fav_t=()
    local -a fav_u=()
    local -a shuf_t=()
    local -a shuf_u=()
    local title
    for title in "${!playlist[@]}"; do
        fav_t+=("$title")
        fav_u+=("${playlist[$title]}")
    done
    shuffle_arrays fav_t fav_u shuf_t shuf_u
    autoplay_playlist "Favourites (shuffled)" shuf_t shuf_u 0 1
}

play_song() {
    local selected_song=$1
    autoplay_from_track "$selected_song" "${playlist[$selected_song]}"
}

yt_pick_track() {
    local query=$1
    local prompt_label=${2:-"Enter the number to select (or Enter to cancel): "}
    PICKED_TITLE=""
    PICKED_URL=""

    if [[ -z "$query" ]]; then
        read -r -p "Search YouTube for: " query
    fi
    if [[ -z "$query" ]]; then
        return 1
    fi
    if [[ ! -x "$YT_SEARCH" ]]; then
        echo "Error: $YT_SEARCH not found or not executable."
        return 1
    fi

    echo "Searching YouTube for '$query'..."
    local results
    if ! results="$("$YT_SEARCH" -n 8 "$query")"; then
        echo "YouTube search failed."
        return 1
    fi
    if [[ -z "$results" ]]; then
        echo "No YouTube results found for '$query'."
        return 1
    fi

    local -a titles=()
    local -a urls=()
    local i=1
    printf "YouTube results:\n"
    while IFS=$'\t' read -r _id title channel dur url; do
        [[ -n "$url" ]] || continue
        printf '%2d) %s — %s [%s]\n' "$i" "$title" "$channel" "$dur"
        titles+=("$title")
        urls+=("$url")
        ((i++))
    done <<< "$results"

    if [[ "${#urls[@]}" -eq 0 ]]; then
        echo "No playable results found."
        return 1
    fi

    local pick
    read -r -p "$prompt_label" pick
    if [[ "$pick" =~ ^[0-9]+$ ]] && (( pick >= 1 && pick <= ${#urls[@]} )); then
        local idx=$((pick - 1))
        PICKED_TITLE="${titles[$idx]}"
        PICKED_URL="${urls[$idx]}"
        return 0
    fi
    return 1
}

online_search() {
    if yt_pick_track "$1" "Enter the number to stream (or Enter to cancel): "; then
        autoplay_from_track "$PICKED_TITLE" "$PICKED_URL"
    fi
}

sanitize_name() {
    local name=$1
    name=${name//\// }
    name=${name//\\/ }
    name=${name//;/ }
    name=${name//$'\t'/ }
    name=${name//$'\r'/}
    name=${name//$'\n'/}
    # Trim leading/trailing whitespace and leading dots
    name="${name#"${name%%[![:space:]]*}"}"
    while [[ "$name" == .* ]]; do
        name="${name#.}"
    done
    name="${name#"${name%%[![:space:]]*}"}"
    name="${name%"${name##*[![:space:]]}"}"
    printf '%s' "$name"
}

get_playlists_dir() {
    local safe_user
    safe_user="$(sanitize_name "$USERNAME")"
    [[ -n "$safe_user" ]] || safe_user="default"
    printf '%s/%s' "$PLAYLISTS_ROOT" "$safe_user"
}

count_tracks_in_csv() {
    local csv_file=$1
    local count=0
    local id title url
    [[ -f "$csv_file" ]] || { printf '0'; return; }
    while IFS=';' read -r id title url || [[ -n "$id$title$url" ]]; do
        if [[ -n "$title" && -n "$url" ]]; then
            ((count++))
        fi
    done < "$csv_file"
    printf '%d' "$count"
}

create_playlist() {
    local preset_name=$1
    local raw_name=$preset_name
    CREATED_PL_NAME=""

    if [[ -z "$raw_name" ]]; then
        read -r -p "Enter new playlist name: " raw_name
    fi
    local pl_name
    pl_name="$(sanitize_name "$raw_name")"
    if [[ -z "$pl_name" ]]; then
        echo "Playlist name cannot be empty."
        return 1
    fi

    local pl_dir
    pl_dir="$(get_playlists_dir)"
    mkdir -p "$pl_dir"
    local pl_file="$pl_dir/$pl_name.csv"
    if [[ -e "$pl_file" ]]; then
        echo "Playlist '$pl_name' already exists."
        return 1
    fi

    touch "$pl_file"
    CREATED_PL_NAME="$pl_name"
    printf "Created playlist '%s'.\n" "$pl_name"
    return 0
}

add_from_yt_to_playlist() {
    local pl_file=$1
    local pl_name=$2
    if yt_pick_track "" "Enter the number to add to '$pl_name' (or Enter to cancel): "; then
        local rc=0
        add_track_to_csv "$pl_file" "$PICKED_TITLE" "$PICKED_URL" || rc=$?
        if (( rc == 0 )); then
            printf "Added '%s' to playlist '%s'.\n" "$LAST_ADDED_TITLE" "$pl_name"
        elif (( rc == 2 )); then
            printf "'%s' is already in playlist '%s'.\n" "$PICKED_TITLE" "$pl_name"
        else
            echo "Could not add song (invalid title or URL)."
        fi
    fi
}

add_from_favourites_to_playlist() {
    local pl_file=$1
    local pl_name=$2
    if [[ "${#playlist[@]}" -eq 0 ]]; then
        echo "Your favourites list is empty."
        return
    fi

    local filter
    read -r -p "Filter favourites (or press Enter to list all): " filter
    local f_norm
    f_norm=$(tr '[:upper:]' '[:lower:]' <<<"$filter" | tr -cd '[:alnum:]')

    local -a fav_titles=()
    local -a fav_urls=()
    local title t_norm i=1
    while IFS= read -r title; do
        [[ -n "$title" ]] || continue
        if [[ -n "$f_norm" ]]; then
            t_norm=$(tr '[:upper:]' '[:lower:]' <<<"$title" | tr -cd '[:alnum:]')
            [[ "$t_norm" == *"$f_norm"* ]] || continue
        fi
        printf '%2d) %s\n' "$i" "$title"
        fav_titles+=("$title")
        fav_urls+=("${playlist[$title]}")
        ((i++))
    done < <(printf '%s\n' "${!playlist[@]}" | sort -f)

    if [[ "${#fav_titles[@]}" -eq 0 ]]; then
        echo "No favourites matched '$filter'."
        return
    fi

    local pick
    read -r -p "Enter the number to add to '$pl_name' (or Enter to cancel): " pick
    if [[ "$pick" =~ ^[0-9]+$ ]] && (( pick >= 1 && pick <= ${#fav_titles[@]} )); then
        local idx=$((pick - 1))
        local rc=0
        add_track_to_csv "$pl_file" "${fav_titles[$idx]}" "${fav_urls[$idx]}" || rc=$?
        if (( rc == 0 )); then
            printf "Added '%s' to playlist '%s'.\n" "$LAST_ADDED_TITLE" "$pl_name"
        elif (( rc == 2 )); then
            printf "'%s' is already in playlist '%s'.\n" "${fav_titles[$idx]}" "$pl_name"
        else
            echo "Could not add song (invalid title or URL)."
        fi
    fi
}

remove_from_playlist() {
    local pl_file=$1
    local pl_name=$2
    local total=$3
    if (( total == 0 )); then
        echo "Playlist '$pl_name' is empty."
        return
    fi

    local pick
    read -r -p "Enter the song number to remove (or Enter to cancel): " pick
    if ! [[ "$pick" =~ ^[0-9]+$ ]] || (( pick < 1 || pick > total )); then
        return
    fi

    local tmp_file="$pl_file.tmp"
    local idx=0 id title url removed=""
    {
        while IFS=';' read -r id title url || [[ -n "$id$title$url" ]]; do
            if [[ -n "$title" && -n "$url" ]]; then
                ((idx++))
                if (( idx == pick )); then
                    removed="$title"
                    continue
                fi
                printf '%s;%s;%s\n' "$id" "$title" "$url"
            fi
        done < "$pl_file"
    } > "$tmp_file" && mv "$tmp_file" "$pl_file"

    if [[ -n "$removed" ]]; then
        printf "Removed '%s' from '%s'.\n" "$removed" "$pl_name"
    fi
}

open_playlist() {
    local pl_file=$1
    local pl_name=$2

    while true; do
        local -a p_titles=()
        local -a p_urls=()
        local id title url i=1
        printf '\n=== Playlist: %s ===\n' "$pl_name"
        while IFS=';' read -r id title url || [[ -n "$id$title$url" ]]; do
            if [[ -n "$title" && -n "$url" ]]; then
                printf '%2d) %s\n' "$i" "$title"
                p_titles+=("$title")
                p_urls+=("$url")
                ((i++))
            fi
        done < "$pl_file"

        if [[ "${#p_titles[@]}" -eq 0 ]]; then
            echo "  (empty)"
        fi

        echo ""
        echo "[#] Play  [p] Play all  [s] Shuffle  [y] Add from YouTube  [f] Add from favourites  [r] Remove  [Enter] Back"
        local choice
        read -r -p "playlist($pl_name)> " choice

        if [[ -z "$choice" || "$choice" == "q" || "$choice" == "Q" ]]; then
            return
        elif [[ "$choice" =~ ^[0-9]+$ ]] && (( choice >= 1 && choice <= ${#p_titles[@]} )); then
            local idx=$((choice - 1))
            autoplay_playlist "$pl_name" p_titles p_urls "$idx" 1
        elif [[ "$choice" == "p" || "$choice" == "P" ]]; then
            if [[ "${#p_titles[@]}" -eq 0 ]]; then
                echo "Playlist is empty."
                continue
            fi
            autoplay_playlist "$pl_name" p_titles p_urls 0 1
        elif [[ "$choice" == "s" || "$choice" == "S" ]]; then
            if [[ "${#p_titles[@]}" -eq 0 ]]; then
                echo "Playlist is empty."
                continue
            fi
            local -a shuf_titles=()
            local -a shuf_urls=()
            shuffle_arrays p_titles p_urls shuf_titles shuf_urls
            autoplay_playlist "$pl_name (shuffled)" shuf_titles shuf_urls 0 1
        elif [[ "$choice" == "y" || "$choice" == "Y" ]]; then
            add_from_yt_to_playlist "$pl_file" "$pl_name"
        elif [[ "$choice" == "f" || "$choice" == "F" ]]; then
            add_from_favourites_to_playlist "$pl_file" "$pl_name"
        elif [[ "$choice" == "r" || "$choice" == "R" ]]; then
            remove_from_playlist "$pl_file" "$pl_name" "${#p_titles[@]}"
        else
            echo "Unknown option: $choice"
        fi
    done
}

delete_playlist() {
    local -n _names_ref=$1
    local -n _files_ref=$2
    if [[ "${#_names_ref[@]}" -eq 0 ]]; then
        echo "No playlists to delete."
        return
    fi

    local pick
    read -r -p "Enter playlist number to delete (or Enter to cancel): " pick
    if ! [[ "$pick" =~ ^[0-9]+$ ]] || (( pick < 1 || pick > ${#_names_ref[@]} )); then
        return
    fi

    local idx=$((pick - 1))
    local ans
    read -r -p "Delete playlist '${_names_ref[$idx]}'? [y/N]: " ans
    if [[ "$ans" == "y" || "$ans" == "Y" ]]; then
        rm -f "${_files_ref[$idx]}"
        printf "Deleted playlist '%s'.\n" "${_names_ref[$idx]}"
    fi
}

playlist_menu() {
    local requested_name=$1
    local pl_dir
    pl_dir="$(get_playlists_dir)"
    mkdir -p "$pl_dir"

    if [[ -n "$requested_name" ]]; then
        local target_name
        target_name="$(sanitize_name "$requested_name")"
        if [[ -z "$target_name" ]]; then
            echo "Invalid playlist name."
            return
        fi
        local target_file="$pl_dir/$target_name.csv"
        if [[ -f "$target_file" ]]; then
            open_playlist "$target_file" "$target_name"
        else
            local ans
            read -r -p "Playlist '$target_name' does not exist. Create it? [y/N]: " ans
            if [[ "$ans" == "y" || "$ans" == "Y" ]]; then
                if create_playlist "$target_name"; then
                    open_playlist "$pl_dir/$CREATED_PL_NAME.csv" "$CREATED_PL_NAME"
                fi
            fi
        fi
        return
    fi

    while true; do
        local -a pl_names=()
        local -a pl_files=()
        local f name count i=1
        printf '\n=== Your Playlists ===\n'
        for f in "$pl_dir"/*.csv; do
            [[ -f "$f" ]] || continue
            name="$(basename "$f" .csv)"
            count="$(count_tracks_in_csv "$f")"
            printf '%2d) %s (%d songs)\n' "$i" "$name" "$count"
            pl_names+=("$name")
            pl_files+=("$f")
            ((i++))
        done

        if [[ "${#pl_names[@]}" -eq 0 ]]; then
            echo "  (no playlists yet)"
        fi

        echo ""
        echo "[#] Open  [n] New playlist  [d] Delete playlist  [Enter] Back"
        local choice
        read -r -p "playlists> " choice

        if [[ -z "$choice" || "$choice" == "q" || "$choice" == "Q" ]]; then
            return
        elif [[ "$choice" =~ ^[0-9]+$ ]] && (( choice >= 1 && choice <= ${#pl_names[@]} )); then
            local idx=$((choice - 1))
            open_playlist "${pl_files[$idx]}" "${pl_names[$idx]}"
        elif [[ "$choice" == "n" || "$choice" == "N" || "$choice" == "new" ]]; then
            if create_playlist ""; then
                open_playlist "$pl_dir/$CREATED_PL_NAME.csv" "$CREATED_PL_NAME"
            fi
        elif [[ "$choice" == "d" || "$choice" == "D" || "$choice" == "delete" ]]; then
            delete_playlist pl_names pl_files
        else
            echo "Unknown option: $choice"
        fi
    done
}

add_song() {
    if [[ "$USER_ROLE" != "admin" ]]; then
        echo "Permission Denied. Only admins can add songs."
        sleep 1
        return
    fi
    read -p "Enter song title: " title
    read -p "Enter song URL: " url
    if [[ -z "$title" || -z "$url" ]]; then
        echo "Title and URL cannot be empty."
        sleep 1
        return
    fi
    if add_to_favourites "$title" "$url"; then
        sleep 1
    else
        echo "Song '$title' is already in favourites (or invalid)."
        sleep 1
    fi
}

delete_song() {
    if [[ "$USER_ROLE" != "admin" ]]; then
        echo "Permission Denied. Only admins can delete songs."
        sleep 1
        return
    fi
    read -p "Enter the exact title of the song to delete: " title_to_delete
    if [[ -z "$title_to_delete" ]]; then
        echo "Title cannot be empty."
        sleep 1
        return
    fi

    # Use grep to remove the line with the matching title
    grep -v ";$title_to_delete;" "$FAVOURITES_DB" > "$FAVOURITES_DB.tmp"
    if [ -s "$FAVOURITES_DB.tmp" ]; then
        mv "$FAVOURITES_DB.tmp" "$FAVOURITES_DB"
        echo "Song '$title_to_delete' deleted."
        load_songs # Reload songs
    else
        echo "Song not found or error deleting."
    fi
    sleep 1
}

load_songs

handle_user

echo "Welcome to tommyfi"

process_search_input() {
      local song=$1

      # Online, Playlist, Shuffle, EQ, History & Admin commands
      if [[ "$song" == "!yt" ]]; then
          online_search ""
          return
      elif [[ "$song" == "!yt "* ]]; then
          online_search "${song#!yt }"
          return
      elif [[ "$song" == "!pl" ]]; then
          playlist_menu ""
          return
      elif [[ "$song" == "!pl "* ]]; then
          playlist_menu "${song#!pl }"
          return
      elif [[ "$song" == "!shuffle" ]]; then
          shuffle_favourites
          return
      elif [[ "$song" == "!eq" ]]; then
          eq_menu ""
          return
      elif [[ "$song" == "!eq "* ]]; then
          eq_menu "${song#!eq }"
          return
      elif [[ "$song" == "!beats" ]]; then
          python3 "$BEATS_UI"
          return
      elif [[ "$song" == "!beats "* ]]; then
          python3 "$BEATS_UI" --kit "${song#!beats }"
          return
      elif [[ "$song" == "!mixer" ]]; then
          python3 "$MIXER_UI"
          return
      elif [[ "$song" == "!history" ]]; then
          show_history
          return
      elif [[ "$song" == "!add" ]]; then
          add_song
          return
      elif [[ "$song" == "!delete" ]]; then
          delete_song
          return
      fi

      if [[ "$song" == "log" ]]; then
          handle_user
          return
      fi
      
      query=$(tr '[:upper:]' '[:lower:]' <<<"$song" | tr -cd '[:alnum:]')

      matches=$(for b in "${!playlist[@]}"; do 
         norm=$(tr '[:upper:]' '[:lower:]' <<<"$b" | tr -cd '[:alnum:]')
         if [[ -n "$query" && "$norm" == *"$query"* ]]; then
             printf "%s\n" "$b"
         fi 
      done )

      if [[ -z "$matches" ]]; then
         printf "no favourites matching '%s'.\n" "$song"
         read -r -p "Search YouTube for '$song'? [y/N]: " ans
         if [[ "$ans" == "y" || "$ans" == "Y" ]]; then
             online_search "$song"
         fi
      else
         printf "related songs:\n"
         i=1
         declare -A choicemap
         while IFS= read -r track; do
            printf '%2d) %s\n' "$i" "$track"
            choicemap["$i"]="$track"
            ((i++))
         done <<< "$matches"
   
         read -p " Enter the number of song you want to play: " pick
         selected="${choicemap[$pick]}"
         
         if [[ -n "$selected" ]]; then
            play_song "$selected"
         else
            python rickrollplayer.py
            echo "welcome warrior! ! !"
         fi
      fi
}

search_song() {
      while true; do
          read -r -p "enter the song warrior (or !yt <song>, !beats [kit], !mixer, !pl [name], !shuffle, !eq [name], !history, !add, !delete): " song
          process_search_input "$song"
      done
}

search_song



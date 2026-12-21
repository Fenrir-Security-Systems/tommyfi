#!/bin/bash
set -euo pipefail

# Search YouTube via yt-dlp's ytsearch extractor and print clean TSV lines:
#   id<TAB>title<TAB>channel<TAB>duration<TAB>url
#
# Usage:
#   ./ytsearch.sh [-n limit] <query...>

LIMIT=5

usage() {
    echo "Usage: $0 [-n limit] <query...>" >&2
    exit 1
}

while [[ $# -gt 0 ]]; do
    case "$1" in
        -n)
            [[ $# -ge 2 ]] || usage
            LIMIT="$2"
            shift 2
            ;;
        -h|--help)
            usage
            ;;
        --)
            shift
            break
            ;;
        -*)
            usage
            ;;
        *)
            break
            ;;
    esac
done

[[ $# -gt 0 ]] || usage

if ! [[ "$LIMIT" =~ ^[0-9]+$ ]] || [[ "$LIMIT" -lt 1 ]]; then
    LIMIT=5
elif [[ "$LIMIT" -gt 25 ]]; then
    LIMIT=25
fi

if ! command -v yt-dlp >/dev/null 2>&1; then
    echo "Error: yt-dlp is not installed or not in PATH." >&2
    exit 1
fi

QUERY="$*"

# --flat-playlist fetches only metadata (fast, no stream resolution yet).
# Outputs tab-separated fields with safe defaults so bash `read` stays aligned.
yt-dlp \
    --flat-playlist \
    --no-warnings \
    --print "%(id)s	%(title|Unknown Title)s	%(channel|Unknown Channel)s	%(duration_string|?:??)s" \
    "ytsearch${LIMIT}:${QUERY}" \
| while IFS=$'\t' read -r id title channel dur; do
    [[ -n "$id" ]] || continue
    url="https://www.youtube.com/watch?v=${id}"
    printf '%s\t%s\t%s\t%s\t%s\n' "$id" "$title" "$channel" "$dur" "$url"
done

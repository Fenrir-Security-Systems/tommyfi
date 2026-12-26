CXX ?= g++-15
ifeq ($(shell command -v $(CXX) >/dev/null 2>&1 && echo 1 || echo 0),0)
CXX := g++
endif

CXXFLAGS := -O3 -std=c++17 -Wall -Wextra -Werror -Wno-unused-function
TARGET   := tommyfi_beats
SRC      := beats_engine.cpp

all: $(TARGET)

$(TARGET): $(SRC)
	$(CXX) $(CXXFLAGS) -o $(TARGET) $(SRC) -lm -pthread

clean:
	rm -f $(TARGET)

.PHONY: all clean

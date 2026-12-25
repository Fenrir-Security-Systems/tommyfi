NVCC ?= nvcc
ARCH ?= -arch=native
CCBIN ?= $(shell command -v g++-15 >/dev/null 2>&1 && echo "-ccbin g++-15")

TARGET = tommyfi_spatial
SRC = spatializer.cu

all: $(TARGET)

$(TARGET): $(SRC)
	$(NVCC) -O3 -std=c++17 $(ARCH) $(CCBIN) -o $(TARGET) $(SRC)

clean:
	rm -f $(TARGET)

.PHONY: all clean

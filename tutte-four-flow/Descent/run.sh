#!/bin/bash
set -eu
g++ -O3 -shared -fPIC -std=c++17 filter.cc second.cc -o filter.so
pids=()
for i in 1 2 3 4 5 6; do python3 blocks.py "$i" & pids+=($!); done
for i in 0 1 2; do python3 pblock.py "$i" & pids+=($!); done
python3 flower20.py
for p in "${pids[@]}"; do wait "$p"; done

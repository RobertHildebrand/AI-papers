#!/bin/sh
set -eu
python3 witnesses.py
${CXX:-clang++} -std=c++17 -pthread -O3 -fno-fast-math -ffp-contract=off cert.cpp -o cert
for pair in "0 348760" "5 417227" "10 485105"; do
    set -- $pair
    time ./cert "$1" "$2"
    # Threshold above a known feasible value must not be excluded.
    rc=0
    ./cert "$1" "$(($2+1))" || rc=$?
    test "$rc" = 1
done
time ./cert 0 358626 494971
rc=0
./cert 0 358627 494972 || rc=$?
test "$rc" = 1
echo "Checks passed"

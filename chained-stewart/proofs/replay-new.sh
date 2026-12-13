#!/bin/sh
set -eu
python3 sweep.py
for f in fine continuous; do
  ${CXX:-clang++} -std=c++17 -O3 -fno-fast-math -ffp-contract=off -pthread "$f.cpp" -o "$f"
done
time ./fine 5 41722700
time ./fine 0 35862676 49497138
time ./continuous 34876081 46993000
time ./continuous 33358000 48510544
control(){
 rc=0
 "$@" || rc=$?
 test "$rc" = 1
}
control ./fine 0 35862679 49497141
control ./continuous 34876084 46993000
control ./continuous 33358000 48510546
echo "Checks passed"

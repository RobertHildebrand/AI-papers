#!/usr/bin/env bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
root=$(realpath "$1")
g++ -O3 -march=native reference.cpp -o reference
binary=$(realpath reference)
(cd "$root" && "$binary" */n01000/R01000/s00[01].kp) >public_ref.csv
for suite in eq kp; do
    for i in 0 1 2; do
        python run.py "$suite" "$i" 3 "$root" &
    done
    wait
done
python ablate.py
python presolve.py "$root"
python repeat.py
python audit.py

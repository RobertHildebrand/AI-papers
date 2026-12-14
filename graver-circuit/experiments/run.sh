#!/bin/bash
set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python check.py
families=(three four large mixed ordinary wide)
for f in "${families[@]}"; do python bench.py "$f.csv" "$f" & done
wait
for f in "${families[@]}" multi; do python extra.py "$f" & done
wait
for f in "${families[@]}" multi; do python warm.py "$f" & done
wait
python scale.py
python binary.py
python summary.py

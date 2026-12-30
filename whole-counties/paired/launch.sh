#!/bin/bash
# Reproduction in a new ARC directory with upstream, lib and the inputs described in METHODS.md.
set -eo pipefail
umask 077
mkdir logs results mpl
for x in ../??.zip ../paper.zip ../packed; do ln -s "$x" .; done
for x in tree anneal; do g++ -O3 -std=c++17 -shared -fPIC "$x.cpp" -o "$x.so"; done
g++ -O3 -std=c++17 tile.cpp -o tile
sha256sum -c pinned.sha256
grep -vE '  (anneal.so|tree.so|tile)$' freeze.sha256 | sha256sum -c -
export TRIAL=0
sbatch --parsable -J frozen140 --array=0-139%32 --no-requeue job.sh

#!/bin/bash
set -eo pipefail
umask 077
mkdir logs results mpl
sha256sum -c source.sha256
for x in ../??.zip ../paper.zip ../packed;do ln -s "$x" .;done
for x in tree anneal classic_anneal reservoir;do g++ -O3 -std=c++17 -shared -fPIC "$x.cpp" -o "$x.so";done
g++ -O3 -std=c++17 tile.cpp -o tile
sha256sum *.so tile source.sha256 > freeze.sha256
sha256sum freeze.sha256
job=$(sbatch --parsable --no-requeue --array=0-419%48 job.sh)
echo "$job"
sbatch -A ravt -p normal_q -C amd -n1 -t 5 --dependency=afterany:$job --wrap='set -e; umask 077; sha256sum --quiet -c freeze.sha256; sha256sum --quiet -c source.sha256; grep -h "^AUDIT" logs/*out|wc -l; zip -q ../portfolio-results.zip freeze.sha256 source.sha256 results/*.json results/*.xz logs/*.out && sha256sum ../portfolio-results.zip'

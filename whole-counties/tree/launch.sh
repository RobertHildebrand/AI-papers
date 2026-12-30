set -eo pipefail
umask 077
mkdir logs results mpl
sha256sum -c source.sha256
for x in ../??.zip ../portfolio-results.zip ../packed;do ln -s "$x" .;done
g++ -O3 -std=c++17 -shared -fPIC contact.cpp -o kernel.so
sha256sum kernel.so source.sha256 > freeze.sha256
sha256sum freeze.sha256
job=$(sbatch --parsable --no-requeue --array=0-64%40 job.sh)
echo "$job"
sbatch -A ravt -p normal_q -C amd -n1 -t 5 --dependency=afterany:$job --wrap='set -e;umask 077;sha256sum --quiet -c freeze.sha256;sha256sum --quiet -c source.sha256;grep -h "^DONE" logs/*out|wc -l;zip -q ../wave17-results.zip freeze.sha256 source.sha256 results/*.json results/*.xz logs/*.out && sha256sum ../wave17-results.zip'

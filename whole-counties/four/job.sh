#!/bin/bash
#SBATCH -A ravt
#SBATCH -p normal_q
#SBATCH -C amd
#SBATCH -n 1
#SBATCH -c 1
#SBATCH --mem=14G
#SBATCH -t 00:22:00
#SBATCH -J fourcase
#SBATCH -o logs/%A-%a.out
set -eo pipefail
umask 077
module load Gurobi/12.0.3-GCCcore-13.3.0 networkx/3.4.2-gfbf-2024a matplotlib/3.9.2-gfbf-2024a
export PYTHONHASHSEED=0 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export MPLBACKEND=Agg MPLCONFIGDIR="$PWD/mpl"
j=$SLURM_ARRAY_TASK_ID
ids=(4 29 36 43 44 50 51 55 101 157 175 177 198 204 212 218 219 223 211)
if (( j < 19 ));then
 python -u strong.py 20 "${ids[j]}"
elif (( j < 24 ));then
 ids2=(43 44 51 198 212)
 python -u refined.py "${ids2[j-19]}" 226
else
 python -u core.py "$(( (j-24)%3 ))" "$(( 4721+j ))" 460
fi
echo FINISHED "$j"

#!/bin/bash
#SBATCH -A ravt
#SBATCH -p normal_q
#SBATCH -C amd
#SBATCH -n 1
#SBATCH -c 1
#SBATCH --mem=14G
#SBATCH -t 00:10:00
#SBATCH -J paired140
#SBATCH -o logs/%A-%a.out
set -eo pipefail
umask 077
module load Gurobi/12.0.3-GCCcore-13.3.0 networkx/3.4.2-gfbf-2024a matplotlib/3.9.2-gfbf-2024a
export PYTHONHASHSEED=0 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export MPLBACKEND=Agg MPLCONFIGDIR="$PWD/mpl" PYTHONPATH="$PWD/lib:$PYTHONPATH"
python -u pair.py "$SLURM_ARRAY_TASK_ID" 120
echo FINISHED "$SLURM_ARRAY_TASK_ID"

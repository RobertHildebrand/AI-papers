#!/bin/sh
set -eu
g=${GUROBI_HOME:-/Library/gurobi1400/macos_universal2}
c++ -O3 -std=c++17 -I"$g/include" gurobi_study.cpp -L"$g/lib" -Wl,-rpath,"$g/lib" -lgurobi140 -o gurobi_study

set -e
files="deep.py contact.cpp contact.py master.py graph.py verify.py bound.py instances.csv Results.csv reference.json Plans.zip job.sh launch.sh"
shasum -a 256 $files > source.sha256
zip -q ../deep52.zip $files source.sha256
shasum -a 256 ../deep52.zip source.sha256

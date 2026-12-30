set -e
files="bounds.py guarded.py flow.py prepare.py wave.py graph.py verify.py contact.cpp contact.py master.py instances.csv Results.csv Plans.zip reference.json job.sh launch.sh"
shasum -a 256 $files sets/*.json >source.sha256
zip -q ../wave17.zip $files sets/*.json source.sha256
shasum -a 256 ../wave17.zip

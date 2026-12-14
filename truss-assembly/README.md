# Robotic truss assembly

[Watch the five films](https://roberthildebrand.github.io/AI-papers/truss-assembly/) · [Main paper](main.pdf) · [LaTeX](main.tex) · [BibTeX](citation.bib)

Robert Hildebrand proposed this investigation of a problem posed by Erik Komendera at Virginia Tech. These AI-generated research drafts and software await independent review. The mechanical models check discrete stages under the stated assumptions. Robot motion in the films is illustrative. No physical construction or safety certification is implied.

## Papers, code and films

| Study | Source and reproduction | Film |
|---|---|---|
| [Minimum crews for robotic assembly under changing structural loads](main.pdf) | [LaTeX](main.tex) · [Experiments and proof checkers](code/TeamAssembly.zip) | [Four deck orders](https://roberthildebrand.github.io/AI-papers/truss-assembly/#comparison) |
| [Certifying a robotic assembly plan](papers/Planner.pdf) | [LaTeX](papers/Planner.tex) · [Solver, arch model and film](code/Planner.zip) | [Arch](https://roberthildebrand.github.io/AI-papers/truss-assembly/#Arch) |
| [How many robots does a truss need?](papers/Robots.pdf) | [LaTeX](papers/Robots.tex) · [Crew schedules and film](code/Robots.zip) | [Gorge](https://roberthildebrand.github.io/AI-papers/truss-assembly/#Gorge) |
| [Sequential truss assembly under load](papers/assembly.pdf) | [LaTeX](papers/assembly.tex) · [Optimization, precision and film code](code/truss-assembly.zip) | [Cantilever](https://roberthildebrand.github.io/AI-papers/truss-assembly/#Cantilever) · [Triple Helix](https://roberthildebrand.github.io/AI-papers/truss-assembly/#Triple-Helix) |

The papers use different support rules. The main paper specifies the persistent-grip model. The 38.52% bridge certificate is for installing 16 deck panels after the arch has closed. See [all 64 scored placements](deck.csv). The [minimum-crew table](certified.csv) concerns a separate pin-jointed adaptation of 100 published geometries. The main paper distinguishes those experiments from the numerical comparisons using the original beam model.

## Reproduction

Download and extract [TeamAssembly.zip](code/TeamAssembly.zip) and enter the extracted TeamAssembly directory. Run with Python assertions enabled. The public package fetches data separately from the [Wang et al. benchmark](https://github.com/KIKI007/sequencer_benchmark/tree/f6fe47efb3c503b5f40236a812e647f5fc763e3b) and checks the pinned Git IDs. See the included README for the local checkout option and input format.

    python3 -m pip install -r requirements.txt
    python3 restore.py
    python3 verify.py

For a stand-alone exact search with the [Python planner](planner.py), the following examples in the extracted package need only Python 3.10 or later.

    python3 planner.py cases/triangle2.json result.proof
    python3 planner.py cases/triangle2.json result.proof --check

The site uses compressed 720p H.264 versions. The archives contain the rendering code and instructions for the 1080p films. Build the four papers with two pdflatex passes in their respective source directories. For the original Robots.tex figure, extract end.jpg from code/Robots.zip alongside Robots.tex. The loose TeX file uses the Gorge poster when that figure is absent.

## Interpretation

The examples use ideal joint grips and straight bars with prescribed capacities. Each result depends on the attachment rules, loading, travel assumptions and checkpoint choices. The numerical beam comparison uses archived orders, and the improved orders have no global optimality claim. For eight truss geometries, whether two robots can attain the fastest three-robot schedules at two installations per round remains open.

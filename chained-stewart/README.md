# Pose Optimization and Motion Planning for Chained Stewart Platforms

**AI-generated working draft, December 13, 2026. This paper has not been independently checked.**

[Read the paper](main.pdf) · [LaTeX](main.tex) · [Watch the three gaits](https://roberthildebrand.github.io/AI-papers/chained-stewart/) · [Full research archive](Chain-research.zip) · [BibTeX](citation.bib)

This exploratory extension of [Beach et al. (2023)](https://doi.org/10.3389/fmech.2023.1225828) studies the largest axial leg load under gravity. It asks when optimal poses can be connected continuously and how the required supports change as the chain grows.

[Robotics gallery · 16 videos, papers and code](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/) · [Interactive design comparison](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/papers/Assembler.html)

## Results to check

- **Theorems 4.2, 6.2 and 13.1.** A sharp bottom-stage bound and a smooth selection give a six-dimensional region of globally optimal motion for the symmetric four-stage model at 5 kg.
- **Theorems 11.1 and 12.1.** Interval exclusions and feasible witnesses bound the compressed two-stage optimum at 5 kg between 417.227 and 417.228 N. The optimal worst regret of using one pose over 0–10 kg lies between 9.86592 and 9.86598 N.
- **Sections 16–20.** Changing the anchored end gives a periodic walking construction. For a straight rail and stage counts of the form 4k + 2, alternating rigid attachments bound peak force independently of length. The number of simultaneous attachments must grow linearly for the stated fixed load limit.

## Replication

Run pdfLaTeX twice on main.tex from this directory. The [proof programs](proofs/) and [simulation scripts](ladder/) are directly browsable. For the complete study extract [the archive](Chain-research.zip) and follow [the reproduction guide](REPRODUCE.md). The archive uses Chain.tex and Chain.pdf for the same manuscript.

[Video](ladder/Gaits.mp4) · [Time histories](ladder/gaits.csv) · [Interval replay log](proofs/replay.log)

The three scenes are separate quasi-static experiments with ideal latches and 30% lighter plates. The video does not demonstrate a transition between terrains, dynamic stability or real hardware performance. The paper reports the original plate masses separately. The analytic rail bounds use the original masses.

## Citation

```bibtex
@misc{AIpapers:ChainedStewart:2026,
  key = {Pose optimization and motion planning},
  title = {{Pose Optimization and Motion Planning for Chained Stewart Platforms}},
  howpublished = {AI-papers repository preprint},
  year = {2026},
  month = dec,
  url = {https://github.com/RobertHildebrand/AI-papers/tree/main/chained-stewart},
  note = {Working draft dated December 13, 2026. AI-generated. This draft has not been independently checked.}
}
```

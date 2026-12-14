# Chained Stewart platforms

[Open the film gallery and research collection](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/) · [Original study](https://doi.org/10.3389/fmech.2023.1225828)

AI-generated research drafts and concept animations. Independent review is pending. The films do not certify hardware feasibility.

## Papers and code

- [Pose optimization and motion planning for chained Stewart platforms](../main.pdf) · [LaTeX](../main.tex) · [Code and data](../Chain-research.zip)
- [Global force bounds and the cost of fixing a Stewart platform pose before loading](papers/Stewart-bounds.pdf) · [LaTeX](papers/Stewart-bounds.tex) · [Code and data](code/Stewart-replay.zip)
- [When can a robot move without raising the peak force on its legs?](papers/Stewart-extension.pdf) · [LaTeX](papers/Stewart-extension.tex) · [Code and data](code/Stewart-extension-replay.zip)
- [A convex set of terminal poses admitting globally force-optimal motion](papers/Workspace.pdf) · [LaTeX](papers/Workspace.tex) · [Code and data](code/Workspace-replay.zip)
- [Three ways to carry five kilograms](papers/Assembler.pdf) · [LaTeX](papers/Assembler.tex) · [Code and data](code/Design.zip)

## Cooperative robotics

- [Ascent](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/#Ascent) · [MP4](films/Ascent.mp4) · [Source](code/Ascent-source.zip) — Four chains raise a tower. At 0:14 the wall stays fixed while the chain changes shape to reduce peak force.
- [Crossing](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/#Crossing) · [MP4](films/Crossing.mp4) · [Source](code/Two-films.zip) — Two pairs close a bridge over a river, descend the piers and dismount onto carriers.
- [First Light](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/#FirstLight) · [MP4](films/FirstLight.mp4) · [Source](code/Trilogy.zip) — Three builders join a nine-stage chain. Its first job is to inspect a spare stage.
- [Lifeline](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/#Lifeline) · [MP4](films/Lifeline.mp4) · [Source](code/Trilogy.zip) — A second chain catches a disabled arm and guides it to a backup socket.
- [Solstice](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/#Solstice) · [MP4](films/Solstice.mp4) · [Source](code/Trilogy.zip) — Two chains transfer a folded solar array to an orbital truss. Watch the sixteen leaves deploy.
- [Undercover](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/#Undercover) · [MP4](films/Undercover.mp4) · [Source](code/Two-films.zip) — A chain extracts and replaces a filter beneath fixed industrial pipework.
- [Helio](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/#Helio) · [MP4](films/Helio.mp4) · [Source](code/Helio-source.zip) — Ten robots assemble a solar charging shelter, inspect the roof and dock a rover.
- [Truss assembly](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/#Truss-scored) · [MP4](films/Truss-scored.mp4) · [Source](code/Truss-source.zip) — A crane, a Stewart chain and two mobile arms share a truss installation.

## Motion and force studies

- [Full orbit](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/#Orbit) · [MP4](films/Orbit.mp4) · [Source](code/Orbit-source.zip) — A fixed base and a bent chain sweep a centered 5 kg payload through 360 degrees.
- [Trajectory planning](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/#Stewart-motion) · [MP4](films/Stewart-motion.mp4) · [Source](code/Stewart-code.zip) — Compare planned motions and the actuator loads they produce.
- [Ground reach](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/#Floor-reach) · [MP4](films/Floor-reach.mp4) · [Source](code/Floor-reach-code.zip) — Follow a deep bend to floor level and the return to the initial pose.
- [Leg forces](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/#Leg-forces) · [MP4](films/Leg-forces.mp4) · [Source](code/Leg-forces-source.zip) — Track the individual leg forces during a deep bend.
- [End over end](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/#Walking) · [MP4](films/Walking.mp4) · [Source](code/Walking-source.zip) — The terminal plates alternate as rigid supports in a four-stage walking sequence.
- [Walk, crawl, climb](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/#Gaits) · [MP4](../ladder/Gaits.mp4) · [Source](../Chain-research.zip) — Compare three support patterns with ideal latches. The scenes are separate experiments.
- [Design comparison](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/#Reach) · [MP4](films/Reach.mp4) · [Source](code/Design.zip) — Compare three architectures on a common reaching task.
- [Sweeping motion](https://roberthildebrand.github.io/AI-papers/chained-stewart/gallery/#Sweep) · [MP4](films/Sweep.mp4) · [Source](code/Design.zip) — See how the three candidate designs handle a lateral sweep.

The scored films are 720p editions. Source archives include the original renderers and music programs. For the truss soundtrack, run score.py after rendering and mux music.wav with Truss.mp4 using FFmpeg.

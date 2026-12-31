"""Rebuild the state sheets from the released plans and map images."""
import csv,itertools
from pathlib import Path
R=list(csv.DictReader(open('atlas/plans.csv')))
assert len(R)==len({r['case'] for r in R})==140
order=['Congress','State Senate','State House','Legislature']
rows=sorted(R,key=lambda r:(r['state'],order.index(r['chamber'])))
states=sorted({r['state'] for r in R})
scores={r['case']:r for r in csv.DictReader(open('atlas/shape-summary.csv'))}
out=[r'''\clearpage
\section{Map compendium}\label{maps}
\noindent The following 49 state sheets show all 140 plans. Select a state below to jump to its sheet. Select a map on that sheet to explore districts and counties online or download the block assignments.
\begin{center}
\renewcommand{\arraystretch}{1.32}
\begin{tabular*}{.98\linewidth}{@{\extracolsep{\fill}}lll@{}}\toprule''']
for i in range(17):
    out.append(' & '.join(r'\hyperlink{sheet'+str(j)+'}{'+states[j]+'}' if j<len(states) else '' for j in [i,i+17,i+34])+r'\\')
out.append(r'''\bottomrule\end{tabular*}
\end{center}
\paragraph{Reading the sheets.}
White boundaries separate districts. Dark lines trace counties. Colors repeat within each plan. Each split counts one district beyond the first in a county. The deviation shown is the largest absolute percentage departure from the ideal population.
\paragraph{Shape.}
We report the unweighted mean of district Polsby--Popper scores $4\pi A/P^2$ for area $A$ and perimeter $P$. We use the full 2020 Census TIGER/Line outlines including water in Albers equal-area coordinates (EPSG 3338 for Alaska and 5070 elsewhere). Coastlines and holes can lower the score. Compactness did not enter the optimization.
\par\medskip\noindent\small Sources include the US Census Bureau and the Redistricting Data Hub. The interactive atlas gives the district scores and two further compactness measures.
\begingroup\sffamily''')
for i,(state,group) in enumerate(itertools.groupby(rows,key=lambda r:r['state'])):
    out.append(r'\clearpage\hypertarget{sheet'+str(i)+r'}{}\subsection*{'+state+r'\hfill\normalfont\small\hyperref[maps]{State index}}')
    g=list(group)
    h=2.35 if len(g)==3 else 3.65
    for r in g:
        k=r['case']
        assert Path('atlas/maps/'+k+'.png').is_file()
        a=r['chamber']
        out.append(rf'''\noindent\begin{{minipage}}[c][{h+0.38:.2f}in][c]{{.286\linewidth}}\raggedright
{{\color{{SeriesBlue}}\bfseries {a}}}\par\smallskip
\small {r['k']} districts\par
{r['whole']} of {r['counties']} whole\par
{r['upper']} splits\par\medskip
\footnotesize\color{{SeriesText}}District population\par
{int(r['min_population']):,}--{int(r['max_population']):,}\par
Max. deviation {float(r['max_abs_pct']):.2f}\%\par
Mean PP {float(scores[k]['mean_polsby_popper']):.3f}\par
\end{{minipage}}\hfill
\begin{{minipage}}[c]{{.70\linewidth}}\centering
\href{{https://roberthildebrand.github.io/AI-papers/whole-counties/atlas/map.html?plan={k}}}{{\includegraphics[trim=0 139 0 198,clip,width=\linewidth,height={h}in,keepaspectratio]{{atlas/maps/{k}.png}}}}\end{{minipage}}\par''')
        if r!=g[-1]:out.append(r'{\color{SeriesText!25}\hrule}\smallskip')
out.append(r'\endgroup')
Path('compendium.tex').write_text('\n'.join(out)+'\n')

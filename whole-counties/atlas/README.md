# County splits · 140-plan atlas

[Browse maps and filter by state, chamber or extra splits](https://roberthildebrand.github.io/AI-papers/whole-counties/atlas/) · [Paper](../main.pdf) · [Verification](../README.md)

Select a map in the atlas to zoom, pan, or look up a district or county. In the [Florida example](https://roberthildebrand.github.io/AI-papers/whole-counties/atlas/map.html?plan=FL_CD), switch to Counties and select Hillsborough to see which four districts meet it. Population counts use every block. Interactive outlines are simplified for display.

## Compare the two objectives

[Compare plans](https://roberthildebrand.github.io/AI-papers/whole-counties/atlas/compare.html?plan=MD_CD) for any of the 140 cases. Plan A is the minimum-split assignment from Shahmizad and Buchanan used to start the paired experiment. Plan B maximizes whole counties and then minimizes splits. Both plans have been checked on the reconstructed block graph. In 73 cases the two assignments are identical. In the other 67 cases, splits move between counties, even when the statewide total stays the same.

[County comparison CSV](comparison.csv) gives every county in every case. The signed change is B minus A. District IDs are local to each plan. A county is redrawn when the partition of its blocks changes even though its split count stays constant. To check for the same partition, the occupied pairs of district labels within a county must map one-to-one in both directions. Changes outside the county do not count. We include all blocks regardless of population.

To rebuild the comparisons after building the atlas and compiling rings, run in this directory

    python3 compare_data.py ../data/comparison-starts.zip
    python3 compare_table.py

The [starting labels](../data/comparison-starts.zip) are XZ-compressed unsigned 16-bit little-endian district numbers in ascending GEOID20 order. The generator validates each decompressed assignment against seed_sha256 in Frozen-140.csv. Use a fresh cache/baseline directory when replacing source geometry. The second step cross-checks population, blocks and county counts on both layers.

### Dave’s Redistricting

Use **Download DRA CSV** on a map. The browser verifies the district labels against the plan checksum and creates a two-column GEOID,DISTRICT file. In [Dave’s Redistricting](https://davesredistricting.org/), create a 2020 map for that state and district count, then import the CSV using Color Map from File. See the [Data Hub guide](https://redistrictingdatahub.org/tools/choose-your-own-mapping-tool/how-to-import-and-export-maps-across-mapping-tools/). No plan is automatically sent or published. The benchmark graph has supplemental connections, so a different mapping service may report different connectivity.

The map links below open individual PNGs. Each state ZIP contains a CSV with a **15-character text** GEOID20, 2020 population and one district column per available chamber. Districts start at 1. The underlying binary labels start at 0. No ranking or party is encoded by the district colors. The maps include water and blocks with no residents. These research plans do not establish compliance with all legal requirements.

## Recreate a plan

For example, download [Florida's ZIP](assignments/FL.zip) and select the FL_CD column. In QGIS load the [Florida Census blocks](https://www2.census.gov/geo/tiger/TIGER2020/TABBLOCK20/tl_2020_12_tabblock20.zip) and add the unzipped CSV as a table, disabling automatic type detection to preserve leading zeros. Join on GEOID20. Dissolve the joined blocks by FL_CD, allowing multipart districts. For another state use its two-digit state FIPS in the [TIGER/Line directory](https://www2.census.gov/geo/tiger/TIGER2020/TABBLOCK20/). Geometric contact can differ from connectivity under the benchmark's supplemental edges.

From a checkout, run these commands in this directory with Python 3. They use only the standard library.

    python3 export_plan.py FL_CD florida.csv
    python3 verify_atlas.py

The first command creates a two-column assignment file and checks its checksum. The second reconstructs every archived plan and checks its populations, county scores and intersection counts. See [the graph checker](../check_plans.py) for the separate connectivity test.

## Statistics

- [Plans](plans.csv) includes bounds, blocks, population range, maximum absolute deviation from the exact mean in percent, county fragmentation, population in divided counties and Census land area. Each resident of a divided county is counted once.
- [Districts](districts.csv) gives population, signed percent deviation, block count, land area and county contacts for each district.
- [County results](counties.csv) gives population, block count, number of districts, splits and largest district intersection by population. Read county_fips as five characters.
- [County–district intersections](intersections.csv) gives population, area in square meters and block count for every nonempty pair, even if all its blocks have zero population.

## Maps by state

State | Congress | Senate or unicameral | House | Assignments
---|---|---|---|---
Alabama | [AL_CD](maps/AL_CD.png) | [AL_SS](maps/AL_SS.png) | [AL_SH](maps/AL_SH.png) | [AL ZIP](assignments/AL.zip)
Alaska | — | [AK_SS](maps/AK_SS.png) | [AK_SH](maps/AK_SH.png) | [AK ZIP](assignments/AK.zip)
Arizona | [AZ_CD](maps/AZ_CD.png) | [AZ_SS](maps/AZ_SS.png) | [AZ_SH](maps/AZ_SH.png) | [AZ ZIP](assignments/AZ.zip)
Arkansas | [AR_CD](maps/AR_CD.png) | [AR_SS](maps/AR_SS.png) | [AR_SH](maps/AR_SH.png) | [AR ZIP](assignments/AR.zip)
California | [CA_CD](maps/CA_CD.png) | [CA_SS](maps/CA_SS.png) | [CA_SH](maps/CA_SH.png) | [CA ZIP](assignments/CA.zip)
Colorado | [CO_CD](maps/CO_CD.png) | [CO_SS](maps/CO_SS.png) | [CO_SH](maps/CO_SH.png) | [CO ZIP](assignments/CO.zip)
Connecticut | [CT_CD](maps/CT_CD.png) | [CT_SS](maps/CT_SS.png) | [CT_SH](maps/CT_SH.png) | [CT ZIP](assignments/CT.zip)
Delaware | — | [DE_SS](maps/DE_SS.png) | [DE_SH](maps/DE_SH.png) | [DE ZIP](assignments/DE.zip)
Florida | [FL_CD](maps/FL_CD.png) | [FL_SS](maps/FL_SS.png) | [FL_SH](maps/FL_SH.png) | [FL ZIP](assignments/FL.zip)
Georgia | [GA_CD](maps/GA_CD.png) | [GA_SS](maps/GA_SS.png) | [GA_SH](maps/GA_SH.png) | [GA ZIP](assignments/GA.zip)
Idaho | [ID_CD](maps/ID_CD.png) | [ID_SS](maps/ID_SS.png) | [ID_SH](maps/ID_SH.png) | [ID ZIP](assignments/ID.zip)
Illinois | [IL_CD](maps/IL_CD.png) | [IL_SS](maps/IL_SS.png) | [IL_SH](maps/IL_SH.png) | [IL ZIP](assignments/IL.zip)
Indiana | [IN_CD](maps/IN_CD.png) | [IN_SS](maps/IN_SS.png) | [IN_SH](maps/IN_SH.png) | [IN ZIP](assignments/IN.zip)
Iowa | [IA_CD](maps/IA_CD.png) | [IA_SS](maps/IA_SS.png) | [IA_SH](maps/IA_SH.png) | [IA ZIP](assignments/IA.zip)
Kansas | [KS_CD](maps/KS_CD.png) | [KS_SS](maps/KS_SS.png) | [KS_SH](maps/KS_SH.png) | [KS ZIP](assignments/KS.zip)
Kentucky | [KY_CD](maps/KY_CD.png) | [KY_SS](maps/KY_SS.png) | [KY_SH](maps/KY_SH.png) | [KY ZIP](assignments/KY.zip)
Louisiana | [LA_CD](maps/LA_CD.png) | [LA_SS](maps/LA_SS.png) | [LA_SH](maps/LA_SH.png) | [LA ZIP](assignments/LA.zip)
Maine | [ME_CD](maps/ME_CD.png) | [ME_SS](maps/ME_SS.png) | [ME_SH](maps/ME_SH.png) | [ME ZIP](assignments/ME.zip)
Maryland | [MD_CD](maps/MD_CD.png) | [MD_SS](maps/MD_SS.png) | [MD_SH](maps/MD_SH.png) | [MD ZIP](assignments/MD.zip)
Massachusetts | [MA_CD](maps/MA_CD.png) | [MA_SS](maps/MA_SS.png) | [MA_SH](maps/MA_SH.png) | [MA ZIP](assignments/MA.zip)
Michigan | [MI_CD](maps/MI_CD.png) | [MI_SS](maps/MI_SS.png) | [MI_SH](maps/MI_SH.png) | [MI ZIP](assignments/MI.zip)
Minnesota | [MN_CD](maps/MN_CD.png) | [MN_SS](maps/MN_SS.png) | [MN_SH](maps/MN_SH.png) | [MN ZIP](assignments/MN.zip)
Mississippi | [MS_CD](maps/MS_CD.png) | [MS_SS](maps/MS_SS.png) | [MS_SH](maps/MS_SH.png) | [MS ZIP](assignments/MS.zip)
Missouri | [MO_CD](maps/MO_CD.png) | [MO_SS](maps/MO_SS.png) | [MO_SH](maps/MO_SH.png) | [MO ZIP](assignments/MO.zip)
Montana | [MT_CD](maps/MT_CD.png) | [MT_SS](maps/MT_SS.png) | [MT_SH](maps/MT_SH.png) | [MT ZIP](assignments/MT.zip)
Nebraska | [NE_CD](maps/NE_CD.png) | [NE_SS](maps/NE_SS.png) | — | [NE ZIP](assignments/NE.zip)
Nevada | [NV_CD](maps/NV_CD.png) | [NV_SS](maps/NV_SS.png) | [NV_SH](maps/NV_SH.png) | [NV ZIP](assignments/NV.zip)
New Hampshire | [NH_CD](maps/NH_CD.png) | [NH_SS](maps/NH_SS.png) | [NH_SH](maps/NH_SH.png) | [NH ZIP](assignments/NH.zip)
New Jersey | [NJ_CD](maps/NJ_CD.png) | [NJ_SS](maps/NJ_SS.png) | [NJ_SH](maps/NJ_SH.png) | [NJ ZIP](assignments/NJ.zip)
New Mexico | [NM_CD](maps/NM_CD.png) | [NM_SS](maps/NM_SS.png) | [NM_SH](maps/NM_SH.png) | [NM ZIP](assignments/NM.zip)
New York | [NY_CD](maps/NY_CD.png) | [NY_SS](maps/NY_SS.png) | [NY_SH](maps/NY_SH.png) | [NY ZIP](assignments/NY.zip)
North Carolina | [NC_CD](maps/NC_CD.png) | [NC_SS](maps/NC_SS.png) | [NC_SH](maps/NC_SH.png) | [NC ZIP](assignments/NC.zip)
North Dakota | — | [ND_SS](maps/ND_SS.png) | [ND_SH](maps/ND_SH.png) | [ND ZIP](assignments/ND.zip)
Ohio | [OH_CD](maps/OH_CD.png) | [OH_SS](maps/OH_SS.png) | [OH_SH](maps/OH_SH.png) | [OH ZIP](assignments/OH.zip)
Oklahoma | [OK_CD](maps/OK_CD.png) | [OK_SS](maps/OK_SS.png) | [OK_SH](maps/OK_SH.png) | [OK ZIP](assignments/OK.zip)
Oregon | [OR_CD](maps/OR_CD.png) | [OR_SS](maps/OR_SS.png) | [OR_SH](maps/OR_SH.png) | [OR ZIP](assignments/OR.zip)
Pennsylvania | [PA_CD](maps/PA_CD.png) | [PA_SS](maps/PA_SS.png) | [PA_SH](maps/PA_SH.png) | [PA ZIP](assignments/PA.zip)
Rhode Island | [RI_CD](maps/RI_CD.png) | [RI_SS](maps/RI_SS.png) | [RI_SH](maps/RI_SH.png) | [RI ZIP](assignments/RI.zip)
South Carolina | [SC_CD](maps/SC_CD.png) | [SC_SS](maps/SC_SS.png) | [SC_SH](maps/SC_SH.png) | [SC ZIP](assignments/SC.zip)
South Dakota | — | [SD_SS](maps/SD_SS.png) | [SD_SH](maps/SD_SH.png) | [SD ZIP](assignments/SD.zip)
Tennessee | [TN_CD](maps/TN_CD.png) | [TN_SS](maps/TN_SS.png) | [TN_SH](maps/TN_SH.png) | [TN ZIP](assignments/TN.zip)
Texas | [TX_CD](maps/TX_CD.png) | [TX_SS](maps/TX_SS.png) | [TX_SH](maps/TX_SH.png) | [TX ZIP](assignments/TX.zip)
Utah | [UT_CD](maps/UT_CD.png) | [UT_SS](maps/UT_SS.png) | [UT_SH](maps/UT_SH.png) | [UT ZIP](assignments/UT.zip)
Vermont | — | [VT_SS](maps/VT_SS.png) | [VT_SH](maps/VT_SH.png) | [VT ZIP](assignments/VT.zip)
Virginia | [VA_CD](maps/VA_CD.png) | [VA_SS](maps/VA_SS.png) | [VA_SH](maps/VA_SH.png) | [VA ZIP](assignments/VA.zip)
Washington | [WA_CD](maps/WA_CD.png) | [WA_SS](maps/WA_SS.png) | [WA_SH](maps/WA_SH.png) | [WA ZIP](assignments/WA.zip)
West Virginia | [WV_CD](maps/WV_CD.png) | [WV_SS](maps/WV_SS.png) | [WV_SH](maps/WV_SH.png) | [WV ZIP](assignments/WV.zip)
Wisconsin | [WI_CD](maps/WI_CD.png) | [WI_SS](maps/WI_SS.png) | [WI_SH](maps/WI_SH.png) | [WI ZIP](assignments/WI.zip)
Wyoming | — | [WY_SS](maps/WY_SS.png) | [WY_SH](maps/WY_SH.png) | [WY ZIP](assignments/WY.zip)

## Regenerate maps and tables

Use a working copy of the repository on a little-endian machine with a C++17 compiler, Python 3.12, NumPy, Matplotlib, Pillow, NetworkX, Shapely and pyproj. The Census archives total about 10 GB. Skip the download if the 49 ZIPs are already in raw, named by state FIPS. Start with an empty cache when changing solutions. For the published assignment files the precomputed maps and tables are sufficient.

    python3 get.py
    shasum -a 256 -c tiger.sha256
    c++ -std=c++17 -O3 rings.cpp -o rings
    python3 build.py
    python3 tables.py
    python3 render.py
    python3 figures.py
    curl -fL https://www2.census.gov/geo/tiger/TIGER2020/COUNTY/tl_2020_us_county.zip -o raw/counties.zip
    python3 vectors.py
    python3 gallery.py

    python3 verify_atlas.py

Serve the directory over HTTP for local viewing. Open index.html in a recent browser with DecompressionStream support. HTTPS or localhost is needed to check DRA exports.

The renderer cancels internal block edges at Census coordinate precision and joins the remaining directed edges into rings. It uses Alaska Albers for Alaska and CONUS Albers elsewhere. Streets, labels and political data are absent. Rendered colors are local to each map. Small intersections may be invisible at screen resolution. For precise membership use the CSVs. Geometry and populations are from 2020 Census TIGER/Line tabulation blocks. The assignment files contain no raw adjacency lists.

This analysis was conducted using data from the Redistricting Data Hub. This data was generated using data from the Redistricting Data Hub. See [source details and terms](../README.md).

## Streets and compactness

The plain map works without external tiles. Streets uses the bundled Leaflet 1.9.4 distribution (see leaflet/LICENSE) and makes on-demand requests for the visible tiles to OpenStreetMap. The opacity control changes the district fill. The road map is for orientation only. See the [tile policy](https://operations.osmfoundation.org/policies/tiles/). For heavy traffic switch to an appropriate provider.

Run `python3 compact.py` after building the ring cache, with Shapely 2.1. It generates compactness.csv, shape-summary.csv and the state metrics arrays in vectors. Each district row in an array follows compactness.csv column order after the district number. Areas and perimeters use the projected full rings with water, prior to display simplification. We sum signed areas including holes before taking the absolute value and include all boundary lengths. Scores use the district area divided by the area of a circle of equal perimeter (Polsby–Popper), its smallest enclosing circle (Reock), and its convex hull. Summary statistics give each district one vote. Streets inverts the same Albers coordinates after display simplification, leaving Alaska unwrapped around its central meridian.

After updating the audit, run `python3 -B evidence.py` in this directory. It matches all 140 plan scores to [the case table](../cert/status.csv) before writing the evidence labels in catalog.json.

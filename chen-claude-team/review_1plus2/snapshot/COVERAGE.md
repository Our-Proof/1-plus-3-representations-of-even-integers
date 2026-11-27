# Coverage for prime plus \(P_2\)

**Conditional theorem.** Under Dirichlet–GRH, every even \(N\ge4\) has a representation \(N=p+m\) with \(p\) prime, \(m\ge2\), and \(\Omega(m)\le2\). The finite certificate proves this for every even \(N\) with \(42.83\le\log N\le4600\). Its lower endpoint overlaps the published Goldbach computation, and its upper endpoint meets the explicit linear sieve half-line. See [the English manuscript](paper/Chen_under_GRH.tex) and [the finite analytic bounds](CERTIFICATE.md).

## Closed cells

Margins are in units \(XV_N(z)\), with \(X=N/6\) in the quadratic-weight rows below 106 and \(X=N/2\) in the remaining rows. Each of the 2,020 cells admits a choice of the listed conversion levels. Each run tests the cell endpoints as exact rationals.

| Closed range of \(\log N\) | Cells | Logged minimum margin | Replay log |
|---|---:|---:|---|
| \([42.83,43]\) | 1 | \(0.005563912\) | [42.83–43](cover-primitive-42p83-43.log) |
| \([43,45]\) | 16 | \(0.006856542\) | [43–45](cover-primitive-43-45.log) |
| \([45,48]\) | 12 | \(0.003713050\) | [45–48](cover-primitive-45-48.log) |
| \([48,50]\) | 8 | \(0.005393960\) | [48–50](cover-primitive-48-50.log) |
| \([50,55]\) | 20 | \(0.002619240\) | [50–55](cover-primitive-50-55.log) |
| \([55,58.5]\) | 14 | \(0.011663729\) | [55–58.5](cover-primitive-55-58p5.log) |
| \([58.5,58.75]\) | 16 | \(0.000291372\) | [58.5–58.75](cover-pruned-58p5-58p75.log) |
| \([58.75,59.25]\) | 16 | \(0.000312186\) | [58.75–59.25](cover-pruned-58p75-59p25.log) |
| \([59.25,59.3125]\) | 16 | \(0.000158457\) | [59.25–59.3125](cover-first-factor-split-59p25-59p3125.log) |
| \([59.3125,59.375]\) | 16 | \(0.000011898\) | [59.3125–59.375](cover-separated-59p3125-59p375.log) |
| \([59.375,59.5]\) | 32 | \(0.000048834\) | [59.375–59.5](cover-separated-59p375-59p5.log) |
| \([59.5,59.625]\) | 32 | \(0.000161211\) | [59.5–59.625](cover-separated-59p5-59p625.log) |
| \([59.625,60]\) | 24 | \(0.000070554\) | [59.625–60](cover-separated-59p625-60.log) |
| \([60,60.25]\) | 32 | \(0.000487951\) | [60–60.25](cover-separated-60-60p25.log) |
| \([60.25,61]\) | 24 | \(0.000334856\) | [60.25–61](cover-separated-60p25-61.log) |
| \([61,61.25]\) | 32 | \(0.000309906\) | [61–61.25](cover-tapered-61-61p25.log) |
| \([61.25,62]\) | 24 | \(0.001471446\) | [61.25–62](cover-separated-61p25-62.log) |
| \([62,63]\) | 32 | \(0.000246089\) | [62–63](cover-complementary-62-63.log) |
| \([63,64]\) | 16 | \(0.000579693\) | [63–64](cover-complementary-63-64.log) |
| \([64,65.0625]\) | 17 | \(0.001537091\) | [64–65.0625](cover-complementary-64-65p0625.log) |
| \([65.0625,65.125]\) | 16 | \(0.000103684\) | [65.0625–65.125](cover-upper-ramp-65p0625-65p125.log) |
| \([65.125,65.25]\) | 16 | \(0.000231384\) | [65.125–65.25](cover-upper-ramp-65p125-65p25-low-z.log) |
| \([65.25,65.5]\) | 16 | \(0.000167071\) | [65.25–65.5](cover-upper-ramp-65p25-65p5.log) |
| \([65.5,66.25]\) | 24 | \(0.000138409\) | [65.5–66.25](cover-upper-ramp-65p5-66p25.log) |
| \([66.25,66.5]\) | 16 | \(0.001371303\) | [66.25–66.5](cover-upper-ramp-66p25-66p5.log) |
| \([66.5,67]\) | 16 | \(0.001356272\) | [66.5–67](cover-upper-ramp-66p5-67.log) |
| \([67,68]\) | 16 | \(0.001009290\) | [67–68](cover-upper-ramp-67-68.log) |
| \([68,68.5]\) | 8 | \(0.001141720\) | [68–68.5](cover-cumulative-zero-68-68p5.log) |
| \([68.5,70]\) | 24 | \(0.001566859\) | [68.5–70](cover-cumulative-zero-68p5-70-fine.log) |
| \([70,70.375]\) | 6 | \(0.003891368\) | [70–70.375](cover-cumulative-zero-70-70p375.log) |
| \([70.375,73]\) | 14 | \(0.000250394\) | [Rows from 70.375](cover-cumulative-zero-70-73.log) |
| \([73,76.75]\) | 15 | \(0.000869992\) | [73–76.75](cover-cumulative-zero-73-76p75.log) |
| \([76.75,77]\) | 16 | \(0.000716876\) | [76.75–77](cover-wide-zero-76p75-77.log) |
| \([77,77.5]\) | 32 | \(0.000954490\) | [77–77.5](cover-wide-zero-77-77p5.log) |
| \([77.5,78.25]\) | 24 | \(0.000959057\) | [77.5–78.25](cover-wide-zero-77p5-78p25.log) |
| \([78.25,79.25]\) | 16 | \(0.000812183\) | [78.25–79.25](cover-wide-zero-78p25-79p25.log) |
| \([79.25,79.5]\) | 32 | \(0.000077283\) | [79.25–79.5](cover-primitive-zeta-79p25-79p5.log) |
| \([79.5,79.75]\) | 16 | \(0.000122479\) | [79.5–79.75](cover-primitive-zeta-79p5-79p75.log) |
| \([79.75,80]\) | 16 | \(0.000192463\) | [79.75–80](cover-primitive-zeta-79p75-80.log) |
| \([80,80.25]\) | 16 | \(0.000444542\) | [80–80.25](cover-primitive-zeta-80-80p25.log) |
| \([80.25,80.625]\) | 12 | \(0.000305891\) | [80.25–80.625](cover-primitive-zeta-80p25-80p625.log) |
| \([80.625,81]\) | 12 | \(0.000571139\) | [80.625–81](cover-primitive-zeta-80p625-81.log) |
| \([81,81.5]\) | 32 | \(0.000649417\) | [81–81.5](cover-primitive-zero-81-81p5.log) |
| \([81.5,82.5]\) | 32 | \(0.000635019\) | [81.5–82.5](cover-primitive-zero-81p5-82p5.log) |
| \([82.5,84]\) | 24 | \(0.000584491\) | [82.5–84](cover-primitive-zero-82p5-84.log) |
| \([84,84.5]\) | 16 | \(0.000451993\) | [84–84.5](cover-primitive-84-84p5.log) |
| \([84.5,85]\) | 16 | \(0.000888453\) | [84.5–85](cover-primitive-84p5-85.log) |
| \([85,86]\) | 16 | \(0.000423078\) | [85–86](cover-primitive-85-86.log) |
| \([86,86.125]\) | 8 | \(0.000045526\) | [86–86.125](cover-sharp-86-86p125.log) |
| \([86.125,86.25]\) | 8 | \(0.000103393\) | [86.125–86.25](cover-sharp-86p125-86p25.log) |
| \([86.25,86.375]\) | 8 | \(0.000225567\) | [86.25–86.375](cover-sharp-86p25-86p375.log) |
| \([86.375,86.5]\) | 8 | \(0.000110806\) | [86.375–86.5](cover-sharp-86p375-86p5.log) |
| \([86.5,86.625]\) | 8 | \(0.000190157\) | [86.5–86.625](cover-sharp-86p5-86p625.log) |
| \([86.625,86.75]\) | 8 | \(0.000296554\) | [86.625–86.75](cover-sharp-86p625-86p75.log) |
| \([86.75,86.875]\) | 8 | \(0.000310970\) | [86.75–86.875](cover-sharp-86p75-86p875.log) |
| \([86.875,87]\) | 8 | \(0.000492945\) | [86.875–87](cover-sharp-86p875-87.log) |
| \([87,88]\) | 32 | \(0.000220538\) | [87–88](cover-sharp-87-88.log) |
| \([88,89]\) | 16 | \(0.000107155\) | [88–89](cover-sharp-88-89.log) |
| \([89,89.75]\) | 12 | \(0.000564124\) | [89–89.75](cover-sharp-89-89p75.log) |
| \([89.75,90.5]\) | 24 | \(0.000586849\) | [89.75–90.5](cover-hybrid-89p75-90p5.log) |
| \([90.5,91.25]\) | 12 | \(0.000225174\) | [90.5–91.25](cover-hybrid-90p5-91p25.log) |
| \([91.25,91.375]\) | 8 | \(0.000181925\) | [91.25–91.375](cover-beta-91p25-91p375.log) |
| \([91.375,91.5]\) | 8 | \(0.000271276\) | [91.375–91.5](cover-beta-91p375-91p5.log) |
| \([91.5,92.5]\) | 32 | \(0.000089028\) | [91.5–92.5](cover-beta-91p5-92p5.log) |
| \([92.5,93]\) | 8 | \(0.000151423\) | [92.5–93](cover-beta-92p5-93.log) |
| \([93,94]\) | 16 | \(0.000132828\) | [93–94](cover-beta-93-94.log) |
| \([94,95.5]\) | 24 | \(0.000793708\) | [94–95.5](cover-beta-94-95p5.log) |
| \([95.5,97.875]\) | 19 | \(0.000402729\) | [95.5–97.875](cover-beta-95p5-97p875.log) |
| \([97.875,99]\) | 18 | \(0.000141008\) | [Rows from 97.875](cover-beta-97p5-99.log) |
| \([99,101]\) | 32 | \(0.000678438\) | [99–101](cover-beta-99-101.log) |
| \([101,103]\) | 32 | \(0.001537728\) | [101–103](cover-beta-101-103.log) |
| \([103,106]\) | 24 | \(0.001169060\) | [103–106](beta-frontier-exact.log) |
| \([106,107.5]\) | 24 | \(0.000581157\) | [106–107.5](cover-106-107p5.log) |
| \([107.5,109]\) | 12 | \(0.000318260\) | [107.5–109](cover-107p5-109.log) |
| \([109,111.75]\) | 22 | \(0.000949299\) | [109–111.75](cover-109-111p75.log) |
| \([111.75,115]\) | 13 | \(0.000146541\) | [Rows from 111.75](cover-110-115.log) |
| \([115,116.5]\) | 12 | \(0.003716945\) | [115–116.5](cover-115-116p5.log) |
| \([116.5,122]\) | 15 | \(0.000187018\) | [Rows from 116.5](cover-115-122.log) |
| \([122,130.5]\) | 17 | \(0.000622684\) | [122–130.5](cover-122-130p5.log) |
| \([130.5,131.5]\) | 16 | \(0.000496771\) | [130.5–131.5](cover-130p5-131p5.log) |
| \([131.5,133]\) | 12 | \(0.000086906\) | [131.5–133](cover-131p5-133.log) |
| \([133,136]\) | 24 | \(0.000071091\) | [133–136](cover-133-136.log) |
| \([136,140.25]\) | 34 | \(0.000307538\) | [136–140.25](cover-136-140p25.log) |
| \([140.25,146]\) | 23 | \(0.000002078\) | [Rows from 140.25](cover-139-146.log) |
| \([146,151]\) | 20 | \(0.001471829\) | [146–151](cover-146-151.log) |
| \([151,168]\) | 34 | \(0.000103376\) | [Rows from 151](cover-146-168.log) |
| \([168,169]\) | 8 | \(0.000238803\) | [168–169](cover-168-169.log) |
| \([169,174]\) | 40 | \(0.000755143\) | [169–174](cover-169-174.log) |
| \([174,181]\) | 28 | \(0.001190778\) | [174–181](cover-174-181.log) |
| \([181,189]\) | 16 | \(0.000887878\) | [181–189](cover-181-189.log) |
| \([189,193]\) | 32 | \(0.000072174\) | [189–193](cover-189-193.log) |
| \([193,200]\) | 28 | \(0.000147532\) | [193–200](cover-193-200.log) |
| \([200,228]\) | 56 | \(0.000689951\) | [200–228](cover-200-228.log) |
| \([228,260]\) | 16 | \(0.001184028\) | [228–260](cover-own-tail-228-260.log) |
| \([260,310]\) | 20 | \(0.006408084\) | [260–310](cover-own-tail-260-310-fine.log) |
| \([310,350]\) | 8 | \(0.000295720\) | [310–350](cover-own-tail-310-350-replay.log) |
| \([350,430]\) | 20 | \(0.006709785\) | [350–430](cover-own-tail-350-430-fine.log) |
| \([430,550]\) | 15 | \(0.001252855\) | [430–550](cover-own-tail-430-550-replay.log) |
| \([550,900]\) | 35 | \(0.008594608\) | [550–900](cover-own-tail-550-900.log) |
| \([900,980]\) | 8 | \(0.017630769\) | [900–980](cover-own-tail-900-980-fine.log) |
| \([980,1600]\) | 31 | \(0.000343267\) | [980–1600](cover-own-tail-980-1600-replay.log) |
| \([1600,1845]\) | 17 | \(0.016230218\) | [1600–1845](cover-own-tail-1600-1845-fine.log) |
| \([1845,3000]\) | 33 | \(0.000537769\) | [1845–3000](cover-own-tail-1845-3000-replay.log) |
| \([3000,3600]\) | 15 | \(0.021913648\) | [3000–3600](cover-own-tail-3000-3600-replay.log) |
| \([3600,4600]\) | 20 | \(0.023390505\) | [3600–4600](cover-own-tail-3600-4600-replay.log) |

Run the following commands from this directory with Python assertions enabled. Where a log starts before the corresponding table range, use the rows from the stated endpoint. The replay commands start at the certified endpoints. For earlier runs, replay can give higher margins because the current program uses sharper directed progression, harmonic, and Mellin bounds. `python -B check_coverage.py` audits the exact rational joins and the recorded margins against the table.

```powershell
python -B spectral.py --cover 42.83 43 --width .17 --z .096 --y .355 --theta .300 .315 .3375 .3525 --mass-refine 4 --long-upper-ramp .8 --fold-small 19 --full-conductors --split .30 .55 .77 .9 --ordinary-pruned --ordinary-pruned-min-log 10 --ordinary-primitive --ordinary-fold 47 --ordinary-level .58 --hybrid-spacings --beta-weight --primitive-moments --exact-log 19 --prime-spacings --prime-log-steps 4 --complementary-ramp .8 --separate-levels
python -B spectral.py --cover 43 45 --width .125 --z .096 --y .355 --theta .290 .300 .315 .335 .350 .365 .380 --mass-refine 4 --long-upper-ramp .8 --fold-small 47 --split .30 .55 .77 .9 --ordinary-pruned --ordinary-pruned-min-log 13 --ordinary-primitive --ordinary-fold 47 --ordinary-level .58 --hybrid-spacings --beta-weight --primitive-moments --exact-log 19 --prime-spacings --prime-log-steps 4 --complementary-ramp .8 --separate-levels
python -B spectral.py --cover 45 48 --width .25 --z .096 --y .355 --theta .290 .300 .315 .335 .350 .365 .380 --mass-refine 4 --long-upper-ramp .8 --fold-small 47 --split .30 .55 .77 .9 --ordinary-pruned --ordinary-pruned-min-log 13 --ordinary-primitive --ordinary-fold 47 --ordinary-level .58 --hybrid-spacings --beta-weight --primitive-moments --exact-log 19 --prime-spacings --prime-log-steps 4 --complementary-ramp .8 --separate-levels
python -B spectral.py --cover 48 50 --width .25 --z .096 --y .355 --theta .290 .300 .315 .335 .350 .365 .380 --mass-refine 4 --long-upper-ramp .8 --fold-small 47 --split .30 .55 .77 .9 --ordinary-pruned --ordinary-pruned-min-log 13 --ordinary-primitive --ordinary-fold 47 --ordinary-level .58 --hybrid-spacings --beta-weight --primitive-moments --exact-log 19 --prime-spacings --prime-log-steps 4 --complementary-ramp .8 --separate-levels
python -B spectral.py --cover 50 55 --width .25 --theta .330 .342 .354 .366 .378 .390 .402 --grid-step .125 --z .0945 --y .3485 --mass-refine 6 --middle-ramp .025 --long-upper-ramp .8 --fold-small 47 --split .66 .88 --ordinary-pruned --ordinary-pruned-min-log 13 --ordinary-primitive --ordinary-fold 47 --ordinary-level .54 --hybrid-spacings --beta-weight --primitive-moments --exact-log 19 --prime-spacings --prime-log-steps 4 --complementary-ramp .8 --separate-levels
python -B spectral.py --cover 55 58.5 --width .25 --theta .342 .354 .366 .378 .390 .402 --grid-step .125 --z .0945 --y .3485 --mass-refine 6 --middle-ramp .025 --long-upper-ramp .8 --fold-small 47 --split .66 .88 --ordinary-pruned --ordinary-pruned-min-log 13 --ordinary-primitive --ordinary-fold 47 --ordinary-level .54 --hybrid-spacings --beta-weight --primitive-moments --exact-log 19 --prime-spacings --prime-log-steps 4 --complementary-ramp .8 --separate-levels
python -B spectral.py --cover 58.5 58.75 --width .015625 --grid-step .125 --z .0945 --y .3485 --theta .342 .348 .354 .360 .366 .372 .378 .384 .390 .396 .402 --mass-refine 6 --middle-ramp .025 --long-upper-ramp .8 --ordinary-pruned --ordinary-pruned-min-log 13 --ordinary-fold 47 --fold-small 47 --hybrid-spacings --beta-weight --primitive-moments --prime-spacings --exact-log 19 --split .66 .88 --prime-log-steps 4 --complementary-ramp .8 --separate-levels
python -B spectral.py --cover 58.75 59.25 --width .03125 --grid-step .125 --z .0945 --y .3485 --theta .342 .348 .354 .360 .366 .372 .378 .384 .390 .396 .402 --mass-refine 6 --middle-ramp .025 --long-upper-ramp .8 --ordinary-pruned --ordinary-pruned-min-log 13 --ordinary-fold 47 --fold-small 47 --hybrid-spacings --beta-weight --primitive-moments --prime-spacings --exact-log 19 --split .66 .88 --prime-log-steps 4 --complementary-ramp .8 --separate-levels
python -B spectral.py --cover 59.25 59.3125 --width .00390625 --grid-step .125 --z .0935 --y .349 --theta .348 .354 .360 .366 .372 .378 .384 .390 .396 .402 --mass-refine 6 --middle-ramp .025 --long-upper-ramp .8 --ordinary-fold 47 --fold-small 47 --hybrid-spacings --beta-weight --primitive-moments --prime-spacings --exact-log 19 --split .66 .88 --prime-log-steps 4 --complementary-ramp .8 --separate-levels
python -B spectral.py --cover 59.3125 59.375 --width .00390625 --grid-step .125 --z .0935 --y .349 --theta .350 .356 .360 .364 .368 .372 .376 .380 .384 .388 .392 .396 --mass-refine 6 --middle-ramp .025 --long-upper-ramp .8 --ordinary-fold 47 --fold-small 47 --hybrid-spacings --beta-weight --primitive-moments --prime-spacings --exact-log 19 --split .54 .8 --prime-log-steps 4 --complementary-ramp .8 --separate-levels
python -B spectral.py --cover 59.375 59.5 --width .00390625 --grid-step .125 --z .0935 --y .349 --theta .350 .356 .360 .364 .368 .372 .376 .380 .384 .388 .392 .396 --mass-refine 6 --middle-ramp .025 --long-upper-ramp .8 --ordinary-fold 47 --fold-small 47 --hybrid-spacings --beta-weight --primitive-moments --prime-spacings --exact-log 19 --split .54 .8 --prime-log-steps 4 --complementary-ramp .8 --separate-levels
python -B spectral.py --cover 59.5 59.625 --width .00390625 --grid-step .125 --z .0935 --y .349 --theta .350 .356 .360 .364 .368 .372 .376 .380 .384 .388 .392 .396 --mass-refine 6 --middle-ramp .025 --long-upper-ramp .8 --ordinary-fold 47 --fold-small 47 --hybrid-spacings --beta-weight --primitive-moments --prime-spacings --exact-log 19 --split .54 .8 --prime-log-steps 4 --complementary-ramp .8 --separate-levels
python -B spectral.py --cover 59.625 60 --width .015625 --grid-step .125 --z .0935 --y .349 --theta .350 .356 .360 .364 .368 .372 .376 .380 .384 .388 .392 .396 --mass-refine 6 --middle-ramp .025 --long-upper-ramp .8 --ordinary-fold 47 --fold-small 47 --hybrid-spacings --beta-weight --primitive-moments --prime-spacings --exact-log 19 --split .54 .8 --prime-log-steps 4 --complementary-ramp .8 --separate-levels
python -B spectral.py --cover 60 60.25 --width .0078125 --z .0935 --y .349 --theta .362 .366 .370 .374 .378 .382 .386 .390 .394 .398 --mass-refine 6 --middle-ramp .025 --long-upper-ramp .8 --ordinary-fold 47 --fold-small 47 --hybrid-spacings --beta-weight --primitive-moments --prime-spacings --exact-log 19 --split .54 .8 --prime-log-steps 4 --complementary-ramp .8 --separate-levels
python -B spectral.py --cover 60.25 61 --width .03125 --z .0935 --y .349 --theta .362 .366 .370 .374 .378 .382 .386 .390 .394 .398 --mass-refine 6 --middle-ramp .025 --long-upper-ramp .8 --ordinary-fold 47 --fold-small 47 --hybrid-spacings --beta-weight --primitive-moments --prime-spacings --exact-log 19 --split .54 .8 --prime-log-steps 4 --complementary-ramp .8 --separate-levels
python -B spectral.py --cover 61 61.25 --width .0078125 --z .0935 --y .349 --theta .378 .380 .382 .384 .386 .388 .390 --mass-refine 6 --middle-ramp .025 --long-upper-ramp .8 --ordinary-fold 47 --fold-small 47 --hybrid-spacings --beta-weight --primitive-moments --prime-spacings --exact-log 19 --split .54 .8 --prime-log-steps 4 --complementary-ramp .8
python -B spectral.py --cover 61.25 62 --width .03125 --z .0935 --y .349 --theta .362 .366 .370 .374 .378 .382 .386 .390 .394 .398 --mass-refine 6 --middle-ramp .025 --long-upper-ramp .8 --ordinary-fold 47 --fold-small 47 --hybrid-spacings --beta-weight --primitive-moments --prime-spacings --exact-log 19 --split .54 .8 --prime-log-steps 4 --complementary-ramp .8 --separate-levels
python -B spectral.py --cover 62 63 --width .03125 --z .0935 --y .349 --theta .374 .378 .382 .384 .386 .388 .390 .394 --mass-refine 5 --middle-ramp .025 --long-upper-ramp .8 --ordinary-fold 47 --fold-small 47 --hybrid-spacings --beta-weight --primitive-moments --prime-spacings --exact-log 19 --split .54 .8 --prime-log-steps 4 --complementary-ramp .8
python -B spectral.py --cover 63 64 --width .0625 --z .0935 --y .349 --theta .374 .378 .382 .384 .386 .388 .390 .394 --mass-refine 5 --middle-ramp .025 --long-upper-ramp .8 --ordinary-fold 47 --fold-small 47 --hybrid-spacings --beta-weight --primitive-moments --prime-spacings --exact-log 19 --split .54 .8 --prime-log-steps 4 --complementary-ramp .8
python -B spectral.py --cover 64 65.0625 --width .0625 --z .0935 --y .349 --theta .374 .378 .382 .384 .386 .388 .390 .394 --mass-refine 5 --middle-ramp .025 --long-upper-ramp .8 --ordinary-fold 47 --fold-small 47 --hybrid-spacings --beta-weight --primitive-moments --prime-spacings --exact-log 19 --split .54 .8 --prime-log-steps 4 --complementary-ramp .8
python -B spectral.py --cover 65.0625 65.125 --width .00390625 --z .0935 --y .3505 --theta .374 .378 .382 .384 .386 .388 .390 .394 --mass-refine 6 --middle-ramp .025 --long-upper-ramp .8 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 65.125 65.25 --width .0078125 --z .0935 --y .349 --theta .374 .378 .382 .384 .386 .388 .390 .394 --mass-refine 6 --middle-ramp .025 --long-upper-ramp .8 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 65.25 65.5 --width .015625 --z .094 --y .347 --theta .374 .378 .382 .386 .390 .394 --mass-refine 6 --middle-ramp .03 --long-upper-ramp .5 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 65.5 66.25 --width .03125 --z .094 --y .347 --theta .374 .378 .382 .386 .390 .394 --mass-refine 6 --middle-ramp .03 --long-upper-ramp .5 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 66.25 66.5 --width .015625 --z .094 --y .347 --theta .374 .378 .382 .386 .390 .394 --mass-refine 6 --middle-ramp .03 --long-upper-ramp .5 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 66.5 67 --width .03125 --z .094 --y .347 --theta .374 .378 .382 .386 .390 .394 --mass-refine 6 --middle-ramp .03 --long-upper-ramp .5 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 67 68 --width .0625 --z .094 --y .347 --theta .374 .378 .382 .386 .390 .394 --mass-refine 6 --middle-ramp .03 --long-upper-ramp .5 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 68 68.5 --width .0625 --z .094 --y .343 --theta .374 .378 .382 .386 .390 .394 --mass-refine 6 --middle-ramp .03 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 68.5 70 --width .0625 --z .094 --y .343 --theta .374 .378 .382 .386 .390 .394 --mass-refine 6 --middle-ramp .03 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 70 70.375 --width .0625 --z .094 --y .343 --theta .378 .382 .386 .390 .394 --mass-refine 6 --middle-ramp .03 --long-upper-ramp .5 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 70.375 73 --width .1875 --z .094 --y .343 --theta .378 .382 .386 .390 .394 --mass-refine 5 --middle-ramp .03 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 73 76.75 --width .25 --z .094 --y .343 --theta .378 .382 .386 .390 .394 --mass-refine 5 --middle-ramp .03 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 76.75 77 --width .015625 --z .094 --y .343 --theta .378 .382 .384 .386 .388 .390 --mass-refine 6 --middle-ramp .03 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 77 77.5 --width .015625 --z .094 --y .343 --theta .378 .382 .384 .386 .388 .390 --mass-refine 6 --middle-ramp .03 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 77.5 78.25 --width .03125 --z .094 --y .343 --theta .378 .382 .384 .386 .388 .390 --mass-refine 6 --middle-ramp .03 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 78.25 79.25 --width .0625 --z .094 --y .343 --theta .378 .382 .384 .386 .388 .390 --mass-refine 6 --middle-ramp .03 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 79.25 79.5 --width .0078125 --z .094 --y .343 --theta .381 .384 .387 .390 .393 --mass-refine 6 --middle-ramp .03 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 79.5 79.75 --width .015625 --z .094 --y .343 --theta .381 .384 .387 .390 .393 --mass-refine 6 --middle-ramp .03 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 79.75 80 --width .015625 --z .094 --y .343 --theta .381 .384 .387 .390 .393 --mass-refine 6 --middle-ramp .03 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 80 80.25 --width .015625 --z .094 --y .343 --theta .381 .384 .387 .390 .393 --mass-refine 6 --middle-ramp .03 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 80.25 80.625 --width .03125 --z .094 --y .343 --theta .381 .384 .387 .390 .393 --mass-refine 6 --middle-ramp .03 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 80.625 81 --width .03125 --z .094 --y .343 --theta .381 .384 .387 .390 .393 --mass-refine 6 --middle-ramp .03 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --split .54 .8
python -B spectral.py --cover 81 81.5 --width .015625 --theta .380 .383 .386 .389 .392 --mass-refine 6 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 81.5 82.5 --width .03125 --theta .380 .383 .386 .389 .392 --mass-refine 5 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 82.5 84 --width .0625 --theta .380 .383 .386 .389 .392 --mass-refine 5 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 84 84.5 --width .03125 --theta .382 .385 .388 .391 .394 --mass-refine 5 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 84.5 85 --width .03125 --theta .382 .385 .388 .391 .394 --mass-refine 5 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 85 86 --width .0625 --theta .382 .385 .388 .391 .394 --mass-refine 5 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --primitive-moments --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 86 86.125 --width .015625 --theta .377 .380 .383 .386 .389 --mass-refine 6 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 86.125 86.25 --width .015625 --theta .377 .380 .383 .386 .389 --mass-refine 6 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 86.25 86.375 --width .015625 --theta .377 .380 .383 .386 .389 --mass-refine 6 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 86.375 86.5 --width .015625 --theta .377 .380 .383 .386 .389 --mass-refine 6 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 86.5 86.625 --width .015625 --theta .377 .380 .383 .386 .389 --mass-refine 6 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 86.625 86.75 --width .015625 --theta .377 .380 .383 .386 .389 --mass-refine 6 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 86.75 86.875 --width .015625 --theta .377 .380 .383 .386 .389 --mass-refine 6 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 86.875 87 --width .015625 --theta .377 .380 .383 .386 .389 --mass-refine 6 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 87 88 --width .03125 --theta .379 .382 .385 .388 .391 --mass-refine 5 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 88 89 --width .0625 --theta .381 .384 .387 .390 .393 --mass-refine 5 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 89 89.75 --width .0625 --theta .381 .384 .387 .390 .393 --mass-refine 4 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 89.75 90.5 --width .03125 --theta .384 .387 .39 .393 --mass-refine 5 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 90.5 91.25 --width .0625 --theta .384 .387 .39 .393 --mass-refine 4 --beta-weight --ordinary-fold 47 --prime-log-steps 4 --fold-small 47 --hybrid-spacings --prime-spacings --exact-log 19 --z .094 --y .343 --split .54 .8
python -B spectral.py --cover 91.25 91.375 --width .015625 --z .094 --y .343 --theta .388 .391 .393 .395 --mass-refine 6 --beta-weight --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --exact-log 19
python -B spectral.py --cover 91.375 91.5 --width .015625 --z .094 --y .343 --theta .388 .391 .393 .395 --mass-refine 6 --beta-weight --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --exact-log 19
python -B spectral.py --cover 91.5 92.5 --width .03125 --z .094 --y .343 --theta .387 .390 .393 .396 --mass-refine 5 --beta-weight --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --exact-log 19
python -B spectral.py --cover 92.5 93 --width .0625 --z .094 --y .343 --theta .387 .390 .393 .396 --mass-refine 4 --beta-weight --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --exact-log 19
python -B spectral.py --cover 93 94 --width .0625 --z .094 --y .339 --theta .387 .391 .395 .399 --mass-refine 4 --beta-weight --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --exact-log 19
python -B spectral.py --cover 94 95.5 --width .0625 --z .094 --y .339 --theta .389 .393 .397 .401 --mass-refine 4 --beta-weight --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --exact-log 19
python -B spectral.py --cover 95.5 97.875 --width .125 --z .094 --y .339 --theta .390 .394 .398 .402 --mass-refine 3 --beta-weight --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --exact-log 19
python -B spectral.py --cover 97.875 99 --width .0625 --z .094 --y .339 --theta .392 .396 .400 --mass-refine 4 --beta-weight --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --exact-log 19
python -B spectral.py --cover 99 101 --width .0625 --z .094 --y .339 --theta .392 .396 .400 .404 --mass-refine 3 --beta-weight --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --exact-log 19
python -B spectral.py --cover 101 103 --width .0625 --z .094 --y .339 --theta .392 .396 .400 .404 --mass-refine 3 --beta-weight --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --exact-log 19
python -B spectral.py --cover 103 106 --width .125 --z .094 --y .339 --theta .391 .395 .399 .403 --mass-refine 2 --beta-weight --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --exact-log 19
python -B spectral.py --cover 106 107.5 --width .0625 --theta .383 .387 .39 .393 --z .094 --y .339 --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --mass-refine 2 --exact-log 19
python -B spectral.py --cover 107.5 109 --width .125 --theta .383 .387 .39 .393 --z .094 --y .339 --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --mass-refine 2 --exact-log 19
python -B spectral.py --cover 109 111.75 --width .125 --theta .386 .389 .393 .397 --z .094 --y .339 --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --mass-refine 2 --exact-log 19
python -B spectral.py --cover 111.75 115 --width .25 --theta .391 .394 .398 .401 --z .094 --y .339 --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --mass-refine 2 --exact-log 19
python -B spectral.py --cover 115 116.5 --width .125 --theta .391 .395 .399 .403 --z .094 --y .339 --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --mass-refine 2 --exact-log 19
python -B spectral.py --cover 116.5 122 --width .375 --theta .395 .399 .403 --z .094 --y .339 --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --mass-refine 2 --exact-log 19
python -B spectral.py --cover 122 130.5 --width .5 --theta .40 .404 .408 --z .094 --y .339 --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --mass-refine 2 --exact-log 19
python -B spectral.py --cover 130.5 131.5 --width .0625 --z .094 --y .339 --theta .408 .410 .412 .414 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --mass-refine 2 --exact-log 19
python -B spectral.py --cover 131.5 133 --width .125 --z .094 --y .339 --theta .408 .411 .414 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --mass-refine 2 --exact-log 19
python -B spectral.py --cover 133 136 --width .125 --z .096 --y .3345 --theta .409 .412 .415 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --mass-refine 2 --exact-log 19
python -B spectral.py --cover 136 140.25 --width .125 --z .096 --y .3345 --theta .410 .413 .416 .419 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --exact-log 19
python -B spectral.py --cover 140.25 146 --width .25 --z .096 --y .3345 --theta .413 .416 .419 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --exact-log 19
python -B spectral.py --cover 146 151 --width .25 --z .096 --y .3345 --theta .416 .419 .422 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --exact-log 19
python -B spectral.py --cover 151 168 --width .5 --z .096 --y .3345 --theta .417 .42 .423 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --exact-log 19
python -B spectral.py --cover 168 169 --width .125 --z .096 --y .3345 --theta .416 .419 .422 --split .54 .8 --prime-log-steps 4 --exact-log 19
python -B spectral.py --cover 169 174 --width .125 --z .096 --y .3345 --theta .416 .419 .422 --split .54 .8 --prime-log-steps 4 --exact-log 19
python -B spectral.py --cover 174 181 --width .25 --z .096 --y .3345 --theta .418 .423 .427 --split .54 .8 --prime-log-steps 4 --exact-log 19
python -B spectral.py --cover 181 189 --width .5 --z .096 --y .3345 --theta .424 .428 --split .54 .8 --prime-log-steps 4 --exact-log 19
python -B spectral.py --cover 189 193 --width .125 --z .096 --y .335 --theta .428 .431 .434 --split .54 .8 --prime-log-steps 4
python -B spectral.py --cover 193 200 --width .25 --z .096 --y .335 --theta .428 .431 .434 --split .54 .8 --prime-log-steps 4
python -B spectral.py --cover 200 228 --width .5 --z .096 --y .33 --theta .434 .438 --split .54 .8 --prime-log-steps 4
python -B spectral.py --cover 228 260 --width 2 --z .096 --y .33 --grid-step .25 --theta .438 .444 .452 --split .54 .8 --prime-log-steps 4
python -B spectral.py --cover 260 310 --width 2.5 --z .096 --y .33 --grid-step .25 --theta .444 .452 .460 --split .54 .8 --prime-log-steps 4
python -B spectral.py --cover 310 350 --width 5 --z .096 --y .33 --grid-step .25 --theta .444 .452 .460 --split .54 .8 --prime-log-steps 4
python -B spectral.py --cover 350 430 --width 4 --z .096 --y .33 --grid-step .5 --theta .470 .478 .485 --split .54 .8 --prime-log-steps 0
python -B spectral.py --cover 430 550 --width 8 --z .096 --y .33 --grid-step .5 --theta .470 .478 --split .54 .8 --prime-log-steps 0
python -B spectral.py --cover 550 900 --width 10 --z .096 --y .33 --grid-step .5 --theta .476 .484 --split .54 .8 --prime-log-steps 0
python -B spectral.py --cover 900 980 --width 10 --z .096 --y .33 --grid-step 1 --theta .475 .482 .489 --split .54 .8 --prime-log-steps 0
python -B spectral.py --cover 980 1600 --width 20 --z .096 --y .33 --grid-step 1 --theta .475 .482 --split .54 .8 --prime-log-steps 0
python -B spectral.py --cover 1600 1845 --width 15 --z .096 --y .33 --grid-step 2 --theta .475 .482 .489 --split .54 .8 --prime-log-steps 0
python -B spectral.py --cover 1845 3000 --width 35 --z .096 --y .33 --grid-step 2 --theta .475 .482 --split .54 .8 --prime-log-steps 0
python -B spectral.py --cover 3000 3600 --width 40 --z .096 --y .33 --grid-step 2 --theta .482 .490 --split .54 .8 --prime-log-steps 0
python -B spectral.py --cover 3600 4600 --width 50 --z .096 --y .33 --grid-step 2 --theta .482 .490 --split .54 .8 --prime-log-steps 0
```

A direct enumeration of small Rosser supports checked the count, signed grouping and weighted log-cost bounds. The existing exact recurrence check also passed. A small-prime enumeration checked the multiplicities of the sharp conversion families. Direct prime enumeration through \(e^{13}\) checked the quadratic full and prefix moment bounds at six log endpoints. A separate comparison with exact integer moments of 120,164 sorted triples checked each one-medium bin and the zero-medium contribution. Both comparisons included the weight with and without the logarithmic correction. The progression constants and the published endpoint were checked by directed arithmetic. In particular, \(42.832826035\le\log(4\cdot10^{18})\le42.832826036\).

Run `python -B check_primitive.py` to reproduce the rational cross-checks for the primitive projector, the directed quarter powers, the band sums, and deletion. The window checks cover 1,494 exact rational triples, 18 direct tapered prime congruence sums, and 18 alignments of the principal-term bins. [Cross-checks](check_primitive.py)

## Junctions

Oliveira e Silva, Herzog and Pardi verified binary Goldbach for every even \(4\le N\le4\cdot10^{18}\). The directed interval \([42.832826035012,42.832826035013]\) contains \(\log(4\cdot10^{18})\), so the published range overlaps the first cell. [Published Goldbach computation](https://doi.org/10.1090/S0025-5718-2013-02787-1)

The explicit linear-sieve proof applies to every \(\log N\ge4600\). Its fixed parameters give \(C(N)>0.0059\,U_NN/(\log N)^2\), where \(C(N)\) counts the required representations. The middle-block sieve mass, every large-prime product interval, and the directed endpoint budget have accompanying replays. Their nonincreasing error bounds extend the positive endpoint result over the half-line. [Half-line proof](paper/tail-proof.tex) · [Endpoint budget](paper/tail/halfline_budget.log)

## First-cell costs

The certified run on \([42.83,43]\) gives an ordinary budget of \(0.188893433\) and net margin at least \(0.005563912\), in units \(NV_N(z)/6\). The individual bound (30) and the primitive family count give the reduction of the progression fee. [Certified first cell](cover-primitive-42p83-43.log) · [Individual zero bound](CERTIFICATE.md)

The following comparisons record the earlier all-character estimates.

On \([42.83,43]\), a run with \(\log z=4.0625\), \(\log y=15.1875\) and separate switched levels gives a lower budget of \(0.148756144\). The selected levels \((0.345,0.300,0.300,0.300,0.300)\) give a principal bound of \(0.175045718\), a remainder bound of \(0.008468211\), and a net lower bound of \(-0.034757784\). The principal bound exceeds the budget lower bound by \(0.026289574\) using the printed endpoints. At the shared level \(0.405\), the printed principal and endpoint bounds leave \(0.000792882\) for the remainder, whose upper bound is \(0.103393656\). All quantities are in units \(NV_N(z)/6\). [First-cell replay](separated-first-355.log)

```powershell
python -B spectral.py --starts 42.83 --width .17 --z .096 --y .355 --theta .300 .315 .330 .345 .360 .375 .390 .405 .420 --mass-refine 4 --long-upper-ramp .8 --ordinary-fold 47 --ordinary-level .58 --fold-small 19 --hybrid-spacings --full-conductors --beta-weight --primitive-moments --prime-spacings --exact-log 19 --split .30 .55 .77 .9 --prime-log-steps 4 --complementary-ramp .8 --separate-levels
```

A denser scan uses levels \(0.300,0.315,0.330,0.3375,0.345,0.3525,0.360,0.3675,0.375,0.3825,0.390,0.3975,0.405,0.4125,0.420,0.4275,0.435\) in the same command. The least total charge gives net lower bound \(-0.034573376\), with principal plus endpoint at most \(0.173043844\) and remainder at most \(0.010285678\). Summing the group charge pairs and discarding a pair whenever another is no larger in either coordinate gives the trade-off across the tested levels. Among the choices with positive remaining budget, the largest ratio of remaining budget to the corresponding remainder bound is about \(0.04287\). The ratio concerns uniform rescaling of the current remainder bound with the principal bounds fixed. [Per-group charges and trade-off](first-cell-tradeoff.log)

For the smoothed switch, the budget is the directed lower bound left by the ordinary sieve. Both switched costs are directed upper bounds in the same units.

| Closed cell of \(\log N\) | Conversion level | Ordinary budget | Switch principal term | Switch remainder |
|---|---:|---:|---:|---:|
| \([42.83,43.00]\) | \(0.500\) | \(0.213511118\) | \(0.195997314\) | \(217.012926777\) |
| \([100,100.17]\) | \(0.420\) | \(0.221408636\) | \(0.215492960\) | \(0.607006684\) |
| \([150,150.17]\) | \(0.420\) | \(0.224004643\) | \(0.218743882\) | \(0.023275593\) |

On the first cell, the printed budget, principal term and endpoint charges allow a total switched remainder of \(0.017513803\). At the same level \(0.500\), grouping the primes through 19 reduces the remainder bound from \(217.012926777\) to \(68.337180422\) with the same principal term. This is about \(3.90\cdot10^3\) times the allowance. At \([100,100.17]\) and level \(0.420\), grouping and using a second smooth prime sum give principal bound \(0.216160310\) and remainder bound \(0.160049559\). These comparisons measure the bounds for the stated sieve parameters. [Baseline replay](residual-samples.log) · [Signed replay](folded-low-budget.log)

The unsmoothed switched sequence gives another target for the first cell. With conversion level \(0.490\) the ordinary budget is \(0.273419373\), the principal term is at most \(0.260942479\), and the support count is at most \(722130\). A bound \(|r_d|\le3.172251765\sqrt N/L\) on each conversion remainder would suffice with these parameters. This follows by charging \(L\) times the total absolute remainder and dividing by \(NV_N(z)/2\). A bound on the combined remainder over the signed Rosser support can also meet this budget. [Unsmoothed budget replay](budgets.log)

The finite Selberg check at level \(0.500\) leaves \(0.029544120\) after the principal term and endpoint, with the ordinary parameters \(z=\exp(3.9375)\) and \(y=\exp(13.375)\). The absolute-pair remainder is \(14497.221182606\), so this ledger also leaves the first cell open. [Selberg comparison](selberg-low.log)

With these same ordinary parameters, signed grouping for the ordinary subtractions raises the first-cell budget from \(0.273419373\) to \(0.295738596\). At level \(0.480\), the switch with the weighted spacing bound has principal term at most \(0.261086527\) and endpoint cost at most \(0.000000001\). This leaves \(0.034652068\) for its remainder, whose upper bound is \(48.830605955\). The bound is about \(1.41\cdot10^3\) times the available budget. [Ordinary comparison](ordinary-fold-scan.log) · [Weighted spacing run](prime-spacing-low.log)

On the same \([42.83,43]\) cell and at the same level \(0.480\), the quadratic run gives ordinary budget \(0.293207053\), principal term at most \(0.263202169\), and endpoint cost at most \(0.000000001\), in its own units \(NV_N(z)/6\). This leaves \(0.030004883\) for the remainder. The residual upper bound \(11.589323498\) is about \(386\) times this allowance. Of that bound, \(9.921198317\) comes from the two terms involving spacing. The diagonal contribution alone is bounded above by \(1.668125181\), about \(56\) times the allowance. Thus improving the spacing terms alone would still leave a gap in this ledger even if those terms were eliminated. [Quadratic endpoint replay](beta-endpoint.log) · [Family and moment contributions](beta-endpoint-breakdown.log)

Grouping the entire support by conductor, charging the short-prime deletion explicitly, and applying the sharp middle-prime bound lower the same converted residual to \(6.823893139\) without a middle-prime principal surcharge. The allowance stays \(0.030004883\), so this remainder bound is about \(227\) times the allowance. The actual Rosser support has \(495,315\) moduli including 1. In the all-prime sum after grouping, the mass \(\sum_{f>1}\varphi(f)|A_f|\) is between \(289061.018952\) and \(289061.018953\), and \(91.80\%\) of it comes from conductors \(f\ge2^{20}\). Small-conductor improvements address the spacing bill, while this mass measurement identifies the part relevant to the unweighted diagonal. The signed identities were checked by independent finite inclusion–exclusion, and the Brun–Titchmarsh spacing bound was compared with direct prime counts by residue class. [Full first-cell replay](conductor-prime-spacing-endpoint.log) · [Directed conductor counts](conductor-mass-audit.log)

Primitive character orthogonality and the sharpened zero counts give a first-cell remainder upper bound of \(3.725261173\) at level \(0.480\), about \(124\) times the same \(0.030004883\) allowance. At level \(0.470\) the upper bound is \(3.096912379\) with allowance \(0.025429702\). The primitive diagonal mass at level \(0.480\) is bounded above by \(147024.257264\). Its ratio to the total grouped mass is between \(0.508627063\) and \(0.508627064\). Within conductors \(f\ge2^{20}\) the ratio is between \(0.495932609\) and \(0.495932610\). [Full replay with primitive characters](primitive-zeta-full-first.log) · [Directed diagonal sums](primitive-diagonal-audit.log)

The first two families, with \(3.9375\le\log q\le9.03375\), contribute \(2.657439082\) to the level \(0.480\) upper bound. In the same calculation, retaining only the primitive diagonal of each short norm gives a charge of \(0.674029742\), about \(22\) times the allowance. The diagonal calculation charges \(\sqrt{H_qH_r}\) on each family and weights the long-prime integral by the band sums of \(\varphi(f)|A_f|D(f)\). [Family and diagonal contributions](primitive-first-breakdown.log)

Direct enumeration of the first prime window and the integer cap on the number of companions give remainder bounds \(3.412910852\) at level \(0.480\) and \(2.830814429\) at level \(0.470\), with the same respective allowances as above. At \(0.470\) the upper bound is about \(111\) times the available allowance. [Replay with the enumerated first prime](primitive-enumerated-first.log)

The signed extension coefficients have absolute normalized weight at most \(1\) at all three levels in that run, including after deletion of the factors of \(N\). The explicit large-sieve alternative using these weights and the partition by \(\gcd(f,1155)\) gave the same selected first-cell upper bounds as the original conductor estimates. The uniform transfer across deleted primes was checked in 22,272 rational band cases over 64 deletion patterns. [Large-sieve comparison](average-first.log) · [Directed cross-check](conductors-rational-check.log)

Splitting the Fourier estimate into the two ramps and the interior, summing the proper prime powers separately, and using centred cumulative zero counts give an upper bound of \(1.026695696\) at level \(0.470\), about \(40.4\) times the allowance \(0.025429702\). At level \(0.480\), the corresponding bound is \(1.260787623\) against allowance \(0.030004883\). These use the same principal charges as the previous runs at those two levels. For the prototype window \([19.53125,25.6875]\) the tested coefficient of \(\log f\) in the zero estimate fell from \(1.138490301\) to \(0.521299199\) when cumulative counts were used. [First-cell replay](cumulative-zero-first.log) · [Zero-envelope comparison](cumulative-zero-envelope-audit.log)

Extending the upper ramp to \(0.5\) at the physical product cutoff gives \(0.957541245\) at level \(0.470\), with the same allowance. The first two families account for \(0.707004365\) of this upper bound. Charging the diagonal alone in the same calculation gives \(0.166391370\). For the large-sieve transfer comparison at this level, the upper bounds for the total absolute mass before and after transfer are \(206007.954125\) and \(297779.369335\). The corresponding upper bounds with the primitive spacing factor are \(2.807169\) and \(10.333491\). [Replay with extended upper ramp](upper-ramp-first.log) · [Family and transferred mass audit](cumulative-first-breakdown.log)

On the first cell the trial with long ramp \(0.13\) and middle ramp \(0.08\) at level \(0.480\) reduces the remainder bound to \(2.987174981\) under the first sharpened zero count. It raises the principal charge to \(0.294858946\) against an ordinary budget of \(0.293207053\). The direct Richert test returned a best first-cell lower bound of \(-0.325814115\) among the three recorded grids. [Long-ramp replay](primitive-ramp-full-first.log) · [Richert comparison at level 0.54](direct-richert54.log) · [Level 0.57](direct-richert57.log) · [Level 0.60](direct-richert60.log)

```powershell
python -B spectral.py --starts 42.83 100 150 --width .17 --z .096 --y .33 --split .54 .8 --theta .42 .44 .46 .5 --prime-log-steps 4
python -B spectral.py --starts 42.83 100 120 --width .17 --z .096 --y .33 --theta .42 .44 .46 .48 .5 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19
python -B conversion.py --starts 42.83 100 150
python -B selberg_low.py
python -B spectral.py --starts 42.83 --width .17 --theta .44 .46 .48 .50 --z .093 --y .313 --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --mass-refine 2 --exact-log 19
python -B spectral.py --starts 42.83 --width .17 --theta .44 .46 .48 .50 --z .093 --y .313 --beta-weight --ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 --prime-spacings --mass-refine 2 --exact-log 19
python -B spectral.py --starts 42.83 --width .17 --z .093 --y .313 --theta .44 .46 .48 .50 --mass-refine 2 --ordinary-fold 19 --split .54 .8 --full-conductors --beta-weight --prime-log-steps 4 --fold-small 47 --hybrid-spacings --prime-spacings --exact-log 19
python -B spectral.py --starts 42.83 --width .17 --z .093 --y .313 --theta .455 .47 .48 --mass-refine 2 --beta-weight --ordinary-fold 19 --prime-log-steps 4 --fold-small 19 --hybrid-spacings --prime-spacings --exact-log 19 --split .54 .8 --full-conductors --primitive-moments
python -B spectral.py --starts 42.83 --width .17 --z .093 --y .313 --theta .455 .47 .48 --mass-refine 2 --beta-weight --ordinary-fold 19 --prime-log-steps 4 --fold-small 19 --hybrid-spacings --prime-spacings --exact-log 19 --split .54 .8 --average-conductors --primitive-moments
python -B spectral.py --starts 42.83 --width .17 --z .093 --y .313 --theta .455 .465 .47 .48 --mass-refine 2 --beta-weight --ordinary-fold 19 --prime-log-steps 4 --fold-small 19 --hybrid-spacings --prime-spacings --exact-log 19 --split .54 .8 --full-conductors --primitive-moments --long-upper-ramp .5
python -B spectral.py --starts 42.83 --width .17 --z .093 --y .313 --theta .435 .45 .47 .48 --mass-refine 2 --beta-weight --ordinary-fold 19 --prime-log-steps 4 --fold-small 19 --hybrid-spacings --prime-spacings --exact-log 19 --split .54 .8 --full-conductors --primitive-moments --long-ramp .13 --middle-ramp .08
python -B ordinary.py --direct-richert --beta-weight --ordinary-fold 19 --starts 42.83 60 79 --width .17 --level .54 --z-rates .089 .1 .111 .123 --y-rates .43 .46 .49 .51
python -B ordinary.py --direct-richert --beta-weight --ordinary-fold 19 --starts 42.83 60 79 --width .17 --level .57 --z-rates .094 .107 .118 .132 --y-rates .45 .48 .50 .52
python -B ordinary.py --direct-richert --beta-weight --ordinary-fold 19 --starts 42.83 60 79 --width .17 --level .60 --z-rates .098 .113 .127 .140 --y-rates .46 .49 .51 .53
```

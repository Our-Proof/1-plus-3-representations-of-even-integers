#!/bin/bash
# V2_redteam_numeric -- reproduce everything (Git Bash; python 3 stdlib; gcc from /c/msys64/ucrt64/bin).
# wall times measured on the team machine are given per line.
export PATH=/c/msys64/ucrt64/bin:$PATH
cd "$(dirname "$0")"
python v2_verify.py 4 > v2_verify_k4.log            # ~60-100 s  : 780 cells of (I), k=4, 50-digit interval arithmetic + coverage
python v2_verify.py 5 > v2_verify_k5.log            # ~70 s      : same for k=5
python v2_tail.py 4  > v2_tail_k4.log               # ~60-95 s   : tail (T), (T1)-(T10), monotonicity grid, cross-check through (I)
python v2_tail.py 5  > v2_tail_k5.log               # ~95 s
cp ../A5_pk_fullrange/wsieve.py a5_wsieve_copy.py   # verbatim copy of A5's evaluator (read only AFTER v2_verify was finished)
python compare_a5.py 4 > /dev/null                  # ~70 s      : compare_k4.log / compare_k4.csv  (A5 vs V2, all intermediates)
python robust_fp.py 4 > /dev/null                   # ~100 s     : robust_fp_k4.log (double-precision robustness of A5's code)
python emp_ab.py > emp_ab.stdout                    # ~65 s      : emp_ab.log, tests (a),(b)
gcc -O2 -march=native -fopenmp emp_c.c -o emp_c.exe -lm && ./emp_c.exe > emp_c.log     # ~5 s (6 threads): test (c), Lemma A
gcc -O2 -march=native -D__USE_MINGW_ANSI_STDIO=1 emp_d.c -o emp_d.exe -lm && ./emp_d.exe > emp_d.log   # ~9 s: test (d), Rosser-Schoenfeld to 1e9
gcc -O2 -march=native -fopenmp emp_e.c -o emp_e.exe -lm && ./emp_e.exe 100000 > emp_e.log  # ~37 s (6 threads): test (e), sampling at N ~ 4e18..6e18
python emp_bounds.py > /dev/null                    # ~2 min     : emp_bounds.log, tests (f),(g),(h)
# sensitivity (optional)
V2_EPS_FACTOR=4 V2_PI_CONST=6 python v2_verify.py 4 --tag=_sens_eps4_pi6 > v2_sens_eps4_pi6.log
V2_GRH_FACTOR=80 python v2_verify.py 4 --tag=_sens_grh80 > v2_sens_grh80.log

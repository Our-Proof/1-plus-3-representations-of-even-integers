# Chen's theorem for all even integers under Dirichlet GRH

Nero Ziyu Li, Imperial College London

Zihao Shen, University of Oxford

The manuscript proves that every even integer \(N\ge4\) is a prime plus a prime or a semiprime under GRH for primitive Dirichlet \(L\)-functions. The proof uses the published Goldbach verification up to \(4\cdot10^{18}\), a directed finite sieve on \(42.83\le\log N\le4600\), and an explicit sieve for \(\log N\ge4600\).

## Build the manuscript

Keep the three TeX sources together and run `latexmk -pdf Chen_under_GRH.tex`. If using `pdflatex` directly, rerun it until the cross-reference warnings clear. A clean build here took three passes.

## Verify the certificate

The scripts use the Python 3.12 or later standard library. Keep assertions enabled. From the directory containing this README, run the half-line certificates.

```sh
python -B tail/rosser_weights.py
python -B tail/interval_product.py
python -B tail/halfline_budget.py
```

The last line of the budget gives \(593488\) in units of \(10^{-8}\) as a lower bound for the normalized margin on the half-line. Its monotonic extension is proved in Section 3 of the manuscript.

From the `certificate` directory in the archive, run the coverage audit and the exact checks.

```sh
python -B check_coverage.py
python -B check_primitive.py
```

The coverage audit reads the supplied logs and checks 2,020 closed cells, their exact joins, their positive margins and the overlap with the published Goldbach computation. The exact checks test the finite sieve identities, character projector, and complementary window identities on small cases.

To regenerate the numerical inequalities, run the `python -B spectral.py --cover ...` commands in `certificate/COVERAGE.md` with the `certificate` directory as the working directory. Each command computes its interval bounds and requires all its cells to have positive margin. The audit of supplied logs and the full regeneration are separate operations. Some logs used earlier versions of the verifier, so a replay can give different bounds.

The range through the published Goldbach endpoint is supplied by Oliveira e Silva, Herzog and Pardi's verification. [Math. Comp. 83 (2014), 2033–2060](https://doi.org/10.1090/S0025-5718-2013-02787-1)

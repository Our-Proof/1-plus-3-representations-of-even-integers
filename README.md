# 1+3 representations of even integers

This Lean 4 project formalizes two results for even integers. The function `representationCount N` counts the primes $p$ for which $N-p\ge 2$ has at most three prime factors, counted with multiplicity.

- **Quantitative bound.** Under primitive Dirichlet GRH and the cited analytic formulas, every even $N$ with $\log N\ge 42.83$ satisfies $R_3(N)>0.410N/(\log N)^2$.
- **Representation.** Using also the published binary Goldbach verification through $4\times10^{18}$, every even $N\ge4$ is a sum $p+m$ with $p$ prime, $m\ge2$, and $\Omega(m)\le3$.

The two theorems are `OnePlusThree.r3_manuscript_quantitative` and `OnePlusThree.r3_manuscript_representation`. The six middle-range bounds and their numerical comparisons are proved in Lean. [Theorem statements and proofs](OnePlusThree/R3Paper.lean) · [Analytic assumptions and sources](REFERENCES.md) · [Goldbach verification](https://sweet.ua.pt/tos/bib/4.12.html)

## Build and check

With Elan installed, run `lake build` in the repository root. The project pins Lean 4.35.0, Mathlib and LeanCert. To inspect the exact theorem types and their kernel axioms, run `lake env lean --stdin` with this input.

```lean
import OnePlusThreePaper

#check @OnePlusThree.r3_manuscript_quantitative
#check @OnePlusThree.r3_manuscript_representation
#print axioms OnePlusThree.r3_manuscript_quantitative
#print axioms OnePlusThree.r3_manuscript_representation
```

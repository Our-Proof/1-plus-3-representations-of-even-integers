module

public import OnePlusThree.Expectation
public import OnePlusThree.Squares
public import OnePlusThree.PaperCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

open scoped BigOperators

namespace OnePlusThree

/-- The original progression mass A_d, on 1 ≤ t < N. -/
@[expose] noncomputable def paperProgressionMass (N d : ℕ) : ℝ :=
  ∑ t ∈ (Finset.Ico 1 N).filter (fun t => d ∣ N - t), triangularPrimeWeight N t

/-- The statement of Lemma 2 at fixed N. -/
@[expose] def PaperProgressionEstimate (N : ℕ) : Prop :=
  ∀ d : ℕ, Odd d → (d : ℝ) ≤ Real.sqrt N → d.Coprime N →
    |paperProgressionMass N d - (N : ℝ) / (2 * (Nat.totient d : ℝ))| ≤
      0.27 * Real.log N * Real.sqrt N

/-- Match the range indexing convention of the triangular von Mangoldt
sum in the conclusion of `progression_lemma_two`; the index t=0 has zero mass. -/
theorem paperProgressionMass_eq_vonMangoldt (N d : ℕ) :
    paperProgressionMass N d =
      ∑ t ∈ Finset.range N, (if d ∣ N - t ∧ t.Coprime N
        then 1 - (t : ℝ) / N else 0) * ArithmeticFunction.vonMangoldt t := by
  classical
  unfold paperProgressionMass
  rw [Finset.sum_filter]
  calc
    _ = ∑ t ∈ Finset.Ico 1 N, (if d ∣ N - t ∧ t.Coprime N
        then 1 - (t : ℝ) / N else 0) * ArithmeticFunction.vonMangoldt t := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases hd : d ∣ N - t <;> by_cases hc : t.Coprime N <;>
        simp [hd, hc, triangularPrimeWeight]
    _ = _ := by
      apply Finset.sum_subset
      · intro t ht
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
      · intro t ht hnot
        have hlt := Finset.mem_range.mp ht
        have hzero : t = 0 := by
          by_contra h
          exact hnot (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
        subst t
        simp

/-- The positive support of the paper's triangular von Mangoldt sequence. -/
@[expose] noncomputable def paperPositiveSupport (N : ℕ) : Finset ℕ :=
  (Finset.Ico 1 N).filter (fun t => 0 < triangularPrimeWeight N t)

/-- The odd prime factors of N eligible for independent insertion. -/
@[expose] noncomputable def paperInsertionPrimes (N : ℕ) (y : ℝ) : Finset ℕ :=
  N.primeFactors.filter (fun q => Odd q ∧ (q : ℝ) ≤ y)

/-- S(A_d,P) for the paper's positive weights and insertion probabilities. -/
@[expose] noncomputable def paperSiftMass (N P d : ℕ) (y : ℝ) : ℝ :=
  completedSiftMass N P d (paperPositiveSupport N) (paperInsertionPrimes N y)
    (fun p => ((p - 1 : ℕ) : ℝ)⁻¹)

/-- The weighted sift (3.2). -/
@[expose] noncomputable def paperRichertWeight (N P : ℕ) (middle : Finset ℕ) (y parameter : ℝ) : ℝ :=
  paperSiftMass N P 1 y -
    (∑ q ∈ middle, (1 - Real.log q / Real.log y) * paperSiftMass N P q y) / parameter

/-- Discarding the zero-weight indices does not change any original progression. -/
theorem progression_positive_support (N d : ℕ) :
    (∑ t ∈ (paperPositiveSupport N).filter (fun t => d ∣ N - t),
      triangularPrimeWeight N t) = paperProgressionMass N d := by
  classical
  unfold paperPositiveSupport paperProgressionMass
  apply Finset.sum_subset
  · intro t ht
    obtain ⟨ht, hd⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, hd⟩
  · intro t ht hnot
    obtain ⟨hrange, hd⟩ := Finset.mem_filter.mp ht
    apply le_antisymm _ (triangularPrimeWeight_nonneg (Finset.mem_Ico.mp hrange).2)
    apply le_of_not_gt
    intro hpos
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hrange, hpos⟩, hd⟩)

/-- Equation (3.3) for the actual R₃, triangular von Mangoldt weights, and
insertion probabilities. The original progression estimate is Lemma 2.
The cover premise accommodates both endpoint conventions of Sections 4 and 5. -/
theorem paper_weighted_reduction {N P : ℕ} (hN : 1 < N) (heven : Even N)
    (middle : Finset ℕ) {y parameter : ℝ} (hy : 1 < y) (hparameter : 0 < parameter)
    (hbound : parameter ≤ 4 - Real.log N / Real.log y)
    (hmiddle : ∀ q ∈ middle, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ y)
    (hcover : ∀ q : ℕ, q.Prime → Odd q → q ∉ middle → q ∣ P ∨ y ≤ (q : ℝ))
    (hAP : PaperProgressionEstimate N) :
    paperRichertWeight N P middle y parameter - (N : ℝ) / 2 *
      ((∑ q ∈ middle, 1 / ((q : ℝ) * ((q : ℝ) - 1))) + weightedReductionError (Real.log N)) ≤
      Real.log N * (representationCount N : ℝ) := by
  classical
  have hrange (t : ℕ) (ht : t ∈ paperPositiveSupport N) : 0 < t ∧ t < N := by
    exact Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
  have hpos (t : ℕ) (ht : t ∈ paperPositiveSupport N) : 0 < triangularPrimeWeight N t :=
    (Finset.mem_filter.mp ht).2
  apply weighted_reduction_from_progressions hN (paperPositiveSupport N) middle
    (triangularPrimeWeight N) (representationCount N) (paperRichertWeight N P middle y parameter)
    (fun t ht => (hrange t ht).2)
  · intro t ht
    exact (triangularPrimeWeight_le_base_log N t).trans <|
      Real.log_le_log (by exact_mod_cast Nat.minFac_pos t)
        (by exact_mod_cast (Nat.minFac_le (hrange t ht).1).trans (hrange t ht).2.le)
  · intro t _ h
    simp [triangularPrimeWeight, h]
  · exact fun q hq => ⟨(hmiddle q hq).1, (hmiddle q hq).2.1⟩
  · intro d hd hsize hcop
    rw [progression_positive_support, div_div]
    exact hAP d hd hsize hcop
  · apply richert_inserted_reduction (paperPositiveSupport N) middle (paperInsertionPrimes N y)
      (fun p => ((p - 1 : ℕ) : ℝ)⁻¹) (by omega) hrange hpos hy hparameter hbound
      (fun q hq => ⟨(hmiddle q hq).1.pos, (hmiddle q hq).2.2⟩)
    · intro t ht q hq hnot
      obtain ⟨hp, hdiv, _⟩ := Nat.mem_primeFactors.mp hq
      apply hcover q hp _ hnot
      apply hp.eq_two_or_odd'.resolve_left
      rintro rfl
      have htcop : t.Coprime N := by
        by_contra h
        have hz := hpos t ht
        simp [triangularPrimeWeight, h] at hz
      have htdiv := Nat.dvd_sub heven.two_dvd hdiv
      rw [Nat.sub_sub_self (hrange t ht).2.le] at htdiv
      have hfalse := Nat.eq_one_of_dvd_coprimes htcop htdiv heven.two_dvd
      omega
    · intro p _
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · intro p hp
      have hprime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
      apply inv_le_one_of_one_le₀
      exact_mod_cast Nat.sub_pos_of_lt hprime.one_lt

/-- Equation (3.3) with the right-closed prime cutoffs of Section 4. -/
theorem paper_weighted_reduction_finite {N : ℕ} (hN : 1 < N) (heven : Even N)
    (z y parameter : ℝ) (hy : 1 < y) (hparameter : 0 < parameter)
    (hbound : parameter ≤ 4 - Real.log N / Real.log y) (hAP : PaperProgressionEstimate N) :
    paperRichertWeight N (∏ p ∈ oddSievePrimesAtMost z, p)
        (oddSievePrimesAtMost y \ oddSievePrimesAtMost z) y parameter -
      (N : ℝ) / 2 * ((∑ q ∈ oddSievePrimesAtMost y \ oddSievePrimesAtMost z,
        1 / ((q : ℝ) * ((q : ℝ) - 1))) + weightedReductionError (Real.log N)) ≤
      Real.log N * (representationCount N : ℝ) :=
  paper_weighted_reduction hN heven _ hy hparameter hbound
    (finite_weight_prime_cutoffs z y).1 (finite_weight_prime_cutoffs z y).2 hAP

/-- Equation (3.3) with the strict upper cutoffs of Section 5. -/
theorem paper_weighted_reduction_tail {N : ℕ} (hN : 1 < N) (heven : Even N)
    (z y parameter : ℝ) (hy : 1 < y) (hparameter : 0 < parameter)
    (hbound : parameter ≤ 4 - Real.log N / Real.log y) (hAP : PaperProgressionEstimate N) :
    paperRichertWeight N (∏ p ∈ oddSievePrimesBelow z, p)
        (oddSievePrimesBelow y \ oddSievePrimesBelow z) y parameter -
      (N : ℝ) / 2 * ((∑ q ∈ oddSievePrimesBelow y \ oddSievePrimesBelow z,
        1 / ((q : ℝ) * ((q : ℝ) - 1))) + weightedReductionError (Real.log N)) ≤
      Real.log N * (representationCount N : ℝ) :=
  paper_weighted_reduction hN heven _ hy hparameter hbound
    (tail_weight_prime_cutoffs z y).1 (tail_weight_prime_cutoffs z y).2 hAP

end OnePlusThree

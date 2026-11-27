import OnePlusThree.WeightedAssembly
import Mathlib.Analysis.Complex.ExponentialBounds

namespace OnePlusThree

noncomputable abbrev r3SmallCutoff (L : ℝ) := max 58 (Real.exp (0.06 * L))
noncomputable abbrev r3LargeCutoff (L : ℝ) := Real.exp (0.43 * L)
noncomputable abbrev r3SieveParameter : ℝ := 72 / 43

theorem r3_cutoffs_order {L : ℝ} (hL : 42.83 ≤ L) :
    58 ≤ r3SmallCutoff L ∧ r3SmallCutoff L < r3LargeCutoff L := by
  have hexp : (2:ℝ)^6 < Real.exp 6 := by
    simpa [← Real.exp_nat_mul] using
      (pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num : (0:ℝ) ≤ 2) (by decide : 6 ≠ 0))
  refine ⟨le_max_left _ _, max_lt_iff.mpr ⟨?_, ?_⟩⟩
  · exact (lt_trans (by norm_num : (58:ℝ) < 2^6) hexp).trans_le
      (Real.exp_le_exp.mpr (by linarith))
  · exact Real.exp_lt_exp.mpr (by linarith)

theorem r3_cutoff_from_seventy {L : ℝ} (hL : 70 ≤ L) :
    r3SmallCutoff L = Real.exp (0.06 * L) := by
  apply max_eq_right
  have h1 : (2.7:ℝ)^4 ≤ Real.exp 4 := by
    have ha : (2.7:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) ha 4
  have h2 : (1.2:ℝ) ≤ Real.exp 0.2 := by linarith [Real.add_one_le_exp (0.2:ℝ)]
  have hp := mul_le_mul h1 h2 (by norm_num : (0:ℝ) ≤ 1.2) (Real.exp_pos _).le
  rw [← Real.exp_add] at hp
  exact (le_trans (by norm_num : (58:ℝ) ≤ 2.7^4 * 1.2) hp).trans
    (Real.exp_le_exp.mpr (by linarith))

/-- The single weighted sequence and its square correction, with the strict prime cutoffs
from the four-section manuscript. -/
theorem r3_weighted_score (N : ℕ) (heven : Even N) (hN : 1 < N) (hL : 42.83 ≤ Real.log N)
    (hAP : PaperProgressionEstimate N) :
    let z := r3SmallCutoff (Real.log N)
    let y := r3LargeCutoff (Real.log N)
    let middle := oddSievePrimesBelow y \ oddSievePrimesBelow z
    paperRichertWeight N (∏ p ∈ oddSievePrimesBelow z, p) middle y r3SieveParameter -
        (N : ℝ) / 2 * ((∑ q ∈ middle, 1 / ((q : ℝ) * ((q : ℝ) - 1))) +
          weightedReductionError (Real.log N)) ≤
      Real.log N * (representationCount N : ℝ) := by
  have hpos : 0 < Real.log N := by linarith
  have hy : 1 < r3LargeCutoff (Real.log N) := Real.one_lt_exp_iff.mpr (by positivity)
  have hparameter : r3SieveParameter ≤ 4 - Real.log N / Real.log (r3LargeCutoff (Real.log N)) := by
    rw [r3LargeCutoff, Real.log_exp]
    apply le_of_eq
    unfold r3SieveParameter
    field_simp [ne_of_gt hpos]
    ring
  exact paper_weighted_reduction_tail hN heven _ _ _ hy (by norm_num [r3SieveParameter])
    hparameter hAP

end OnePlusThree

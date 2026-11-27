import OnePlusThree.R3SieveScore
import OnePlusThree.R3Weighted

namespace OnePlusThree

/-- The score for the actual representation count, evaluated at any pointwise
choice of admissible upper cutoffs. -/
theorem r3_trial_reduction (N : ℕ) (heven : Even N) (hN : 1 < N)
    (hL : 42.83 ≤ Real.log N) (hAP : PaperProgressionEstimate N) (trial : ℕ → ℝ)
    (htrial : ∀ q ∈ oddSievePrimesBelow (r3LargeCutoff (Real.log N)) \
      oddSievePrimesBelow (r3SmallCutoff (Real.log N)),
      1 ≤ trial q ∧ trial q ≤ r3SmallCutoff (Real.log N)) :
    let L := Real.log N
    let z := r3SmallCutoff L
    let y := r3LargeCutoff L
    let middle := oddSievePrimesBelow y \ oddSievePrimesBelow z
    (N:ℝ)/2 * (tailSieveVolume z*r3LowerCoefficient (Real.log z) -
      0.54*L*Real.exp (-L/2)*r3LowerCount (Real.log z) -
      (∑ q ∈ middle, (1-Real.log q/Real.log y)*r3TrialCost L q (trial q))/r3SieveParameter -
      ((∑ q ∈ middle, 1/((q:ℝ)*((q:ℝ)-1))) + weightedReductionError L)) ≤
      L*(representationCount N:ℝ) := by
  dsimp only
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have h58 : (58:ℝ) ≤ Real.exp 6 := (by norm_num [Finset.sum_range_succ,Nat.factorial_succ] :
    (58:ℝ) ≤ ∑ n ∈ Finset.range 5, (6:ℝ)^n/n.factorial).trans (Real.sum_le_exp_of_nonneg (by norm_num) 5)
  have hy : r3SmallCutoff (Real.log N) ≤ r3LargeCutoff (Real.log N) :=
    max_le (h58.trans (Real.exp_le_exp.mpr (by linarith))) (Real.exp_le_exp.mpr (by linarith))
  have hscore := r3_weighted_trial_score hNr heven hL hAP
    (show 1 ≤ r3SmallCutoff (Real.log N) from (by norm_num : (1:ℝ)≤58).trans (le_max_left _ _)) hy
    (Real.one_lt_exp_iff.mpr (by linarith)) (by norm_num [r3SieveParameter] : 0 < r3SieveParameter)
    trial htrial
  have hs := (le_div_iff₀ (by positivity : 0 < (N:ℝ)/2)).mp hscore
  have reduction := r3_weighted_score N heven hN hL hAP
  dsimp only at reduction
  linarith

end OnePlusThree

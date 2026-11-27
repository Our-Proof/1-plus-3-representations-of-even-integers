import OnePlusThree.Squares
import Mathlib.Analysis.Complex.ExponentialBounds

namespace OnePlusThree

/-- The endpoint fee used in the first interval of Section 4. -/
theorem r3_endpoint_fee {L : ℝ} (hL : 42.83 ≤ L) :
    weightedReductionError L ≤ 2.55 * L * Real.exp (-L / 4) := by
  let x := Real.exp (L/4)
  have hx : 1024 ≤ x := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.exp_one_gt_two.le 10
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h.trans (Real.exp_le_exp.mpr (by linarith))
  have hpos : 0 < x := by linarith
  have hm : 0 < x-1 := by linarith
  have hratio : 2*x/(x-1) ≤ 2.003 := (div_le_iff₀ hm).mpr (by linarith)
  have hinv : 4/x ≤ 0.004 := (div_le_iff₀ hpos).mpr (by linarith)
  have hfac : 0.54 + 2*x/(x-1) + 4/x ≤ 2.55 := by linarith
  have hnon : 0 ≤ L / x := div_nonneg (by linarith) hpos.le
  have h2 : Real.exp (L/2) = x*x := by
    rw [show L/2 = L/4 + L/4 by ring, Real.exp_add]
  rw [weightedReductionError_eq, Real.exp_neg, Real.exp_neg, h2,
    show -L/4 = -(L/4) by ring, Real.exp_neg]
  change 0.54 * L * x⁻¹ + 2*L/(x-1) + 4*L*(x*x)⁻¹ ≤ 2.55*L*x⁻¹
  calc _ = (L/x) * (0.54 + 2*x/(x-1) + 4/x) := by field_simp [hpos.ne',hm.ne']
       _ ≤ (L/x)*2.55 := mul_le_mul_of_nonneg_left hfac hnon
       _ = _ := by ring

/-- The uniform envelope used by the middle and upper ranges. -/
theorem r3_endpoint_fee_nine {L : ℝ} (hL : 42.83 ≤ L) :
    weightedReductionError L ≤ 9 * L * Real.exp (-L / 4) :=
  (r3_endpoint_fee hL).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (2.55:ℝ) ≤ 9) (by linarith)) (Real.exp_pos _).le)

end OnePlusThree

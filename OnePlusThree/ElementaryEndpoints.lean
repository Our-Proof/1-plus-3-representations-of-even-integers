module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

namespace OnePlusThree

private theorem endpoint_exp_twenty : (2 : ℝ)^20 ≤ Real.exp 20 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.exp_one_gt_two.le 20
  rw [← Real.exp_nat_mul] at h
  norm_num at h ⊢
  exact h

/-- Left endpoint of the normalized secondary error in Lemma 2. -/
theorem progression_endpoint_scalar :
    (3 * 42.83 + 10 + 30 / 42.83 : ℝ) ≤ Real.exp (42.83 / 2) / 800 := by
  have h := endpoint_exp_twenty.trans (Real.exp_le_exp.mpr (by norm_num : (20:ℝ) ≤ 42.83/2))
  norm_num at h
  linarith

/-- The analytic range overlaps the published Goldbach computation. -/
theorem goldbach_endpoint_overlap : Real.exp (42.83 : ℝ) < (4 * 10 ^ 18 : ℕ) := by
  push_cast
  apply (Real.lt_log_iff_exp_lt (by positivity)).mp
  rw [show (4000000000000000000 : ℝ) = 4 * 10 ^ 18 by norm_num]
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_four_eq, Real.log_ten_eq]
  norm_num only [Nat.cast_ofNat]
  linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]

/-- The lower Euler--Mertens factor at log z = 720. -/
theorem tail_gamma_endpoint :
    1 / 2 < Real.exp (-Real.eulerMascheroniConstant) *
      (1 - 0.12 * 720 * Real.exp (-(0.5 * 720))) := by
  have hg : 0.51 ≤ Real.exp (-Real.eulerMascheroniConstant) := by
    have h := Real.add_one_le_exp (Real.log 2 - Real.eulerMascheroniConstant)
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
    linarith [Real.log_two_gt_d9, Real.eulerMascheroniConstant_lt_two_thirds]
  have hlarge : 10000 ≤ Real.exp (0.5 * 720) :=
    (show (10000:ℝ) ≤ 2^20 by norm_num).trans (endpoint_exp_twenty.trans
      (Real.exp_le_exp.mpr (by norm_num)))
  have hsmall : Real.exp (-(0.5 * 720)) ≤ 1 / 10000 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hlarge
  have herr : 0.99 ≤ 1 - 0.12 * 720 * Real.exp (-(0.5 * 720)) := by linarith
  exact (show (1:ℝ)/2 < 0.51*0.99 by norm_num).trans_le
    (mul_le_mul hg herr (by norm_num) (Real.exp_pos _).le)

/-- Threshold for the auxiliary sieve cutoff in Section 5. -/
theorem tail_log_320_lt_six : Real.log 320 < 6 := by
  rw [show (320:ℝ) = 2^6 * 5 by norm_num, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

end OnePlusThree

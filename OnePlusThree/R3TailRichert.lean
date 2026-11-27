import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

open scoped BigOperators Interval
open MeasureTheory

namespace OnePlusThree

noncomputable def r3RichertKernel (x : ℝ) : ℝ :=
  (1 - x / 0.43) * max 1 (0.3825 / (0.49 - x))

theorem r3_richert_nonneg {x : ℝ} (hx : x ≤ 0.43) :
    0 ≤ r3RichertKernel x := by
  unfold r3RichertKernel
  exact mul_nonneg (sub_nonneg.mpr ((div_le_one₀ (by norm_num)).mpr hx))
    (zero_le_one.trans (le_max_left _ _))

theorem r3_richert_antitone : AntitoneOn r3RichertKernel (Set.Icc 0.06 0.43) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ 1 - x / 0.43 := sub_nonneg.mpr ((div_le_one₀ (by norm_num)).mpr hx.2)
  have hy' : 0 ≤ 1 - y / 0.43 := sub_nonneg.mpr ((div_le_one₀ (by norm_num)).mpr hy.2)
  have hxpos : 0 < 0.49 - x := by linarith [hx.2]
  have hypos : 0 < 0.49 - y := by linarith [hy.2]
  unfold r3RichertKernel
  rw [mul_max_of_nonneg _ _ hy', mul_max_of_nonneg _ _ hx', mul_one, mul_one]
  apply max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right hxy (by norm_num)) 1)
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hypos hxpos]
  field_simp
  nlinarith only [hxy]

theorem r3_richert_continuous : ContinuousOn r3RichertKernel (Set.Icc 0.06 0.43) := by
  unfold r3RichertKernel
  fun_prop (disch := intro x hx; dsimp; linarith [hx.2])

theorem r3_richert_le_one {x : ℝ} (hx : x ∈ Set.Icc 0.06 0.43) : r3RichertKernel x ≤ 1 := by
  exact (r3_richert_antitone (a := 0.06) (by constructor <;> norm_num) hx hx.1).trans
    (by norm_num [r3RichertKernel])

private theorem r3_kernel_integrable {a b : ℝ} (ha : 0.06 ≤ a) (hb : b ≤ 0.43) (hab : a ≤ b) :
    IntervalIntegrable (fun x => r3RichertKernel x / x) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  apply ContinuousOn.div (r3_richert_continuous.mono (Set.Icc_subset_Icc ha hb)) continuous_id.continuousOn
  intro x hx
  dsimp
  linarith [hx.1]

theorem r3_richert_lower_integral :
    (∫ x in (0.06 : ℝ)..0.1075, r3RichertKernel x / x) =
      Real.log (43 / 24) - 19 / 172 := by
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0.06 0.1075 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    exact continuousOn_inv₀.mono (fun x hx => by
      change x ≠ 0
      linarith [hx.1])
  calc
    _ = ∫ x in (0.06 : ℝ)..0.1075, x⁻¹ - 1 / 0.43 := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      have hpos : 0 < x := by linarith [hx.1]
      have hden : 0 < 0.49 - x := by linarith [hx.2]
      unfold r3RichertKernel
      dsimp only
      rw [max_eq_left (show 0.3825 / (0.49-x) ≤ 1 from (div_le_one₀ hden).mpr (by linarith [hx.2]))]
      field_simp
    _ = _ := by
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
        integral_inv (by rw [Set.uIcc_of_le (by norm_num)]; norm_num),
        intervalIntegral.integral_const, smul_eq_mul]
      norm_num

theorem r3_richert_upper_integral {a : ℝ} (ha : 0.1075 ≤ a) (hb : a ≤ 0.43) :
    (∫ x in a..0.43, r3RichertKernel x / x) =
      (153 / 196) * (Real.log (0.43 / a) - (6 / 43) * Real.log ((0.49 - a) / 0.06)) := by
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a 0.43 := by
    apply ContinuousOn.intervalIntegrable_of_Icc hb
    exact continuousOn_inv₀.mono (fun x hx => by change x ≠ 0; linarith [hx.1])
  have hj : IntervalIntegrable (fun x : ℝ => (0.49 - x)⁻¹) volume a 0.43 := by
    apply ContinuousOn.intervalIntegrable_of_Icc hb
    apply (continuous_const.sub continuous_id).continuousOn.inv₀
    intro x hx
    dsimp
    linarith [hx.2]
  calc
    _ = ∫ x in a..0.43, (153 / 196) * (x⁻¹ - (6 / 43) * (0.49 - x)⁻¹) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hb] at hx
      have hpos : 0 < x := by linarith [hx.1]
      have hden : 0 < 0.49 - x := by linarith [hx.2]
      unfold r3RichertKernel
      dsimp only
      rw [max_eq_right (show 1 ≤ 0.3825 / (0.49-x) from (one_le_div hden).mpr (by linarith [hx.1]))]
      field_simp
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi (hj.const_mul _),
        intervalIntegral.integral_const_mul,
        integral_inv (by rw [Set.uIcc_of_le hb]; intro h; linarith [h.1]),
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹),
        integral_inv (by rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.1])]
      norm_num

private theorem r3_log_upper_decimals :
    Real.log (43 / 24 : ℝ) < 0.584 ∧ Real.log (344 / 239 : ℝ) < 0.365 ∧
    Real.log (43 / 6 : ℝ) < 1.975 := by
  constructor
  · apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
      (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.584) 7)
  constructor
  · apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
      (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.365) 6)
  · apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial_succ])
      (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.975) 11)

private theorem r3_log_lower_decimals :
    1.852 < Real.log (51 / 8 : ℝ) ∧ 1.159 < Real.log (51 / 16 : ℝ) := by
  have he : Real.exp 2 < 7.389057 := by
    have h := mul_self_lt_mul_self (Real.exp_pos 1).le Real.exp_one_lt_d9
    rw [← Real.exp_add] at h
    norm_num at h
    linarith
  constructor
  · apply (Real.lt_log_iff_exp_lt (by norm_num)).2
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.148) 6
    norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h
    have he' := he
    rw [show (2:ℝ) = 1.852 + 0.148 by norm_num, Real.exp_add] at he'
    by_contra! hc
    nlinarith only [he', mul_le_mul_of_nonneg_left h (Real.exp_pos 1.852).le, hc]
  · apply (Real.lt_log_iff_exp_lt (by norm_num)).2
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.841) 9
    norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h
    have he' := he
    rw [show (2:ℝ) = 1.159 + 0.841 by norm_num, Real.exp_add] at he'
    by_contra! hc
    nlinarith only [he', mul_le_mul_of_nonneg_left h (Real.exp_pos 1.159).le, hc]

theorem r3_richert_integrals :
    (∫ x in (0.06:ℝ)..0.43, r3RichertKernel x / x) < 1.354 ∧
    (∫ x in (239/800:ℝ)..0.43, r3RichertKernel x / x) < 0.159 := by
  have hdiv := intervalIntegral.integral_add_adjacent_intervals
    (r3_kernel_integrable (a := 0.06) (b := 0.1075) (by norm_num) (by norm_num) (by norm_num))
    (r3_kernel_integrable (a := 0.1075) (b := 0.43) (by norm_num) (by norm_num) (by norm_num))
  rw [r3_richert_lower_integral, r3_richert_upper_integral (by norm_num) (by norm_num)] at hdiv
  have hlast := r3_richert_upper_integral (a := 239/800) (by norm_num) (by norm_num)
  norm_num at hlast hdiv
  have hfour : Real.log 4 < 1.3863 := by rw [Real.log_four_eq]; linarith [Real.log_two_lt_d9]
  constructor
  · linarith only [hdiv, r3_log_upper_decimals.1, hfour, r3_log_lower_decimals.1]
  · linarith only [hlast, r3_log_upper_decimals.2.1, r3_log_lower_decimals.2]

theorem r3_reciprocal_integral_numeric : Real.log (0.43 / 0.06 : ℝ) - 1 + 0.06 / 0.43 + 0.005 < 1.12 := by
  rw [show (0.43 / 0.06 : ℝ) = 43/6 by norm_num]
  linarith only [r3_log_upper_decimals.2.2]

end OnePlusThree

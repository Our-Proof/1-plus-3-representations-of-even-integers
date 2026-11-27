import OnePlusThree.Margin
import OnePlusThree.R3Scalar
import Mathlib.Tactic.FieldSimp

namespace OnePlusThree

/-- The error in the prefix mass estimate at the smallest tail cutoff. -/
theorem r3_tail_partial_summation_cost :
    Real.exp (-3) / 12 + 0.051 * Real.exp (-6) * (5/12 + 2/12^2) +
      1 / (Real.exp 12 - 1) < 0.0043 := by r3_decimal <;> ring

/-- The coefficient for all q plus the excess coefficient on the final interval. -/
theorem r3_tail_subtraction_cost {all last : ℝ} (h₁ : all ≤ 1.354 + 0.0043)
    (h₂ : last ≤ 0.159 + 0.0043) :
    (43 / 72) * (1.105 * all + 0.025 * last) < 0.899 := by linarith

theorem r3_tail_lower_support_cost {L : ℝ} (hL : 200 ≤ L) :
    4*0.06*(2^11/41^2) * (1/(120*3^5) + Real.exp (-(0.04*L))/(24*3^4)) *
      (L^2 * Real.exp (-(0.0575*L))) < 0.00001 := by
  have hd := tail_quadratic_exp_decay (c := 0.0575) (s := 200) (by norm_num) hL (by norm_num)
  have he : Real.exp (-(0.04*L)) ≤ Real.exp (-8) := Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ 4*0.06*(2^11/41^2) * (1/(120*3^5) + Real.exp (-8)/(24*3^4)) *
        (200^2 * Real.exp (-(0.0575*200))) := by
          apply mul_le_mul _ hd (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith only [he]) (by norm_num)
    _ < _ := by r3_decimal <;> ring

theorem r3_tail_upper_support_cost {L : ℝ} (hL : 200 ≤ L) :
    (4*0.06*(43/72)*0.00001*1.12) * (L^2 * Real.exp (-(0.01*L))) < 0.009 := by
  have hd := tail_quadratic_exp_decay (c := 0.01) (s := 200) (by norm_num) hL (by norm_num)
  exact (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4*0.06*(43/72)*0.00001*1.12)).trans_lt
    (by r3_decimal <;> ring)

theorem r3_tail_floor_support_cost {L : ℝ} (hL : 200 ≤ L) :
    ((43/72)*4*0.06*2^11*(5/0.43^2)) * Real.exp (-(0.07*L)) < 0.007 := by
  have hd : Real.exp (-(0.07*L)) ≤ Real.exp (-14) := Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ (43/72)*4*0.06*2^11*(5/0.43^2))).trans_lt
    (by r3_decimal <;> ring)

private theorem r3_div_by_exp_sub_one (w x : ℝ) (hx : 0 < x) :
    w / (Real.exp x - 1) = w * Real.exp (-x) / (1 - Real.exp (-x)) := by
  apply (div_eq_div_iff (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).ne').mpr
  have h : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination -w * h

theorem r3_tail_edge_cost {L J : ℝ} (hL : 200 ≤ L) (hJ : J ≤ 9*L*Real.exp (-(0.25*L))) :
    0.12 * L * (J + 1/(Real.exp (0.06*L)-1)) < 0.0003 := by
  have hq := tail_quadratic_exp_decay (c := 0.25) (s := 200) (by norm_num) hL (by norm_num)
  have hlin := tail_linear_exp_decay (c := 0.06) (s := 200) (by norm_num) hL (by norm_num)
  have hden : L/(Real.exp (0.06*L)-1) ≤ 200/(Real.exp (0.06*200)-1) := by
    rw [r3_div_by_exp_sub_one L _ (by linarith), r3_div_by_exp_sub_one 200 _ (by norm_num)]
    exact tail_div_one_sub_exp (by norm_num) (by norm_num) hL (by positivity) hlin
  have hlim : 0.12*(9*(200^2*Real.exp (-(0.25*200)))+200/(Real.exp (0.06*200)-1)) < 0.0003 := by
    r3_decimal <;> ring
  have hj := mul_le_mul_of_nonneg_left hJ (show 0 ≤ L by linarith)
  simp only [div_eq_mul_inv] at hden hlim ⊢
  nlinarith only [hq, hden, hlim, hj]

/-- Reassemble the costs after division by XV(z), then remove the normalization. -/
theorem r3_tail_count_final {N L V R lower upper lowerAP upperAP floorAP edge : ℝ}
    (hN : 0 < N) (hL : 200 ≤ L) (hV : 0.70 < V*(0.06*L))
    (hmain : lower - upper - 0.27*(lowerAP+upperAP+floorAP) - edge ≤ L*R/((N/2)*V))
    (hlower : 0.974 ≤ lower) (hupper : upper ≤ 0.899)
    (hl : lowerAP ≤ 0.00001) (hu : upperAP ≤ 0.009) (hf : floorAP ≤ 0.007)
    (he : edge ≤ 0.0003) : 0.410*N/L^2 < R := by
  have hLpos : 0 < L := by linarith
  have hVpos : 0 < V := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hLpos.le]
  have hnorm : 0.0703 < L*R/((N/2)*V) := by linarith
  have hraw := (lt_div_iff₀ (show 0 < (N/2)*V by positivity)).mp hnorm
  have hrawL := mul_lt_mul_of_pos_right hraw hLpos
  have hvolN := mul_lt_mul_of_pos_left hV hN
  apply (div_lt_iff₀ (sq_pos_of_pos hLpos)).mpr
  nlinarith only [hrawL, hvolN, hN]

end OnePlusThree

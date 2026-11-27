import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OnePlusThree

open MeasureTheory

/-- Remainder of the integrated explicit formula for the rational field. -/
noncomputable def r3PsiRemainder (C x : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..x, Chebyshev.psi t) - x^2/2 + x*Real.log (2*Real.pi) - C

/-- The same two secants bound both one-sided values at a discontinuity. -/
theorem r3PsiSecants {C x v : ℝ} (hx : 40 ≤ x)
    (rem : ∀ t : ℝ, 16 ≤ t → |r3PsiRemainder C t| ≤ 0.051*t^(3/2:ℝ))
    (hleft : ∀ t < x, Chebyshev.psi t ≤ v)
    (hright : ∀ t > x, v ≤ Chebyshev.psi t) :
    |v-x+Real.log (2*Real.pi)| ≤ x^(3/4:ℝ)/2 := by
  let y := x^((4:ℝ)⁻¹)
  have hx₀ : 0 < x := by linarith
  have hy : 0 < y := Real.rpow_pos_of_pos hx₀ _
  have hy₄ : y^4 = x := Real.rpow_inv_natCast_pow hx₀.le (by decide : 4 ≠ 0)
  have hy₂ : 2 ≤ y := by
    by_contra! h
    have := pow_le_pow_left₀ hy.le h.le 4
    nlinarith
  have hy₃ : x^(3/4:ℝ) = y^3 := by
    dsimp [y]
    rw [← Real.rpow_mul_natCast hx₀.le]
    norm_num
  have hy₆ : x^(3/2:ℝ) = y^6 := by
    dsimp [y]
    rw [← Real.rpow_mul_natCast hx₀.le]
    norm_num
  let h := y^3/2
  have hh : 0 < h := by dsimp [h]; positivity
  have hsmall : h ≤ x/4 := by
    dsimp [h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy₂) (pow_nonneg hy.le 3)]
  have hconstant : (5/4:ℝ)^(3/2:ℝ) ≤ 1.4 := by
    have hpow : ((5/4:ℝ)^(3/2:ℝ))^2 = (5/4:ℝ)^3 := by
      rw [← Real.rpow_mul_natCast (by norm_num)]
      norm_num
    nlinarith [sq_nonneg ((5/4:ℝ)^(3/2:ℝ) - 1.4)]
  have hfor : (x+h)^(3/2:ℝ) ≤ 1.4*y^6 := by
    calc
      _ ≤ ((5/4)*x)^(3/2:ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = (5/4:ℝ)^(3/2:ℝ)*y^6 := by rw [Real.mul_rpow (by norm_num) hx₀.le, hy₆]
      _ ≤ _ := mul_le_mul_of_nonneg_right hconstant (pow_nonneg hy.le 6)
  have hback : (x-h)^(3/2:ℝ) ≤ y^6 := by
    rw [← hy₆]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have e := abs_le.mp (rem x (by linarith))
  have f := abs_le.mp (rem (x+h) (by linarith))
  have b := abs_le.mp (rem (x-h) (by linarith))
  have ilow := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by linarith : x-h ≤ x)
    Chebyshev.psi_mono.intervalIntegrable (intervalIntegrable_const (c := v))
    (fun t ht => hleft t ht.2)
  have ihigh := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (by linarith : x ≤ x+h)
    (intervalIntegrable_const (c := v)) Chebyshev.psi_mono.intervalIntegrable
    (fun t ht => hright t ht.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at ilow ihigh
  have low := intervalIntegral.integral_add_adjacent_intervals
    (a := (0:ℝ)) (b := x-h) (c := x) (μ := volume) Chebyshev.psi_mono.intervalIntegrable
    Chebyshev.psi_mono.intervalIntegrable
  have high := intervalIntegral.integral_add_adjacent_intervals
    (a := (0:ℝ)) (b := x) (c := x+h) (μ := volume) Chebyshev.psi_mono.intervalIntegrable
    Chebyshev.psi_mono.intervalIntegrable
  dsimp [r3PsiRemainder] at e f b
  rw [hy₆] at e
  rw [hy₃, abs_le]
  have hh₂ : h^2 = y^6/4 := by dsimp [h]; ring
  constructor
  · apply le_of_mul_le_mul_right (a := h) _ hh
    change -(y^3/2)*h ≤ (v-x+Real.log (2*Real.pi))*h
    change -h*h ≤ (v-x+Real.log (2*Real.pi))*h
    nlinarith only [e.1,b.2,hback,low,ilow,hh₂,pow_nonneg hy.le 6]
  · apply le_of_mul_le_mul_right (a := h) _ hh
    change (v-x+Real.log (2*Real.pi))*h ≤ h*h
    nlinarith only [e.1,f.2,hfor,high,ihigh,hh₂,pow_nonneg hy.le 6]

theorem r3PsiSecants_right {C x : ℝ} (hx : 40 ≤ x)
    (rem : ∀ t : ℝ, 16 ≤ t → |r3PsiRemainder C t| ≤ 0.051*t^(3/2:ℝ)) :
    |Chebyshev.psi x-x+Real.log (2*Real.pi)| ≤ x^(3/4:ℝ)/2 :=
  r3PsiSecants hx rem (fun _ ht => Chebyshev.psi_mono ht.le)
    (fun _ ht => Chebyshev.psi_mono ht.le)

/-- Values just below a real cutoff exclude the possible prime-power jump. -/
theorem r3PsiSecants_left {C x : ℝ} (hx : 40 ≤ x)
    (rem : ∀ t : ℝ, 16 ≤ t → |r3PsiRemainder C t| ≤ 0.051*t^(3/2:ℝ)) :
    |Chebyshev.psi ((⌈x⌉₊-1:ℕ):ℝ)-x+Real.log (2*Real.pi)| ≤ x^(3/4:ℝ)/2 := by
  apply r3PsiSecants hx rem
  · intro t ht
    rw [Chebyshev.psi_eq_psi_coe_floor t]
    apply Chebyshev.psi_mono
    have := Nat.floor_lt_ceil_of_lt_of_pos ht (by linarith)
    exact_mod_cast (show ⌊t⌋₊ ≤ ⌈x⌉₊-1 by omega)
  · intro t ht
    apply Chebyshev.psi_mono
    have hceil : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr (by linarith)
    rw [Nat.cast_sub hceil, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]

end OnePlusThree

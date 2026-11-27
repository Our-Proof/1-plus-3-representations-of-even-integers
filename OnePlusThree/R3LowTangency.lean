import OnePlusThree.R3PrimeMassDefs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OnePlusThree

noncomputable abbrev r3LowTangentConstant : ℝ :=
  (Real.log 58 - Real.exp (-Real.log 58/4)/2 -
    0.255*Real.exp (-Real.log 58/2) - Real.log 58/57)/0.43

theorem r3Low_fixed_weight_identity {L : ℝ} (hL : 0 < L) :
    r3PrimeW (Real.log 58) (0.43*L) = r3PrimeW (Real.log 58) 25.8 +
      (Real.log L + r3LowTangentConstant/L) -
      (Real.log 60 + r3LowTangentConstant/60) := by
  have ha : 0 < Real.log 58 := Real.log_pos (by norm_num)
  unfold r3PrimeW r3LowTangentConstant
  rw [show (25.8:ℝ)=0.43*60 by norm_num, Real.exp_log (by norm_num : (0:ℝ)<58)]
  rw [Real.log_div (by positivity) ha.ne', Real.log_div (by positivity) ha.ne',
    Real.log_mul (by norm_num) hL.ne', Real.log_mul (by norm_num) (by norm_num)]
  field_simp [hL.ne', ha.ne']
  <;> ring

private theorem low_log_deriv (c x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun L : ℝ => Real.log L + c/L) (x⁻¹-c/x^2) x := by
  convert (Real.hasDerivAt_log hx.ne').add
    ((hasDerivAt_const x c).div (hasDerivAt_id x) hx.ne') using 1
  · rfl
  · simp only [id_eq,zero_mul,mul_one,zero_sub]
    ring

private theorem low_log_deriv2 (c x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun L : ℝ => L⁻¹-c/L^2) ((2*c-x)/x^3) x := by
  convert ((hasDerivAt_id x).inv hx.ne').sub
    ((hasDerivAt_const x c).div ((hasDerivAt_id x).pow 2) (pow_ne_zero _ hx.ne')) using 1
  · rfl
  · simp only [Pi.pow_apply,id_eq,zero_mul,mul_one,zero_sub]
    field_simp [hx.ne'] <;> ring

theorem r3Low_log_concave {c : ℝ} (hc : 2*c ≤ 42.83) :
    ConcaveOn ℝ (Set.Icc 42.83 70) (fun L : ℝ => Real.log L + c/L) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun x => x⁻¹-c/x^2)
    (f'' := fun x => (2*c-x)/x^3) (convex_Icc ..)
  · intro x hx
    exact (low_log_deriv c x (by linarith [hx.1])).continuousAt.continuousWithinAt
  · intro x hx
    have hl := (interior_subset hx).1
    exact (low_log_deriv c _ (by linarith)).hasDerivWithinAt
  · intro x hx
    have hl := (interior_subset hx).1
    exact (low_log_deriv2 c _ (by linarith)).hasDerivWithinAt
  · intro x hx
    have hl := (interior_subset hx).1
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem r3Low_fixed_tangent {L : ℝ} (hL : L ∈ Set.Icc 42.83 70)
    (hc : 8.777 < r3LowTangentConstant ∧ r3LowTangentConstant < 8.779)
    (hw : r3PrimeW (Real.log 58) 25.8 < 1.066607) :
    r3PrimeW (Real.log 58) (0.43*L) ≤ 0.213 + 0.01423*L := by
  have hpos : 0 < L := by linarith [hL.1]
  have hc' := r3Low_log_concave (c := r3LowTangentConstant) (by linarith [hc.2])
  have h60 : (60:ℝ) ∈ Set.Icc 42.83 70 := by constructor <;> norm_num
  have hd := low_log_deriv r3LowTangentConstant 60 (by norm_num)
  have htan : Real.log L + r3LowTangentConstant/L -
      (Real.log 60 + r3LowTangentConstant/60) ≤
      (60⁻¹-r3LowTangentConstant/60^2)*(L-60) := by
    rcases lt_trichotomy L 60 with h | rfl | h
    · have ht := hc'.le_slope_of_hasDerivAt hL h60 h hd
      rw [slope_def_field, le_div_iff₀ (by linarith)] at ht
      linarith
    · simp
    · have ht := hc'.slope_le_of_hasDerivAt h60 hL h hd
      rw [slope_def_field, div_le_iff₀ (by linarith)] at ht
      exact ht
  rw [r3Low_fixed_weight_identity hpos]
  have hslope : 60⁻¹-r3LowTangentConstant/60^2 < 0.01423 := by linarith [hc.1]
  have hintercept : r3PrimeW (Real.log 58) 25.8 - 1 + r3LowTangentConstant/60 < 0.213 := by
    linarith [hc.2]
  nlinarith [mul_le_mul_of_nonneg_right hslope.le hpos.le]

end OnePlusThree

import OnePlusThree.R3PrimeMassZeta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace OnePlusThree

/-- The series and closed forms for the rational-field remainder in
Grenié–Molteni, Math. Comp. 85, Lemma 3.3. -/
theorem r3RiemannRemainder_series {x : ℝ} (hx : 1 < x) :
    HasSum (r3TrivialZeroTerm x) (-gmRiemannRemainder x) := by
  have hx₀ : 0 < x := by linarith
  have hi : 0 < x⁻¹ := inv_pos.mpr hx₀
  have hi₁ : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hodd := Real.hasSum_log_sub_log_of_abs_lt_one (x := x⁻¹) (by simpa only [abs_of_pos hi] using hi₁)
  have heven := Real.hasSum_pow_div_log_of_abs_lt_one
    (by rw [abs_of_nonneg (sq_nonneg x⁻¹)]; nlinarith [mul_pos hi (sub_pos.mpr hi₁)] :
      |x⁻¹^2| < 1)
  have h := (hodd.sub (heven.mul_left x)).mul_left (1/2:ℝ)
  convert h using 1
  · funext n
    unfold r3TrivialZeroTerm
    rw [pow_succ x⁻¹ (2*n), pow_mul, pow_succ (x⁻¹^2) n]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have h₁ : (n:ℝ)+1 ≠ 0 := by linarith
    have h₂ : 2*(n:ℝ)+1 ≠ 0 := by linarith
    rw [show 2*((n:ℝ)+1)-1=2*(n:ℝ)+1 by ring]
    field_simp [hx₀.ne',h₁,h₂]
    ring
  · unfold gmRiemannRemainder
    rw [show 1/x^2=x⁻¹^2 by simp [one_div], one_div x,
      Real.log_div (by linarith : 1+x⁻¹≠0) (by linarith : 1-x⁻¹≠0)]
    ring

theorem r3GMChebyshev_one : gmChebyshev (fun _ => 1) = Chebyshev.psi := by
  funext x
  rw [gmChebyshev, Chebyshev.psi_eq_sum_Icc, Nat.range_eq_Icc_zero_sub_one _ (Nat.succ_ne_zero _)]
  simp

end OnePlusThree

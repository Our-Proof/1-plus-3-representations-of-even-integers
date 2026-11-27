import OnePlusThree.R3PrimeMassKernel
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace OnePlusThree

open MeasureTheory Set
open scoped Interval

theorem r3PrimeKernelDD_continuousAt (c : ℝ) {x : ℝ} (hx : 1 < x) :
    ContinuousAt (r3PrimeKernelDD c) x := by
  have h0 : x ≠ 0 := by linarith
  have hl := (Real.log_pos hx).ne'
  unfold r3PrimeKernelDD
  fun_prop (disch := first | assumption | positivity)

/-- The primitive used to majorize the square-root integral retains both endpoints. -/
theorem r3PrimeKernel_sqrt_integral {A B c : ℝ} (hA : 1 < A) (hAB : A ≤ B)
    (hc : c ≤ 1 / Real.log B) :
    (∫ x in A..B, Real.sqrt x * (-r3PrimeKernelD c x)) ≤
      2 * Real.sqrt A * r3PrimeKernel c A := by
  let F := fun x : ℝ => -(Real.sqrt x * r3PrimeKernel c x) -
    A * r3PrimeKernel c A / Real.sqrt x
  let G := fun x : ℝ => -(1 / (2*Real.sqrt x) * r3PrimeKernel c x +
    Real.sqrt x * r3PrimeKernelD c x) -
    (0 * Real.sqrt x - A * r3PrimeKernel c A * (1 / (2*Real.sqrt x))) / (Real.sqrt x)^2
  have hd : ∀ x ∈ [[A,B]], HasDerivAt F (G x) x := by
    intro x hx
    rw [uIcc_of_le hAB] at hx
    have hx₁ := hA.trans_le hx.1
    have hx₀ : 0 < x := by linarith
    have hs := Real.hasDerivAt_sqrt hx₀.ne'
    exact ((hs.mul (r3PrimeKernel_hasDeriv c hx₁)).neg).sub
      ((hasDerivAt_const x (A*r3PrimeKernel c A)).div hs (Real.sqrt_pos.2 hx₀).ne')
  have hG : ContinuousOn G [[A,B]] := by
    intro x hx
    rw [uIcc_of_le hAB] at hx
    have hx₁ := hA.trans_le hx.1
    have hx₀ : 0 < x := by linarith
    have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.2 hx₀).ne'
    have hk := (r3PrimeKernel_hasDeriv c hx₁).continuousAt
    have hk' := (r3PrimeKernelD_hasDeriv c hx₁).continuousAt
    apply ContinuousAt.continuousWithinAt
    dsimp only [G]
    fun_prop (disch := first | assumption | positivity)
  have hW : ContinuousOn (fun x => Real.sqrt x * (-r3PrimeKernelD c x)) [[A,B]] := by
    intro x hx
    rw [uIcc_of_le hAB] at hx
    exact (Real.continuous_sqrt.continuousAt.mul
      (r3PrimeKernelD_hasDeriv c (hA.trans_le hx.1)).continuousAt.neg).continuousWithinAt
  have hpoint : ∀ x ∈ Icc A B, Real.sqrt x * (-r3PrimeKernelD c x) ≤ G x := by
    intro x hx
    have hx₁ := hA.trans_le hx.1
    have hA₀ : 0 < A := by linarith
    have hx₀ : 0 < x := by linarith
    have hs := Real.sqrt_pos.mpr hx₀
    have hlog := Real.log_le_log hA₀ hx.1
    have hinv := one_div_le_one_div_of_le (Real.log_pos hA) hlog
    have hmass : x * r3PrimeKernel c x ≤ A * r3PrimeKernel c A := by
      dsimp [r3PrimeKernel]
      rw [mul_comm x, div_mul_cancel₀ _ hx₀.ne', mul_comm A, div_mul_cancel₀ _ hA₀.ne']
      linarith only [hinv]
    have scalar {s k u m : ℝ} (hs : 0 < s) (hm : s^2*k ≤ m) :
        s * (-u) ≤ -(1/(2*s)*k+s*u)-(0*s-m*(1/(2*s)))/s^2 := by
      field_simp
      linarith only [hm]
    dsimp only [G]
    apply scalar hs
    rwa [Real.sq_sqrt hx₀.le]
  have hi := intervalIntegral.integral_mono_on (μ := volume) hAB hW.intervalIntegrable hG.intervalIntegrable hpoint
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hG.intervalIntegrable] at hi
  have hA₀ : 0 < A := by linarith
  have hB₁ := hA.trans_le hAB
  have hKA := (r3PrimeKernel_signs hA
    (hc.trans (one_div_le_one_div_of_le (Real.log_pos hA) (Real.log_le_log hA₀ hAB)))).1
  have hKB := (r3PrimeKernel_signs hB₁ hc).1
  have hs := Real.sqrt_pos.mpr hA₀
  have ha : A * r3PrimeKernel c A / Real.sqrt A = Real.sqrt A * r3PrimeKernel c A := by
    apply (div_eq_iff hs.ne').mpr
    linear_combination -(r3PrimeKernel c A) * (Real.sq_sqrt hA₀.le)
  have hb : F B ≤ 0 := by
    dsimp only [F]
    have := div_nonneg (mul_nonneg hA₀.le hKA) (Real.sqrt_nonneg B)
    linarith [mul_nonneg (Real.sqrt_nonneg B) hKB]
  dsimp only [F] at hi hb
  rw [ha] at hi
  linarith

theorem r3PrimeKernel_curvature {A B c : ℝ} (hA : 1 < A) (hAB : A ≤ B)
    (hc : c ≤ 1 / Real.log B) :
    A * Real.sqrt A * (-r3PrimeKernelD c A) + B * Real.sqrt B * (-r3PrimeKernelD c B) +
      (∫ x in A..B, x * Real.sqrt x * r3PrimeKernelDD c x) ≤
      2*A*Real.sqrt A*(-r3PrimeKernelD c A) + 3*Real.sqrt A*r3PrimeKernel c A := by
  have hp : ∀ x ∈ [[A,B]], HasDerivAt (fun t => t*Real.sqrt t) ((3/2)*Real.sqrt x) x := by
    intro x hx
    rw [uIcc_of_le hAB] at hx
    have hx₀ : 0 < x := by linarith [hx.1]
    have hs := Real.sqrt_pos.mpr hx₀
    have he : (3/2)*Real.sqrt x = 1*Real.sqrt x + x*(1/(2*Real.sqrt x)) := by
      field_simp [hs.ne']
      nlinarith only [Real.sq_sqrt hx₀.le]
    rw [he]
    exact (hasDerivAt_id x).mul (Real.hasDerivAt_sqrt hx₀.ne')
  have hD : ∀ x ∈ [[A,B]], HasDerivAt (r3PrimeKernelD c) (r3PrimeKernelDD c x) x := by
    intro x hx
    rw [uIcc_of_le hAB] at hx
    exact r3PrimeKernelD_hasDeriv c (hA.trans_le hx.1)
  have hDint : ContinuousOn (r3PrimeKernelDD c) [[A,B]] := by
    intro x hx
    rw [uIcc_of_le hAB] at hx
    exact (r3PrimeKernelDD_continuousAt c (hA.trans_le hx.1)).continuousWithinAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hp hD
    ((continuous_const.mul Real.continuous_sqrt).intervalIntegrable _ _) hDint.intervalIntegrable
  have hscale : (∫ x in A..B, 3/2 * Real.sqrt x * r3PrimeKernelD c x) =
      -(3/2) * (∫ x in A..B, Real.sqrt x * (-r3PrimeKernelD c x)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [h, hscale]
  linarith only [r3PrimeKernel_sqrt_integral hA hAB hc]

/-- Integration by parts with the right derivative includes jump points of the Chebyshev function. -/
theorem r3PrimeKernel_centered_error {A B c : ℝ} (hA : 1 < A) (hAB : A ≤ B)
    (hc : c ≤ 1 / Real.log B) (Z E : ℝ → ℝ) (hZ : ContinuousOn Z [[A,B]])
    (hZE : ∀ x ∈ Ioo A B, HasDerivWithinAt Z (E x) (Ioi x) x)
    (hE : IntervalIntegrable E volume A B)
    (hsmall : ∀ x ∈ Icc A B, |Z x| ≤ 0.051 * (x*Real.sqrt x)) :
    -(∫ x in A..B, r3PrimeKernelD c x * E x) ≤
      0.051 * (2*A*Real.sqrt A*(-r3PrimeKernelD c A) + 3*Real.sqrt A*r3PrimeKernel c A) := by
  have hD : ContinuousOn (r3PrimeKernelD c) [[A,B]] := by
    intro x hx
    rw [uIcc_of_le hAB] at hx
    exact (r3PrimeKernelD_hasDeriv c (hA.trans_le hx.1)).continuousAt.continuousWithinAt
  have hDD : ContinuousOn (r3PrimeKernelDD c) [[A,B]] := by
    intro x hx
    rw [uIcc_of_le hAB] at hx
    exact (r3PrimeKernelDD_continuousAt c (hA.trans_le hx.1)).continuousWithinAt
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right hD hZ
    (fun x hx => (r3PrimeKernelD_hasDeriv c (hA.trans_le
      (show A < x by simpa only [min_eq_left hAB] using hx.1).le)).hasDerivWithinAt)
    (by simpa only [min_eq_left hAB, max_eq_right hAB] using hZE)
    hDD.intervalIntegrable hE
  have sign (x : ℝ) (hx : x ∈ Icc A B) := r3PrimeKernel_signs (hA.trans_le hx.1)
    (hc.trans (one_div_le_one_div_of_le (Real.log_pos (hA.trans_le hx.1))
      (Real.log_le_log (by linarith [hx.1]) hx.2)))
  have hw : ContinuousOn (fun x => x * Real.sqrt x * r3PrimeKernelDD c x) [[A,B]] :=
    (continuous_id.continuousOn.mul Real.continuous_sqrt.continuousOn).mul hDD
  have hupper := intervalIntegral.integral_mono_on (μ := volume) hAB (hDD.mul hZ).intervalIntegrable
    (continuousOn_const.mul hw).intervalIntegrable (fun x hx =>
        show r3PrimeKernelDD c x * Z x ≤ 0.051*(x*Real.sqrt x*r3PrimeKernelDD c x) by
          have := mul_le_mul_of_nonneg_left (abs_le.mp (hsmall x hx)).2 (sign x hx).2.2
          linarith only [this])
  change (∫ x in A..B, r3PrimeKernelDD c x * Z x) ≤
    ∫ x in A..B, 0.051 * (x*Real.sqrt x*r3PrimeKernelDD c x) at hupper
  rw [intervalIntegral.integral_const_mul] at hupper
  have mB := mul_le_mul_of_nonneg_left (abs_le.mp (hsmall B ⟨hAB,le_rfl⟩)).2
    (neg_nonneg.mpr (sign B ⟨hAB,le_rfl⟩).2.1)
  have mA := mul_le_mul_of_nonpos_left (abs_le.mp (hsmall A ⟨le_rfl,hAB⟩)).1
    (sign A ⟨le_rfl,hAB⟩).2.1
  rw [hi]
  linarith only [hupper, mA, mB, r3PrimeKernel_curvature hA hAB hc]

end OnePlusThree

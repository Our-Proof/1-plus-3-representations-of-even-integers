import OnePlusThree.R3PrimeKernelBounds
import OnePlusThree.R3PrimeMassPartial
import OnePlusThree.R3PrimeMassDefs

namespace OnePlusThree

open MeasureTheory Set
open scoped Interval

theorem r3Lambda_kernel_bound {A B c C : ℝ} (hA : 40 ≤ A) (hAB : A ≤ B)
    (hc : c ≤ 1 / Real.log B)
    (rem : ∀ t : ℝ, 16 ≤ t → |r3PsiRemainder C t| ≤ 0.051*t^(3/2:ℝ)) :
    (∑ n ∈ Finset.Icc ⌈A⌉₊ ⌊B⌋₊, r3PrimeKernel c n * ArithmeticFunction.vonMangoldt n) ≤
      (Real.log (Real.log B)-c*Real.log B)-(Real.log (Real.log A)-c*Real.log A) +
        (A^(3/4:ℝ)*r3PrimeKernel c A + B^(3/4:ℝ)*r3PrimeKernel c B)/2 +
        0.051*(2*A*Real.sqrt A*(-r3PrimeKernelD c A)+3*Real.sqrt A*r3PrimeKernel c A) := by
  have hA₀ : 0 < A := by linarith
  have hA₁ : 1 < A := by linarith
  have hB₁ := hA₁.trans_le hAB
  have hsecA := abs_le.mp (r3PsiSecants_left hA rem)
  have hsecB := abs_le.mp (r3PsiSecants_right (hA.trans hAB) rem)
  have hKA := (r3PrimeKernel_signs hA₁
    (hc.trans (one_div_le_one_div_of_le (Real.log_pos hA₁) (Real.log_le_log hA₀ hAB)))).1
  have hKB := (r3PrimeKernel_signs hB₁ hc).1
  have hE : IntervalIntegrable (fun t : ℝ => Chebyshev.psi t-t+Real.log (2*Real.pi)) volume A B :=
    (Chebyshev.psi_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable _ _)).add
      intervalIntegrable_const
  have hsmall (x : ℝ) (hx : x ∈ Icc A B) : |r3PsiRemainder C x| ≤ 0.051*(x*Real.sqrt x) := by
    have h := rem x (by linarith [hx.1])
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by linarith [hx.1] : 0 ≤ x) (by norm_num)] 
    convert h using 1
    norm_num
  have herr := r3PrimeKernel_centered_error hA₁ hAB hc (r3PsiRemainder C) _
    (r3PsiRemainder_continuous C).continuousOn
    (fun x hx => r3PsiRemainder_deriv_right C (hA₀.trans hx.1)) hE hsmall
  rw [r3Lambda_centered_abel hA₁ hAB, r3PrimeKernel_main hA₁ hAB]
  linarith only [herr, mul_le_mul_of_nonneg_left hsecA.1 hKA,
    mul_le_mul_of_nonneg_left hsecB.2 hKB]

private theorem r3Kernel_exp_quarter (t c : ℝ) :
    (Real.exp t)^(3/4:ℝ) * r3PrimeKernel c (Real.exp t) =
      Real.exp (-t/4)*(1/t-c) := by
  dsimp [r3PrimeKernel]
  rw [Real.log_exp, ← Real.exp_mul, show -t/4 = t*(3/4)-t by ring,
    Real.exp_sub]
  ring

private theorem r3Kernel_exp_half (t c : ℝ) :
    2*Real.exp t*Real.sqrt (Real.exp t)*(-r3PrimeKernelD c (Real.exp t))+
      3*Real.sqrt (Real.exp t)*r3PrimeKernel c (Real.exp t) =
    Real.exp (-t/2)*(5*(1/t-c)+2/t^2) := by
  dsimp [r3PrimeKernel,r3PrimeKernelD]
  rw [Real.log_exp, Real.sqrt_eq_rpow, ← Real.exp_mul,
    show -t/2 = t*(1/2)-t by ring, Real.exp_sub]
  field_simp [Real.exp_ne_zero]
  ring

/-- The two kernels share the same bound until the upper-end coefficient vanishes at c=1/b. -/
theorem r3Lambda_exp_kernel_bound {a b c C : ℝ} (ha : Real.log 40 ≤ a) (hab : a ≤ b)
    (hc : c ≤ 1/b)
    (rem : ∀ t : ℝ, 16 ≤ t → |r3PsiRemainder C t| ≤ 0.051*t^(3/2:ℝ)) :
    (∑ n ∈ Finset.Icc ⌈Real.exp a⌉₊ ⌊Real.exp b⌋₊,
        r3PrimeKernel c n * ArithmeticFunction.vonMangoldt n) ≤
    Real.log (b/a) - c*(b-a) +
      (Real.exp (-a/4)*(1/a-c) + Real.exp (-b/4)*(1/b-c))/2 +
      0.051*Real.exp (-a/2)*(5*(1/a-c)+2/a^2) := by
  have ha₀ := (Real.log_pos (by norm_num : (1:ℝ) < 40)).trans_le ha
  have hb₀ := ha₀.trans_le hab
  have h := r3Lambda_kernel_bound (c := c)
    ((Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 40)).mp ha)
    (Real.exp_le_exp.mpr hab) (by rwa [Real.log_exp]) rem
  rw [Real.log_exp, Real.log_exp, r3Kernel_exp_quarter, r3Kernel_exp_quarter,
    r3Kernel_exp_half] at h
  rw [Real.log_div hb₀.ne' ha₀.ne']
  linarith only [h]

theorem r3Lambda_mass_bound {a b C : ℝ} (ha : Real.log 40 ≤ a) (hab : a < b)
    (rem : ∀ t : ℝ, 16 ≤ t → |r3PsiRemainder C t| ≤ 0.051*t^(3/2:ℝ)) :
    (∑ n ∈ Finset.Icc ⌈Real.exp a⌉₊ ⌊Real.exp b⌋₊,
      r3PrimeKernel 0 n * ArithmeticFunction.vonMangoldt n) ≤ Real.log (b/a) + r3PrimeEta a b := by
  have hb := (Real.log_pos (by norm_num : (1:ℝ) < 40)).trans_le (ha.trans hab.le)
  have h := r3Lambda_exp_kernel_bound (c := 0) ha hab.le (by positivity) rem
  dsimp only [r3PrimeEta]
  convert h using 1
  ring

theorem r3Lambda_weight_bound {a b C : ℝ} (ha : Real.log 40 ≤ a) (hab : a < b)
    (rem : ∀ t : ℝ, 16 ≤ t → |r3PsiRemainder C t| ≤ 0.051*t^(3/2:ℝ)) :
    (∑ n ∈ Finset.Icc ⌈Real.exp a⌉₊ ⌊Real.exp b⌋₊,
      r3PrimeKernel (1/b) n * ArithmeticFunction.vonMangoldt n) ≤
      r3PrimeW a b - (1-a/b)/(Real.exp a-1) := by
  have hb := (Real.log_pos (by norm_num : (1:ℝ) < 40)).trans_le (ha.trans hab.le)
  have h := r3Lambda_exp_kernel_bound (c := 1/b) ha hab.le le_rfl rem
  have hdiv : 1/b*(b-a) = 1-a/b := by field_simp
  rw [hdiv] at h
  dsimp only [r3PrimeW]
  linarith only [h]

end OnePlusThree

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OnePlusThree

open MeasureTheory Set
open scoped Interval

noncomputable abbrev r3PrimeKernel (c x : ℝ) : ℝ := (1/Real.log x-c)/x
noncomputable abbrev r3PrimeKernelD (c x : ℝ) : ℝ := -(1/Real.log x-c+1/(Real.log x)^2)/x^2
noncomputable abbrev r3PrimeKernelDD (c x : ℝ) : ℝ :=
  (2*(1/Real.log x-c)+3/(Real.log x)^2+2/(Real.log x)^3)/x^3

theorem r3PrimeKernel_hasDeriv (c : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (r3PrimeKernel c) (r3PrimeKernelD c x) x := by
  have hx' : x ≠ 0 := by linarith
  have hlog := (Real.log_pos hx).ne'
  have d := (((hasDerivAt_const x (1:ℝ)).div (Real.hasDerivAt_log hx') hlog).sub_const c).div
    (hasDerivAt_id x) hx'
  convert d using 1
  · rfl
  · dsimp [r3PrimeKernelD]; field_simp; ring

theorem r3PrimeKernelD_hasDeriv (c : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (r3PrimeKernelD c) (r3PrimeKernelDD c x) x := by
  have hx' : x ≠ 0 := by linarith
  have hlog := (Real.log_pos hx).ne'
  have d₁ := ((hasDerivAt_const x (1:ℝ)).div (Real.hasDerivAt_log hx') hlog).sub_const c
  have d₂ := (hasDerivAt_const x (1:ℝ)).div ((Real.hasDerivAt_log hx').pow 2) (pow_ne_zero 2 hlog)
  have d := (d₁.add d₂).neg.div ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hx')
  convert d using 1
  · rfl
  · dsimp [r3PrimeKernelDD]; field_simp; ring

theorem r3PrimeKernel_signs {c x : ℝ} (hx : 1 < x) (hc : c ≤ 1/Real.log x) :
    0 ≤ r3PrimeKernel c x ∧ r3PrimeKernelD c x ≤ 0 ∧ 0 ≤ r3PrimeKernelDD c x := by
  have hx' : 0 < x := by linarith
  have hlog := Real.log_pos hx
  have h := sub_nonneg.mpr hc
  exact ⟨div_nonneg h hx'.le, div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (sq_nonneg _), by dsimp [r3PrimeKernelDD]; positivity⟩

theorem r3PrimeKernel_main {A B c : ℝ} (hA : 1 < A) (hAB : A ≤ B) :
    ∫ t in A..B, r3PrimeKernel c t =
      (Real.log (Real.log B)-c*Real.log B)-(Real.log (Real.log A)-c*Real.log A) := by
  let F := fun t : ℝ => Real.log (Real.log t)-c*Real.log t
  have hd : ∀ t ∈ [[A,B]], HasDerivAt F (r3PrimeKernel c t) t := by
    intro t ht
    rw [uIcc_of_le hAB] at ht
    have ht₁ := hA.trans_le ht.1
    have ht₀ : t ≠ 0 := by linarith
    have d := ((Real.hasDerivAt_log (Real.log_pos ht₁).ne').comp t (Real.hasDerivAt_log ht₀)).sub
      ((Real.hasDerivAt_log ht₀).const_mul c)
    convert d using 1
    · rfl
    · dsimp [r3PrimeKernel]; ring
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt hd
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [uIcc_of_le hAB] at ht
  exact (r3PrimeKernel_hasDeriv c (hA.trans_le ht.1)).continuousAt.continuousWithinAt

/-- Abel summation including a jump at the left endpoint. -/
theorem r3Lambda_closed_abel {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B)
    (K : ℝ → ℝ) (diff : ∀ t ∈ Icc A B, DifferentiableAt ℝ K t)
    (integ : IntegrableOn (deriv K) (Icc A B)) :
    ∑ n ∈ Finset.Icc ⌈A⌉₊ ⌊B⌋₊, K n * ArithmeticFunction.vonMangoldt n =
      K B * Chebyshev.psi B - K A * Chebyshev.psi ((⌈A⌉₊-1:ℕ):ℝ) -
        ∫ t in A..B, deriv K t * Chebyshev.psi t := by
  have hA₀ : 0 ≤ A := by linarith
  have hab := sum_mul_eq_sub_sub_integral_mul ArithmeticFunction.vonMangoldt hA₀ hAB diff integ
  simp_rw [← Chebyshev.psi_eq_sum_Icc] at hab
  rw [← intervalIntegral.integral_of_le hAB] at hab
  have hfloor := Nat.floor_le hA₀
  rcases eq_or_lt_of_le hfloor with h | h
  · let m := ⌊A⌋₊
    have hm : (m:ℝ) = A := h
    have hmn : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ (m:ℝ) by linarith)
    have hmB : m ≤ ⌊B⌋₊ := Nat.le_floor (hm.le.trans hAB)
    have hceil : ⌈A⌉₊ = m := by rw [← hm, Nat.ceil_natCast]
    have hψ : Chebyshev.psi A = Chebyshev.psi ((m-1:ℕ):ℝ) + ArithmeticFunction.vonMangoldt m := by
      rw [← hm, Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
        Nat.floor_natCast, show m = (m-1)+1 by omega]
      simp [Finset.sum_Icc_succ_top]
    rw [hceil, Finset.Icc_eq_cons_Ioc hmB, Finset.sum_cons]
    change _ + (∑ n ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, _) = _
    rw [hab, hm, hψ]
    ring
  · have hceil : ⌈A⌉₊ = ⌊A⌋₊+1 := by
      have he := Nat.ceil_le_floor_add_one A
      have hn : ⌊A⌋₊ < ⌈A⌉₊ := Nat.lt_ceil.mpr h
      omega
    rw [hceil, Finset.Icc_add_one_left_eq_Ioc, Nat.add_sub_cancel,
      ← Chebyshev.psi_eq_psi_coe_floor]
    exact hab

end OnePlusThree

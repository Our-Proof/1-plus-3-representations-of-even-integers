import OnePlusThree.R3PrimeMassDefs
import OnePlusThree.R3PrimeMassKernel
import OnePlusThree.R3PrimeMassSecant
import OnePlusThree.R3PrimeMassZeta
import OnePlusThree.RHSource

namespace OnePlusThree

open MeasureTheory Set Filter
open scoped Interval Topology

theorem r3RiemannPrime_critical (grh : PrimitiveDirichletGRH) (i : CyclotomicGMZero 1) :
    (cyclotomicGMOrdinate i).re = 1/2 := by
  obtain ⟨hd,hpos,hlt,hz,_⟩ := i.property
  apply zeta_strip_of_primitiveGRH grh hpos hlt
  simpa only [cyclotomicZetaProduct_one] using hz

theorem r3PsiRemainder_bound (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {x : ℝ} (hx : 16 ≤ x) : |r3PsiRemainder src.constant x| ≤ 0.051*x^(3/2:ℝ) := by
  let Z := ∑' i : CyclotomicGMZero 1, (x:ℂ)^(1+cyclotomicGMOrdinate i) /
    (cyclotomicGMOrdinate i * (cyclotomicGMOrdinate i+1))
  have hz : ‖Z‖ ≤ 0.05*x^(3/2:ℝ) :=
    r3Riemann_integrated_zero_bound src (r3RiemannPrime_critical grh) (by linarith)
  have ht := r3TrivialZero_bound hx
  have hR : r3PsiRemainder src.constant x = -Z.re - ∑' n : ℕ, r3TrivialZeroTerm x n := by
    rw [r3PsiRemainder,src.integrated x (by linarith)]
    dsimp [Z]
    ring
  rw [hR]
  have h := abs_sub_le (-Z.re) 0 (∑' n : ℕ, r3TrivialZeroTerm x n)
  simp only [sub_zero, zero_sub, abs_neg] at h
  linarith [Complex.abs_re_le_norm Z]

theorem r3PsiRemainder_continuous (C : ℝ) : Continuous (r3PsiRemainder C) := by
  have hi : Continuous (fun x : ℝ => ∫ t in (0:ℝ)..x, Chebyshev.psi t) :=
    intervalIntegral.continuous_primitive (fun _ _ => Chebyshev.psi_mono.intervalIntegrable) 0
  unfold r3PsiRemainder
  fun_prop

theorem r3PsiRemainder_deriv_right (C : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivWithinAt (r3PsiRemainder C) (Chebyshev.psi x-x+Real.log (2*Real.pi)) (Ioi x) x := by
  have he : ∀ᶠ t in 𝓝[>] x, Chebyshev.psi t = Chebyshev.psi x := by
    filter_upwards [Ioo_mem_nhdsGT (Nat.lt_floor_add_one x)] with t ht
    have h₁ : ⌊x⌋₊ ≤ ⌊t⌋₊ := Nat.floor_le_floor ht.1.le
    have h₂ : ⌊t⌋₊ < ⌊x⌋₊+1 := (Nat.floor_lt (hx.trans ht.1).le).mpr (by exact_mod_cast ht.2)
    rw [Chebyshev.psi_eq_psi_coe_floor t, Chebyshev.psi_eq_psi_coe_floor x,
      show ⌊t⌋₊ = ⌊x⌋₊ by omega]
  have hc : ContinuousWithinAt Chebyshev.psi (Ioi x) x :=
    tendsto_const_nhds.congr' (he.mono fun _ ht => ht.symm)
  have hi := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici x) (t := Ioi x)
    (a := (0:ℝ)) Chebyshev.psi_mono.intervalIntegrable
    Chebyshev.psi_mono.measurable.aestronglyMeasurable.stronglyMeasurableAtFilter hc
  have h₂ := (((hasDerivAt_id x).pow 2).div_const 2).hasDerivWithinAt (s := Ioi x)
  have h₃ := ((hasDerivAt_id x).mul_const (Real.log (2*Real.pi))).hasDerivWithinAt (s := Ioi x)
  convert (((hi.mono Ioi_subset_Ici_self).sub h₂).add h₃).sub_const C using 1
  · rfl
  · dsimp; ring

/-- Abel's identity written for the difference from the continuous main term. -/
theorem r3Lambda_centered_abel {A B c : ℝ} (hA : 1 < A) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Icc ⌈A⌉₊ ⌊B⌋₊, r3PrimeKernel c n * ArithmeticFunction.vonMangoldt n =
      (∫ t in A..B, r3PrimeKernel c t) +
      r3PrimeKernel c B*(Chebyshev.psi B-B+Real.log (2*Real.pi)) -
      r3PrimeKernel c A*(Chebyshev.psi ((⌈A⌉₊-1:ℕ):ℝ)-A+Real.log (2*Real.pi)) -
      ∫ t in A..B, r3PrimeKernelD c t*(Chebyshev.psi t-t+Real.log (2*Real.pi)) := by
  let d := Real.log (2*Real.pi)
  have hd : ∀ t ∈ [[A,B]], HasDerivAt (r3PrimeKernel c) (r3PrimeKernelD c t) t := by
    rw [uIcc_of_le hAB]
    exact fun _ ht => r3PrimeKernel_hasDeriv _ (hA.trans_le ht.1)
  have hK : ContinuousOn (r3PrimeKernel c) [[A,B]] :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hD : ContinuousOn (r3PrimeKernelD c) [[A,B]] := by
    rw [uIcc_of_le hAB]
    exact fun t ht => (r3PrimeKernelD_hasDeriv c (hA.trans_le ht.1)).continuousAt.continuousWithinAt
  have hder : EqOn (deriv (r3PrimeKernel c)) (r3PrimeKernelD c) [[A,B]] :=
    fun t ht => (hd t ht).deriv
  have hD' := hD.congr hder
  have abel := r3Lambda_closed_abel hA.le hAB (r3PrimeKernel c)
    (fun t ht => (hd t (by simpa only [uIcc_of_le hAB] using ht)).differentiableAt)
    (by rw [← uIcc_of_le hAB]; exact hD'.integrableOn_compact isCompact_uIcc)
  have ider : (∫ t in A..B, deriv (r3PrimeKernel c) t * Chebyshev.psi t) =
      ∫ t in A..B, r3PrimeKernelD c t * Chebyshev.psi t := by
    apply intervalIntegral.integral_congr
    exact fun t ht => congrArg (· * Chebyshev.psi t) (hder ht)
  rw [ider] at abel
  have hc : Continuous (fun t : ℝ => t-d) := continuous_id.sub continuous_const
  have hip := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun t : ℝ => t-d) (u' := fun _ => 1) (v := r3PrimeKernel c) (v' := r3PrimeKernelD c)
    hc.continuousOn hK (fun t _ => (hasDerivAt_id t).sub_const d)
    (fun t ht => hd t (by simpa only [uIcc] using mem_Icc_of_Ioo ht))
    intervalIntegrable_const hD.intervalIntegrable
  simp only [one_mul] at hip
  have hpsi : IntervalIntegrable (fun t : ℝ => Chebyshev.psi t-(t-d)) volume A B :=
    Chebyshev.psi_mono.intervalIntegrable.sub (hc.intervalIntegrable A B)
  have hi : (∫ t in A..B, r3PrimeKernelD c t*Chebyshev.psi t) =
      (∫ t in A..B, r3PrimeKernelD c t*(Chebyshev.psi t-t+Real.log (2*Real.pi))) +
      ∫ t in A..B, (t-d)*r3PrimeKernelD c t := by
    have hr (t : ℝ) : Chebyshev.psi t-t+Real.log (2*Real.pi) = Chebyshev.psi t-(t-d) := by
      dsimp [d]; ring
    simp_rw [hr]
    rw [← intervalIntegral.integral_add (hpsi.continuousOn_mul hD)
      ((hc.intervalIntegrable _ _).mul_continuousOn hD)]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [abel,hi,hip]
  dsimp [d]
  ring

/-- The positive von Mangoldt terms dominate every prime subset and preserve
either convention at both endpoints. -/
theorem r3Primes_le_closed_lambda {a b c : ℝ} (ha : Real.log 40 ≤ a) (_hab : a < b)
    (hc : c ≤ 1/b) (s : Finset ℕ) (hs : s ⊆ r3PrimeBin a b) :
    (∑ p ∈ s, (1-c*Real.log (p:ℝ))/(p:ℝ)) ≤
      ∑ n ∈ Finset.Icc ⌈Real.exp a⌉₊ ⌊Real.exp b⌋₊,
        r3PrimeKernel c n * ArithmeticFunction.vonMangoldt n := by
  have h40 : 40 ≤ Real.exp a := (Real.log_le_iff_le_exp (by norm_num)).mp ha
  have hsub : s ⊆ Finset.Icc ⌈Real.exp a⌉₊ ⌊Real.exp b⌋₊ := by
    intro p hp
    obtain ⟨_,hpA,hpB⟩ := mem_r3PrimeBin.mp (hs hp)
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hpA,Nat.le_floor hpB⟩
  calc
    _ = ∑ n ∈ s, r3PrimeKernel c n * ArithmeticFunction.vonMangoldt n := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hprime,hpA,_⟩ := mem_r3PrimeBin.mp (hs hp)
      have hp' : (1:ℝ) < p := by linarith
      rw [ArithmeticFunction.vonMangoldt_apply_prime hprime,r3PrimeKernel]
      field_simp [(Real.log_pos hp').ne',(by linarith : (p:ℝ) ≠ 0)]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
      have hnA := Nat.ceil_le.mp h₁
      have hnB : (n:ℝ) ≤ Real.exp b := (Nat.cast_le.mpr h₂).trans (Nat.floor_le (Real.exp_pos _).le)
      have hn₁ : (1:ℝ) < n := by linarith
      have hlog := (Real.log_le_iff_le_exp (by linarith : 0 < (n:ℝ))).mpr hnB
      exact mul_nonneg (r3PrimeKernel_signs hn₁
        (hc.trans (one_div_le_one_div_of_le (Real.log_pos hn₁) hlog))).1
        ArithmeticFunction.vonMangoldt_nonneg

end OnePlusThree

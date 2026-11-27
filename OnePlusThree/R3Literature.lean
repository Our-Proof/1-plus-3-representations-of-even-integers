import OnePlusThree.R3ZeroProgression
import OnePlusThree.R3RiemannRemainder
import OnePlusThree.R3PrimeMassXi

namespace OnePlusThree

/-- The rational first pole follows from the values of zeta and its derivative at zero. -/
theorem r3RiemannPole_zero : gmRiemannPole 0 = (Real.log (2*Real.pi) : ℂ) := by
  rw [gmRiemannPole, deriv_riemannZeta_zero, riemannZeta_zero,
    Complex.ofReal_log (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  push_cast
  ring

/-- The formulas cited for the cyclotomic fields and for the rational field.
The same real-variable explicit formula supplies degree one in both applications. -/
structure R3Literature : Prop where
  riemannFirst : gmRiemannPole 0 = gmRiemannPole 2 -
    2*(∑' i : CyclotomicGMZero 1, 1/(cyclotomicGMOrdinate i*(2-cyclotomicGMOrdinate i)))+5/2
  riemannSecond : gmRiemannPole (-1) = -gmRiemannPole 2 +
    ((Real.log (2*Real.pi)+Real.eulerMascheroniConstant-1 : ℝ) : ℂ)
  riemannIntegrated : ∀ x : ℝ, 1 < x →
    ((∫ t in (0:ℝ)..x, Chebyshev.psi t : ℝ) : ℂ) =
    ((x^2/2 : ℝ) : ℂ) -
      (∑' i : CyclotomicGMZero 1, (x:ℂ)^(cyclotomicGMOrdinate i+1) /
        (cyclotomicGMOrdinate i*(cyclotomicGMOrdinate i+1))) -
      (x:ℂ)*gmRiemannPole 0 + gmRiemannPole (-1) + (gmRiemannRemainder x : ℂ)
  riemannHadamard : ∃ B : ℝ,
    HasSum (fun i : CyclotomicGMZero 1 => ((cyclotomicGMOrdinate i)⁻¹).re) (-B) ∧
    HasSum (fun i : CyclotomicGMZero 1 =>
      (((1-cyclotomicGMOrdinate i)⁻¹)+(cyclotomicGMOrdinate i)⁻¹).re)
      ((logDeriv r3PrimeXi 1).re-B)
  cyclotomicClass : ∀ N d : ℕ, [NeZero d] → Odd d → 1 < d → 1 < N → d.Coprime N →
    Nonempty (GMCyclotomicClassSource N d)
  euler : ∀ d : ℕ, [NeZero d] → Odd d → ∃ Λ : ℕ → ℝ, (∀ k, 0 ≤ Λ k) ∧
    ∀ s : ℝ, 1 < s → HasSum (fun k => Λ k / ((k : ℝ)+1)^s)
      (-(deriv (cyclotomicZetaProduct d) (s : ℂ) / cyclotomicZetaProduct d (s : ℂ)).re)
  gmCompleted : ∀ d : ℕ, [NeZero d] → Odd d →
    ∃ r₁ r₂ : ℕ, r₁+2*r₂=d.totient ∧ ∀ s : ℝ, 1 < s →
    HasSum (fun i : CyclotomicGMZero d => ((2 : ℂ)/((s:ℂ)-cyclotomicGMOrdinate i)).re)
      (2*(deriv (cyclotomicZetaProduct d) (s : ℂ)/cyclotomicZetaProduct d (s : ℂ)).re +
        (Real.log (cyclotomicAbsDiscriminant d : ℝ) - (d.totient:ℝ)*Real.log Real.pi) +
        (2/s+2/(s-1)) + ((r₁:ℝ)+r₂)*(deriv Real.Gamma (s/2)/Real.Gamma (s/2)) +
        (r₂:ℝ)*(deriv Real.Gamma ((s+1)/2)/Real.Gamma ((s+1)/2)))

theorem R3Literature.toCyclotomic (src : R3Literature) : R3CyclotomicLiterature := by
  refine ⟨⟨src.riemannFirst,src.riemannSecond,?_⟩,src.cyclotomicClass,?_⟩
  · intro N hN
    rw [r3GMChebyshev_one]
    exact src.riemannIntegrated N (by exact_mod_cast hN)
  · intro d hd ho
    refine ⟨src.euler d ho,?_⟩
    intro critical
    obtain ⟨r₁,r₂,hdegree,hgm⟩ := src.gmCompleted d ho
    have hn : (r₁:ℝ)+2*(r₂:ℝ)=(d.totient:ℝ) := by exact_mod_cast hdegree
    have hr₁ : (0:ℝ) ≤ r₁ := Nat.cast_nonneg _
    have hr₂ : (0:ℝ) ≤ r₂ := Nat.cast_nonneg _
    refine ⟨r₂, hr₂, by linarith, ?_⟩
    intro s hs
    convert hgm s hs using 1
    · funext i
      simp only [r3PoissonKernel, Complex.div_re, Complex.sub_re, Complex.ofReal_re,
        Complex.sub_im, Complex.ofReal_im, Complex.normSq_apply, critical, zero_sub,
        show (2:ℂ).re=2 by norm_num, show (2:ℂ).im=0 by norm_num, zero_mul]
      ring
    · rw [show (d.totient:ℝ)-(r₂:ℝ)=(r₁:ℝ)+r₂ by linarith only [hn]]

noncomputable def R3Literature.toRiemannPrime (src : R3Literature) : R3RiemannPrimeSource where
  constant := (gmRiemannPole (-1)).re
  integrated x hx := by
    have h := congrArg Complex.re (src.riemannIntegrated x hx)
    simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero, r3RiemannPole_zero] at h
    have hzero : gmRiemannRemainder x = -(∑' n, r3TrivialZeroTerm x n) := by
      rw [(r3RiemannRemainder_series hx).tsum_eq, neg_neg]
    rw [hzero] at h
    have he (i : CyclotomicGMZero 1) : (1:ℂ)+cyclotomicGMOrdinate i=cyclotomicGMOrdinate i+1 :=
      add_comm _ _
    simp_rw [he]
    linarith only [h]
  logarithmicDerivative := by
    obtain ⟨B,hB,hξ⟩ := src.riemannHadamard
    have h := hξ.sub hB
    simp only [Complex.add_re, add_sub_cancel_right, sub_neg_eq_add, sub_add_cancel] at h
    rw [r3PrimeXi_logDerivative] at h
    exact h

end OnePlusThree

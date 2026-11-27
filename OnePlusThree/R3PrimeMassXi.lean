import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic

namespace OnePlusThree

/-- The local formula for the Riemann xi function near one, with its zeta factor regularized. -/
noncomputable def r3PrimeXi (s : ℂ) : ℂ :=
  s * riemannZeta₁ s * Complex.exp ((-(Real.log Real.pi : ℂ)/2) * s) *
    Complex.Gamma (s/2) * (1/2)

/-- The value of the completed logarithmic derivative at one follows from
the Laurent expansion of zeta and the half-argument derivative of gamma. -/
theorem r3PrimeXi_logDerivative :
    (logDeriv r3PrimeXi 1).re =
      1 + Real.eulerMascheroniConstant/2 - Real.log (4*Real.pi)/2 := by
  let e := fun s : ℂ => Complex.exp ((-(Real.log Real.pi : ℂ)/2)*s)
  let g := fun s : ℂ => Complex.Gamma (s/2)
  have de : DifferentiableAt ℂ e 1 := by dsimp [e]; fun_prop
  have dg : DifferentiableAt ℂ g 1 :=
    Complex.hasDerivAt_Gamma_one_half.differentiableAt.comp 1
      ((hasDerivAt_id (1:ℂ)).div_const 2).differentiableAt
  have he : e 1 ≠ 0 := Complex.exp_ne_zero _
  have hg : g 1 ≠ 0 := by
    dsimp [g]
    apply Complex.Gamma_ne_zero
    intro n hn
    have hr := congrArg Complex.re hn
    norm_num at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hz : riemannZeta₁ 1 ≠ 0 := by simp
  have hde : logDeriv e 1 = -(Real.log Real.pi : ℂ)/2 := by
    change logDeriv (Complex.exp ∘ fun s : ℂ => (-(Real.log Real.pi : ℂ)/2)*s) 1 = _
    rw [logDeriv_comp (by fun_prop) (by fun_prop),Complex.logDeriv_exp,deriv_const_mul_id]
    simp
  have hdg : logDeriv g 1 = (-2*Complex.log 2-Real.eulerMascheroniConstant)/2 := by
    change logDeriv (Complex.Gamma ∘ fun s : ℂ => s/2) 1 = _
    rw [logDeriv_comp (g := fun s : ℂ => s/2) (x := 1)
      Complex.hasDerivAt_Gamma_one_half.differentiableAt (by fun_prop),
      ← Complex.digamma_def,Complex.digamma_one_half,deriv_div_const]
    simp
    ring
  have hZ : logDeriv riemannZeta₁ 1 = Real.eulerMascheroniConstant := by
    simp [logDeriv_apply]
  have h₁ : (1:ℂ)*riemannZeta₁ 1 ≠ 0 := by simp
  have d₁ : DifferentiableAt ℂ (fun s : ℂ => s*riemannZeta₁ s) 1 := by fun_prop
  change (logDeriv (fun s : ℂ => (s*riemannZeta₁ s*e s*g s)*(1/2)) 1).re = _
  rw [logDeriv_mul_const 1 _ (by norm_num)]
  change (logDeriv (((id*riemannZeta₁)*e)*g) 1).re = _
  rw [logDeriv_mul (f := (id*riemannZeta₁)*e) (g := g) 1 (mul_ne_zero h₁ he) hg
        (d₁.mul de) dg,
      logDeriv_mul (f := id*riemannZeta₁) (g := e) 1 h₁ he d₁ de,
      logDeriv_mul (f := id) (g := riemannZeta₁) 1 one_ne_zero hz
        differentiableAt_id (differentiable_riemannZeta₁ 1),
      logDeriv_id,hZ,hde,hdg]
  have hlog₂ : Complex.log 2 = (Real.log 2 : ℂ) := by
    simpa only [Complex.ofReal_ofNat] using (Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)).symm
  rw [hlog₂]
  norm_num only [div_one, ← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul,← Complex.ofReal_add,← Complex.ofReal_sub,← Complex.ofReal_div,
    Complex.ofReal_re]
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne', show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  norm_num
  rw [hlog₂,Complex.ofReal_re]
  ring

end OnePlusThree

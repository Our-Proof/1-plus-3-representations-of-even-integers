module

public import OnePlusThree.CyclotomicSource
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

public section
namespace OnePlusThree

@[expose] noncomputable def r3PoissonKernel (a t : ℝ) := 2*a/(a^2+t^2)

/-- Euler's logarithmic derivative series and GM (3.11) for real s>1.
The second identity is the completed-zeta formula under RH; both sums
are ordinary absolutely convergent sums. -/
structure R3CompletedZetaSource {ι : Type*} (Z : ℂ → ℂ) (ρ : ι → ℂ)
    (degree logDisc : ℝ) : Prop where
  euler : ∃ Λ : ℕ → ℝ, (∀ k, 0 ≤ Λ k) ∧ ∀ s : ℝ, 1 < s →
    HasSum (fun k => Λ k / ((k : ℝ)+1)^s) (-(deriv Z (s : ℂ) / Z (s : ℂ)).re)
  completed : (∀ i, (ρ i).re = 1/2) → ∃ r₂ : ℝ, 0 ≤ r₂ ∧ r₂ ≤ degree ∧
    ∀ s : ℝ, 1 < s → HasSum (fun i => r3PoissonKernel (s-1/2) (ρ i).im)
      (2*(deriv Z (s : ℂ)/Z (s : ℂ)).re + (logDisc-degree*Real.log Real.pi) +
        (2/s+2/(s-1)) + (degree-r₂)*(deriv Real.Gamma (s/2)/Real.Gamma (s/2)) +
        r₂*(deriv Real.Gamma ((s+1)/2)/Real.Gamma ((s+1)/2)))

theorem r3_digamma_le_log {u : ℝ} (hu : 0 < u) :
    deriv Real.Gamma u / Real.Gamma u ≤ Real.log u := by
  have hG := Real.differentiableAt_Gamma (s := u) (fun m => by
    have := Nat.cast_nonneg (α := ℝ) m
    linarith)
  have hder := hG.hasDerivAt.log (Real.Gamma_pos_of_pos hu).ne'
  have hc := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt
    (show u ∈ Set.Ioi (0 : ℝ) from hu) (show u+1 ∈ Set.Ioi (0 : ℝ) by simpa using (by linarith : 0 < u+1))
    (by linarith : u < u+1) hder
  simpa [slope_def_field, Real.Gamma_add_one hu.ne',
    Real.log_mul hu.ne' (Real.Gamma_pos_of_pos hu).ne'] using hc

theorem R3CompletedZetaSource.kernel_bound {ι : Type*} {Z : ℂ → ℂ} {ρ : ι → ℂ}
    {degree logDisc : ℝ} (src : R3CompletedZetaSource Z ρ degree logDisc)
    (hc : ∀ i, (ρ i).re = 1/2) {s : ℝ} (hs : 1 < s) (hs' : s ≤ 2) :
    ∃ v : ℝ, HasSum (fun i => r3PoissonKernel (s-1/2) (ρ i).im) v ∧
      v ≤ logDisc-degree/2+2/s+2/(s-1) := by
  obtain ⟨Λ,hΛ,hD⟩ := src.euler
  have hsign := (hD s hs).nonneg (fun k => div_nonneg (hΛ k)
    (Real.rpow_nonneg (by positivity) _))
  obtain ⟨r₂,hr₂,hr₂',hK⟩ := src.completed hc
  refine ⟨_, hK s hs, ?_⟩
  have hlog : Real.log (3/2) + 1/2 ≤ Real.log Real.pi := by
    have h := Real.log_le_log (by norm_num : 0 < (3/2 : ℝ)*2)
      (show (3/2 : ℝ)*2 ≤ Real.pi by linarith [Real.pi_gt_three])
    rw [Real.log_mul (by norm_num) (by norm_num)] at h
    linarith [Real.log_two_gt_d9]
  have h₁ := (r3_digamma_le_log (u := s/2) (by linarith)).trans
    (Real.log_le_log (by linarith) (by linarith : s/2 ≤ 3/2))
  have h₂ := (r3_digamma_le_log (u := (s+1)/2) (by linarith)).trans
    (Real.log_le_log (by linarith) (by linarith : (s+1)/2 ≤ 3/2))
  linarith only [hsign, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr₂'),
    mul_le_mul_of_nonneg_left h₂ hr₂, mul_le_mul_of_nonneg_left hlog (hr₂.trans hr₂')]

/-- Closed finite form of the eight equally spaced Poisson sample points.
T₄²−(x²−1)U₃²=1 gives the one-sided error. -/
theorem r3_eight_angle_weight {x a : ℝ} (hx : 1 < x) (ha : a^2 = 1/2) (ha₀ : 0 ≤ a) :
    1 / Real.sqrt (x^2-1) ≤
      (1/(x-1) + 2/(x-a) + 2/x + 2/(x+a) + 1/(x+1))/8 := by
  have ha₁ : a < 1 := by nlinarith
  have hx₀ : 0 < x := by linarith
  have hrad : 0 < x^2-1 := by nlinarith [sq_nonneg (x-1)]
  have hT : 0 < 8*x^4-8*x^2+1 := by nlinarith [mul_pos (sq_pos_of_pos hx₀) hrad]
  have hU : 0 < 4*x*(2*x^2-1) := mul_pos (by positivity) (by linarith)
  have hs := Real.sq_sqrt hrad.le
  have hsq : (8*x^4-8*x^2+1)^2 - (Real.sqrt (x^2-1)*(4*x*(2*x^2-1)))^2 = 1 := by
    rw [mul_pow, hs]; ring
  have hcomp : Real.sqrt (x^2-1)*(4*x*(2*x^2-1)) ≤ 8*x^4-8*x^2+1 :=
    (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hU.le) hT.le).mp (by linarith only [hsq])
  have hmean :
      (1/(x-1)+2/(x-a)+2/x+2/(x+a)+1/(x+1))/8 =
      (8*x^4-8*x^2+1)/((x^2-1)*(4*x*(2*x^2-1))) := by
    apply (eq_div_iff (mul_ne_zero hrad.ne' hU.ne')).mpr
    field_simp [show x-1 ≠ 0 by linarith, show x-a ≠ 0 by linarith,
      show x+a ≠ 0 by linarith, show x+1 ≠ 0 by linarith, hx₀.ne', hrad.ne', hU.ne',
      show 2*x^2-1 ≠ 0 by linarith]
    ring_nf
    rw [ha]
    ring
  rw [hmean, div_le_div_iff₀ (Real.sqrt_pos.mpr hrad) (mul_pos hrad hU), one_mul]
  have hmul := mul_le_mul_of_nonneg_left hcomp (Real.sqrt_nonneg (x^2-1))
  rw [← mul_assoc, ← sq, hs, mul_comm (Real.sqrt (x^2-1))] at hmul
  exact hmul

theorem r3_norm_weight {z : ℂ} (hz : z.re = 1/2) :
    1 / ‖z*(z+1)‖ = 1 / Real.sqrt ((z.im^2+5/4)^2-1) := by
  rw [norm_mul, Complex.norm_def, Complex.norm_def, ← Real.sqrt_mul (Complex.normSq_nonneg z)]
  congr 2
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    add_zero, hz]
  ring

end OnePlusThree

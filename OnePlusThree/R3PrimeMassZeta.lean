import OnePlusThree.CyclotomicSource
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace OnePlusThree

/-- The trivial zeros are indexed by k=n+1, starting at -2. -/
noncomputable def r3TrivialZeroTerm (x : ℝ) (n : ℕ) : ℝ :=
  (x⁻¹ * (x⁻¹^2)^n) / (2*((n:ℝ)+1)*(2*((n:ℝ)+1)-1))

/-- The two classical identities for the actual zeros of the Riemann zeta
function, with their analytic multiplicities. The second is the real part
of the logarithmic derivative of the completed zeta function at one. -/
structure R3RiemannPrimeSource where
  constant : ℝ
  integrated : ∀ x : ℝ, 1 < x →
    (∫ t in (0:ℝ)..x, Chebyshev.psi t) =
      x^2/2 - x*Real.log (2*Real.pi) + constant -
        (∑' i : CyclotomicGMZero 1, (x:ℂ)^(1+cyclotomicGMOrdinate i) /
          (cyclotomicGMOrdinate i * (cyclotomicGMOrdinate i+1))).re -
        ∑' n : ℕ, r3TrivialZeroTerm x n
  logarithmicDerivative : HasSum (fun i : CyclotomicGMZero 1 => ((1-cyclotomicGMOrdinate i)⁻¹).re)
    (1 + Real.eulerMascheroniConstant/2 - Real.log (4*Real.pi)/2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem r3Riemann_zero_constant : 2 + Real.eulerMascheroniConstant - Real.log (4*Real.pi) < 0.05 := by
  have hg := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
  have hh : harmonic 256 < (6125/1000:ℚ) := by decide +kernel
  have hh' := (Rat.cast_lt (K := ℝ)).mpr hh
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at hh'
  simp only [Real.eulerMascheroniSeq', OfNat.ofNat_ne_zero, ↓reduceIte] at hg
  norm_num only [Nat.cast_ofNat] at hg
  rw [show (256:ℝ) = 2^8 by norm_num, Real.log_pow] at hg
  norm_num only [Nat.cast_ofNat] at hg
  have hγ : Real.eulerMascheroniConstant < 0.58 := by linarith [Real.log_two_gt_d9]
  have he : Real.exp (2.53:ℝ) < 12.56 := by
    apply lt_of_pow_lt_pow_left₀ 100 (by norm_num)
    rw [← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 253
    rw [← Real.exp_nat_mul] at h
    norm_num only [Nat.cast_ofNat, mul_one] at h
    exact h.trans_lt (by norm_num)
  have hlog : 2.53 < Real.log (4*Real.pi) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr (he.trans (by linarith [Real.pi_gt_d4]))
  linarith

theorem r3Riemann_zero_mass (src : R3RiemannPrimeSource)
    (rh : ∀ i : CyclotomicGMZero 1, (cyclotomicGMOrdinate i).re = 1/2) :
    HasSum (fun i : CyclotomicGMZero 1 => 1/‖cyclotomicGMOrdinate i‖^2)
      (2+Real.eulerMascheroniConstant-Real.log (4*Real.pi)) := by
  convert src.logarithmicDerivative.mul_left 2 using 1
  · funext i
    rw [Complex.inv_re, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, rh]
    ring
  · ring

theorem r3Riemann_integrated_zero_bound (src : R3RiemannPrimeSource)
    (rh : ∀ i : CyclotomicGMZero 1, (cyclotomicGMOrdinate i).re = 1/2)
    {x : ℝ} (hx : 0 < x) :
    ‖∑' i : CyclotomicGMZero 1, (x:ℂ)^(1+cyclotomicGMOrdinate i) /
      (cyclotomicGMOrdinate i * (cyclotomicGMOrdinate i+1))‖ ≤ 0.05*x^(3/2:ℝ) := by
  have hm := (r3Riemann_zero_mass src rh).mul_left (x^(3/2:ℝ))
  have hterm (i : CyclotomicGMZero 1) :
      ‖(x:ℂ)^(1+cyclotomicGMOrdinate i)/(cyclotomicGMOrdinate i*(cyclotomicGMOrdinate i+1))‖ ≤
      x^(3/2:ℝ) * (1/‖cyclotomicGMOrdinate i‖^2) := by
    let z := cyclotomicGMOrdinate i
    have hz : z.re = 1/2 := rh i
    have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr fun h => by rw [h] at hz; norm_num at hz
    have hnorm' : ‖z‖ ≤ ‖z+1‖ := by
      apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.one_re,
        Complex.add_im, Complex.one_im, add_zero, hz]
      linarith
    change ‖(x:ℂ)^(1+z)/(z*(z+1))‖ ≤ _
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.add_re, Complex.one_re,
      hz, show (1:ℝ)+1/2 = 3/2 by norm_num, norm_mul]
    change x^(3/2:ℝ)/(‖z‖*‖z+1‖) ≤ x^(3/2:ℝ)*(1/‖z‖^2)
    rw [← div_eq_mul_one_div, pow_two]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _)
      (mul_pos hnorm hnorm) (mul_le_mul_of_nonneg_left hnorm' hnorm.le)
  have hsum := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hterm hm.summable
  calc
    _ ≤ _ := norm_tsum_le_tsum_norm hsum
    _ ≤ _ := hsum.tsum_le_tsum hterm hm.summable
    _ = _ := hm.tsum_eq
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right r3Riemann_zero_constant.le (Real.rpow_nonneg hx.le _)

theorem r3TrivialZero_bound {x : ℝ} (hx : 16 ≤ x) :
    |∑' n : ℕ, r3TrivialZeroTerm x n| ≤ 0.001*x^(3/2:ℝ) := by
  have hx' : 0 < x := by linarith
  have hxi : x⁻¹ ≤ 1/16 := by simpa only [one_div] using
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<16) hx)
  have hpow : x⁻¹^2 ≤ 1/256 := (pow_le_pow_left₀ (inv_nonneg.mpr hx'.le) hxi 2).trans (by norm_num)
  have hpos (n : ℕ) : 0 ≤ r3TrivialZeroTerm x n := by
    unfold r3TrivialZeroTerm
    apply div_nonneg (by positivity)
    have hn := Nat.cast_nonneg (α:=ℝ) n
    exact mul_nonneg (by positivity) (by linarith)
  have hterm (n : ℕ) : r3TrivialZeroTerm x n ≤ (1/32:ℝ)*(1/256:ℝ)^n := by
    unfold r3TrivialZeroTerm
    have hn := Nat.cast_nonneg (α:=ℝ) n
    have hden : 2 ≤ 2*((n:ℝ)+1)*(2*((n:ℝ)+1)-1) := by nlinarith [sq_nonneg (n:ℝ)]
    calc
      _ ≤ ((1/16)*(1/256:ℝ)^n)/2 := div_le_div₀ (by positivity)
        (mul_le_mul hxi (pow_le_pow_left₀ (sq_nonneg _) hpow n) (by positivity) (by norm_num))
        (by norm_num) hden
      _ = _ := by ring
  have hm := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/256) (by norm_num)).mul_left (1/32)
  rw [abs_of_nonneg (tsum_nonneg hpos)]
  have h := ((Summable.of_nonneg_of_le hpos hterm hm.summable).tsum_le_tsum hterm hm.summable).trans_eq hm.tsum_eq
  have hroot : 2 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx'.le).mpr (by linarith)
  have hp : x^(3/2:ℝ) = x*Real.sqrt x := by
    rw [show (3/2:ℝ) = 1+(1/2:ℝ) by norm_num, Real.rpow_add hx', Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hp]
  norm_num at h
  nlinarith [mul_le_mul_of_nonneg_left hroot hx'.le]

end OnePlusThree

import OnePlusThree.PrimeBins
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory
open scoped BigOperators Interval
namespace OnePlusThree

theorem r3_primesThroughReal_eq {x : ℝ} (hx : 0 ≤ x) :
    primesThroughReal x = Nat.primesLE ⌊x⌋₊ := by
  ext p
  rw [mem_primesThroughReal, Nat.mem_primesLE, Nat.le_floor_iff hx]

theorem r3_prime_count_trivial {x : ℝ} (hx : 0 ≤ x) :
    ((primesThroughReal x).card : ℝ) ≤ x := by
  apply le_trans _ (Nat.floor_le hx)
  apply Nat.cast_le.mpr
  have hsub : primesThroughReal x ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro p hp
    obtain ⟨hle,hprime⟩ := mem_primesThroughReal.mp hp
    exact Finset.mem_Icc.mpr ⟨hprime.one_lt.le, (Nat.le_floor_iff hx).mpr hle⟩
  simpa using Finset.card_le_card hsub

theorem r3_theta_upper_of_secants
    (bound : ∀ x : ℝ, 40 ≤ x →
      |Chebyshev.psi x-x+Real.log (2*Real.pi)| ≤ x^(3/4:ℝ)/2)
    {x : ℝ} (hx : 40 ≤ x) : Chebyshev.theta x ≤ 1.2*x := by
  have hx₀ : 0 ≤ x := by linarith
  have he : (x^(1/4:ℝ))^4 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx₀]
    norm_num
  have hroot : (2.5:ℝ) ≤ x^(1/4:ℝ) := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (Real.rpow_nonneg hx₀ _) (n := 4) (by decide)
    nlinarith
  have hmul : x^(3/4:ℝ) * x^(1/4:ℝ) = x := by
    rw [← Real.rpow_add (by linarith : 0 < x)]
    norm_num
  have h₁ := (abs_le.mp (bound x hx)).2
  have hc : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hh := mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg hx₀ (3/4))
  linarith [Chebyshev.theta_le_psi x]

private theorem r3_exp_four : (40:ℝ) ≤ Real.exp 4 := by
  have h : (2.6:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.6) h 4
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp
  linarith

theorem r3_pi_exp_bound (theta : ∀ x : ℝ, 40 ≤ x → Chebyshev.theta x ≤ 1.2*x)
    {u : ℝ} (hu : 8 ≤ u) :
    ((primesThroughReal (Real.exp u)).card : ℝ) ≤ 2*Real.exp u/u := by
  let x := Real.exp u
  let y := Real.exp (u/2)
  have hx : 0 < x := Real.exp_pos _
  have hy : 0 < y := Real.exp_pos _
  have hu₀ : 0 < u := by linarith
  have hy₄₀ : 40 ≤ y := r3_exp_four.trans (Real.exp_le_exp.mpr (by linarith))
  have hy₂ : 2 ≤ y := by linarith
  have hyx : y ≤ x := Real.exp_le_exp.mpr (by linarith)
  have hlogx : Real.log x = u := Real.log_exp _
  have hlogy : Real.log y = u/2 := Real.log_exp _
  have hyu : 5*u ≤ y := by
    dsimp [y]
    calc
      _ ≤ 40 * ((u/2-4)+1) := by linarith
      _ ≤ Real.exp 4 * Real.exp (u/2-4) := mul_le_mul r3_exp_four
        (Real.add_one_le_exp _) (by linarith) (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add]; congr 1; ring
  have hy₂x : y*y = x := by dsimp [x,y]; rw [← Real.exp_add]; congr 1; ring
  have hI {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ x) :
      IntervalIntegrable (fun t => Chebyshev.theta t/(t*Real.log t^2)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    apply (Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
    intro t ht
    exact ⟨ha.trans ht.1.le, ht.2.trans hb⟩
  have add := intervalIntegral.integral_add_adjacent_intervals
    (hI (by norm_num : (2:ℝ) ≤ 2) hy₂ hyx) (hI hy₂ hyx le_rfl)
  have part : (∫ t in y..x, Chebyshev.theta t/(t*Real.log t^2)) ≤
      (x-y)*(4.8/u^2) := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on hyx (hI hy₂ hyx le_rfl) intervalIntegrable_const
    intro t ht
    have ht₀ : 0 < t := hy.trans_le ht.1
    have htlog : u/2 ≤ Real.log t := hlogy ▸ Real.log_le_log hy ht.1
    have hlog : 0 < Real.log t := by linarith
    calc
      _ ≤ 1.2*t/(t*Real.log t^2) :=
        div_le_div_of_nonneg_right (theta t (hy₄₀.trans ht.1)) (by positivity)
      _ = 1.2/Real.log t^2 := by field_simp
      _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr htlog) (show 0 ≤ Real.log t+u/2 by linarith)])
  have px := Chebyshev.primeCounting_eq_theta_div_log_add_integral (hy₂.trans hyx)
  have py := Chebyshev.primeCounting_eq_theta_div_log_add_integral hy₂
  have py₀ := r3_prime_count_trivial hy.le
  rw [r3_primesThroughReal_eq hy.le, Nat.primesLE_card_eq_primeCounting] at py₀
  have θy : 0 ≤ Chebyshev.theta y / Real.log y := div_nonneg (Chebyshev.theta_nonneg _)
    (Real.log_nonneg (by linarith))
  have θx := div_le_div_of_nonneg_right (theta x (hy₄₀.trans hyx)) hu₀.le
  rw [hlogx] at px
  change ((primesThroughReal x).card : ℝ) ≤ 2*x/u
  rw [r3_primesThroughReal_eq hx.le, Nat.primesLE_card_eq_primeCounting]
  have bound : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ y + 1.2*x/u + 4.8*x/u^2 := by
    have hpart := part.trans (show (x-y)*(4.8/u^2) ≤ 4.8*x/u^2 from
      calc
        _ ≤ x*(4.8/u^2) := mul_le_mul_of_nonneg_right (sub_le_self x hy.le) (by positivity)
        _ = _ := by ring)
    linarith only [px,py,py₀,θy,θx,add,hpart]
  apply bound.trans
  have hys : y*u ≤ x/5 := by nlinarith only [mul_le_mul_of_nonneg_left hyu hy.le,hy₂x]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hys hu₀.le,
    mul_nonneg (sub_nonneg.mpr hu) hx.le]

end OnePlusThree

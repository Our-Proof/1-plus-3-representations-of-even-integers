module

public import OnePlusThree.ProgressionAssembly
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

public section

open MeasureTheory
open scoped BigOperators Interval

namespace OnePlusThree

/-- The rational-ideal sum in Grenié–Molteni (1.2) on the integration
interval, with finitely many nonzero summands for every real endpoint. -/
@[expose] noncomputable def gmChebyshev (theta : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (⌊x⌋₊ + 1), theta k * ArithmeticFunction.vonMangoldt k

private theorem gm_tsum_succ_of_zero {a : ℕ → ℝ} (ha : a 0 = 0) :
    (∑' k, a k) = ∑' k, a (k + 1) := by
  rw [← tsum_pnat_eq_tsum_of_eq_zero ha, tsum_pnat_eq_tsum_succ]

private theorem gm_tsum_from_two (theta : ℕ → ℝ) :
    (∑' k : ℕ, theta k * ArithmeticFunction.vonMangoldt k / (k : ℝ)^2) =
      ∑' k : ℕ, theta (k+2) * ArithmeticFunction.vonMangoldt (k+2) / ((k : ℝ)+2)^2 := by
  let a (k : ℕ) := theta k * ArithmeticFunction.vonMangoldt k / (k : ℝ)^2
  have h₀ : a 0 = 0 := by simp [a]
  have h₁ : (fun k => a (k+1)) 0 = 0 := by simp [a]
  exact (gm_tsum_succ_of_zero h₀).trans ((gm_tsum_succ_of_zero h₁).trans
    (tsum_congr fun k => by simp [a, Nat.cast_add, add_assoc]))

/-- Mathlib's logarithmic derivative identity at 2, with the ordinary
von Mangoldt series written as a complex scalar. -/
theorem gm_neg_zeta_log_derivative_two :
    (↑(∑' k : ℕ, ArithmeticFunction.vonMangoldt k / (k : ℝ)^2) : ℂ) =
      - deriv riemannZeta 2 / riemannZeta 2 := by
  have hseries := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (s := (2 : ℂ)) (by norm_num)
  rw [← hseries, LSeries, Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  rw [LSeries.term_of_ne_zero' (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_two]
  simp

/-- The exact Riemann zeta logarithmic derivative in GM Lemma 3.4,
obtained from mathlib's absolutely convergent von Mangoldt L-series at 2. -/
theorem gm_zeta_log_derivative_two :
    ‖deriv riemannZeta 2 / riemannZeta 2‖ =
      ∑' k : ℕ, ArithmeticFunction.vonMangoldt (k+2) / ((k : ℝ)+2)^2 := by
  have hpos : 0 ≤ ∑' k : ℕ, ArithmeticFunction.vonMangoldt k / (k : ℝ)^2 :=
    tsum_nonneg fun k => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  have hh := congrArg norm gm_neg_zeta_log_derivative_two
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos, neg_div, norm_neg] at hh
  exact hh.symm.trans (by simpa using gm_tsum_from_two (fun _ => (1 : ℝ)))

/-- In degree one the remainder in Grenié–Molteni, Math. Comp. 85 (2016),
Lemma 3.3 is minus its explicit f₁. It gives precisely the two integrals
of the Chebotarev formula when n = δ = S = 1. -/
theorem gm_riemann_remainder_integrals {x : ℝ} (hx : 1 < x) :
    -(1/2 : ℝ) * (x * Real.log (1 - 1/x^2) + Real.log ((1+1/x)/(1-1/x))) =
    (∫ u in (0 : ℝ)..x, Real.log u) - (∫ u in (1 : ℝ)..x+1, Real.log u) +
      (1/2 : ℝ) * (Real.log (x^2-1) + x * Real.log ((x+1)/(x-1))) := by
  have hx₀ : x ≠ 0 := by linarith
  have hm : x-1 ≠ 0 := by linarith
  have hp : x+1 ≠ 0 := by linarith
  have hprod : x^2-1 = (x-1)*(x+1) := by ring
  have hsplit : 1-1/x^2 = ((x-1)*(x+1))/x^2 := by field_simp; ring
  have hratio : (1+1/x)/(1-1/x) = (x+1)/(x-1) := by
    have hd : 1-1/x ≠ 0 := by
      intro h
      field_simp [hx₀] at h
      linarith
    field_simp [hx₀, hm, hd]
  rw [hsplit, hratio, hprod, Real.log_div (mul_ne_zero hm hp) (pow_ne_zero 2 hx₀),
    Real.log_mul hm hp, Real.log_pow, Real.log_div hp hm, integral_log_from_zero, integral_log,
    Real.log_one]
  ring

private theorem gm_indicator_intervalIntegrable {a b t w : ℝ} (hab : a ≤ b) :
    IntervalIntegrable ((Set.Ici t).indicator (fun _ => w)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn]
  exact (intervalIntegrable_const (c := w) (a := a) (b := b) (μ := volume)).1.indicator
    measurableSet_Ici

private theorem gm_integral_jump {N t w : ℝ} (ht : 0 ≤ t) (htN : t ≤ N) :
    (∫ x in (0 : ℝ)..N, (Set.Ici t).indicator (fun _ => w) x) = (N-t)*w := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (gm_indicator_intervalIntegrable (t := t) (w := w) ht)
    (gm_indicator_intervalIntegrable (t := t) (w := w) htN)]
  have hleft : (∫ x in (0 : ℝ)..t, (Set.Ici t).indicator (fun _ => w) x) =
      ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro x hx
    exact Set.indicator_of_notMem (by exact not_le.mpr hx.2) _
  have hright : (∫ x in t..N, (Set.Ici t).indicator (fun _ => w) x) =
      ∫ _ in t..N, w := by
    apply intervalIntegral.integral_congr_Ioo_of_le htN
    intro x hx
    exact Set.indicator_of_mem hx.1.le _
  simp [hleft, hright]

/-- Integrating the rational-ideal Chebyshev function in GM §2 gives
the triangular prime-power sum, including its zero weight at the endpoint. -/
theorem gm_integrated_chebyshev (N : ℕ) (theta : ℕ → ℝ) :
    (∫ x in (0 : ℝ)..N, gmChebyshev theta x) =
      ∑ t ∈ Finset.range (N+1),
        ((N : ℝ)-(t : ℝ)) * theta t * ArithmeticFunction.vonMangoldt t := by
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  calc
    _ = ∫ x in (0 : ℝ)..N, ∑ k ∈ Finset.range (N+1),
        (Set.Ici (k : ℝ)).indicator (fun _ => theta k * ArithmeticFunction.vonMangoldt k) x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hN] at hx
      unfold gmChebyshev
      simp only [Set.indicator_apply, Set.mem_Ici, ← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_range, Finset.mem_filter, Nat.lt_succ_iff,
        Nat.le_floor_iff hx.1]
      exact ⟨fun hk => ⟨by exact_mod_cast hk.trans hx.2, hk⟩, And.right⟩
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum
        (fun k (_ : k ∈ Finset.range (N+1)) => gm_indicator_intervalIntegrable hN)]
      apply Finset.sum_congr rfl
      intro k hk
      rw [gm_integral_jump (Nat.cast_nonneg _) (by
        exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))]
      ring

/-- GM (3.4) before averaging, with the finite character identities (3.6),
Lemmas 3.1–3.2, and the contribution of the trivial character. -/
def GMFirstPoleSource {ι : Type*} (n : ℝ) (zero epsilon : ι → ℂ) (theta : ℕ → ℝ)
    (delta S : ℝ) (firstPole : ℂ) : Prop :=
  ∃ (m : ℕ) (weight residue logDerivative zeroSeries isTrivial signature : Fin m → ℂ),
    (∀ j, residue j = logDerivative j - 2 * zeroSeries j + (5/2)*isTrivial j + signature j) ∧
    firstPole = ∑ j, weight j * residue j ∧
    (∑ j, weight j * logDerivative j) =
      -↑(n * ∑' k : ℕ+, theta k * ArithmeticFunction.vonMangoldt (k : ℕ) / ((k : ℕ) : ℝ)^2) ∧
    (∑ j, weight j * zeroSeries j) = ∑' i, epsilon i / (zero i * (2-zero i)) ∧
    (∑ j, weight j * isTrivial j) = 1 ∧
    (∑ j, weight j * signature j) = ↑(n*delta-S)

/-- Apply the character average to (3.4), keeping its negative zero kernel.
The plus sign in the printed (3.5) differs from (3.4). -/
theorem GMFirstPoleSource.averaged {ι : Type*} {n : ℝ} {zero epsilon : ι → ℂ}
    {theta : ℕ → ℝ} {delta S : ℝ} {firstPole : ℂ}
    (h : GMFirstPoleSource n zero epsilon theta delta S firstPole) :
    firstPole = -(2 * (∑' i, epsilon i / (zero i * (2-zero i)))) -
      ↑(n * ∑' k : ℕ+, theta k * ArithmeticFunction.vonMangoldt (k : ℕ) / ((k : ℕ) : ℝ)^2) +
      ↑(n*delta - S + 5/2) := by
  obtain ⟨m,w,r,l,z,d,b,hr,hpole,hl,hz,hd,hb⟩ := h
  have hterm (j : Fin m) : w j * r j =
      w j * l j - 2*(w j*z j) + (5/2)*(w j*d j) + w j*b j := by rw [hr]; ring
  rw [hpole]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hl, hz, hd, hb]
  push_cast
  ring

/-- The complex source equations of GM, arXiv:1709.07609v3, over the
rational base and for a singleton conjugacy class. The positive integers
index nonzero integral ideals of ℤ by their positive generator. -/
structure GMRationalSource {ι : Type*} (N : ℕ) (n logDiscriminant : ℝ)
    (zero epsilon : ι → ℂ) (theta : ℕ → ℝ) (delta S : ℝ)
    (firstPole secondPole : ℂ) (remainder : ℝ) : Prop where
  first_pole : GMFirstPoleSource n zero epsilon theta delta S firstPole
  second_pole : ‖secondPole‖ ≤ logDiscriminant + n * ‖deriv riemannZeta 2 / riemannZeta 2‖ +
    (Real.log (2*Real.pi) + Real.eulerMascheroniConstant - 1) * n * delta
  archimedean : remainder = (∫ u in (0 : ℝ)..N, Real.log u) -
    S * (∫ u in (1 : ℝ)..((N : ℝ)+1), Real.log u) + delta*n/2 *
      (Real.log ((N : ℝ)^2-1) + (N : ℝ)*Real.log (((N : ℝ)+1)/((N : ℝ)-1)))
  integrated : (↑(n * ∫ u in (0 : ℝ)..N, gmChebyshev theta u) : ℂ) =
    (((N : ℝ)^2/2 : ℝ) : ℂ) -
      (∑' i, epsilon i * ((N : ℝ) : ℂ) ^ (zero i + 1) / (zero i * (zero i + 1))) -
      ((N : ℝ) : ℂ) * firstPole + secondPole + (remainder : ℂ)

namespace GMRationalSource

variable {ι : Type*} {N : ℕ} {n logDiscriminant : ℝ} {zero epsilon : ι → ℂ}
    {theta : ℕ → ℝ} {delta S : ℝ} {firstPole secondPole : ℂ} {remainder : ℝ}
    (h : GMRationalSource N n logDiscriminant zero epsilon theta delta S firstPole secondPole remainder)
include h

theorem gm33 : firstPole.re = -(2 * (∑' i, epsilon i / (zero i * (2-zero i))).re) -
    n * (∑' k : ℕ, theta (k+2) * ArithmeticFunction.vonMangoldt (k+2) / ((k : ℝ)+2)^2) +
    n*delta - S + 5/2 := by
  have hc := congrArg Complex.re h.first_pole.averaged
  have hs : (∑' k : ℕ+, theta k * ArithmeticFunction.vonMangoldt (k : ℕ) / ((k : ℕ) : ℝ)^2) =
      ∑' k : ℕ, theta (k+2) * ArithmeticFunction.vonMangoldt (k+2) / ((k : ℝ)+2)^2 := by
    apply Eq.trans _ (gm_tsum_from_two theta)
    apply tsum_pnat_eq_tsum_of_eq_zero (f := fun k : ℕ =>
      theta k * ArithmeticFunction.vonMangoldt k / (k : ℝ)^2)
    simp
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hs] at hc
  linarith only [hc]

theorem gm34 : |secondPole.re| ≤ logDiscriminant + n *
    (∑' k : ℕ, ArithmeticFunction.vonMangoldt (k+2) / ((k : ℝ)+2)^2) +
    (Real.log (2*Real.pi) + Real.eulerMascheroniConstant - 1) * n * delta := by
  rw [← gm_zeta_log_derivative_two]
  exact (Complex.abs_re_le_norm _).trans h.second_pole

theorem gm35 : remainder = (N : ℝ) * (Real.log N - 1) -
    S * (((N : ℝ)+1) * Real.log ((N : ℝ)+1) - N) + delta*n/2 *
      (Real.log ((N : ℝ)^2-1) + (N : ℝ)*Real.log (((N : ℝ)+1)/((N : ℝ)-1))) := by
  rw [h.archimedean, integral_log_from_zero, integral_log]
  simp only [Real.log_one, mul_zero, sub_zero]
  ring

theorem gm43 : n * (∑ t ∈ Finset.range (N+1),
    ((N : ℝ)-(t : ℝ)) * theta t * ArithmeticFunction.vonMangoldt t) = (N : ℝ)^2/2 -
      (∑' i, epsilon i * ((N : ℝ) : ℂ) ^ (zero i + 1) / (zero i * (zero i + 1))).re -
      (N : ℝ)*firstPole.re + secondPole.re + remainder := by
  have hc := congrArg Complex.re h.integrated
  simpa only [gm_integrated_chebyshev, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.sub_re, Complex.mul_re, zero_mul, sub_zero] using hc

end GMRationalSource

/-- The residue of the zeta logarithmic derivative at each of the two
Perron kernel poles in degree one is its ordinary value there. -/
@[expose] noncomputable def gmRiemannPole (s : ℂ) := deriv riemannZeta s / riemannZeta s

/-- Degree-one remainder in Grenié–Molteni, Math. Comp. 85 (2016),
Lemma 3.3, together with its closed form in the proof. -/
@[expose] noncomputable def gmRiemannRemainder (x : ℝ) :=
  -(1/2 : ℝ) * (x * Real.log (1 - 1/x^2) + Real.log ((1+1/x)/(1-1/x)))

/-- The individual trivial character in Chebotarev (3.4); the Riemann
identities in Math. Comp. 85 (2016), (3.8), (3.9b), (1.3a) and Lemma 3.3.
The Riemann zeta zero multiset is supplied by the calling definition. -/
structure GMRiemannIdentities {ι : Type*} (zero : ι → ℂ) : Prop where
  first : gmRiemannPole 0 =
    gmRiemannPole 2 - 2 * (∑' i, 1 / (zero i * (2-zero i))) + 5/2
  second : gmRiemannPole (-1) = -gmRiemannPole 2 +
    ((Real.log (2*Real.pi) + Real.eulerMascheroniConstant - 1 : ℝ) : ℂ)
  integrated : ∀ N : ℕ, 1 < N →
    ((∫ u in (0 : ℝ)..N, gmChebyshev (fun _ => 1) u : ℝ) : ℂ) =
      (((N : ℝ)^2/2 : ℝ) : ℂ) - (∑' i, ((N : ℝ) : ℂ) ^ (zero i + 1) / (zero i * (zero i + 1))) -
      ((N : ℝ) : ℂ) * gmRiemannPole 0 + gmRiemannPole (-1) + (gmRiemannRemainder N : ℂ)

/-- The alternative numerical zero estimate in the 2016 source. -/
structure GMRiemannSource {ι : Type*} (zero : ι → ℂ) : Prop extends GMRiemannIdentities zero where
  zero_bound : (∀ i, (zero i).re = 1/2) → ∃ B : ℝ,
    HasSum (fun i => 1 / ‖zero i * (zero i + 1)‖) B ∧ B ≤ 0.0462

/-- The rational class has one character and contributes weight one on
each positive prime power. Its three independently published identities
therefore supply the entire degree-one GM input. -/
theorem GMRiemannIdentities.toRational {ι : Type*} {zero : ι → ℂ} (src : GMRiemannIdentities zero)
    (N : ℕ) (hN : 1 < N) (theta : ℕ → ℝ)
    (htheta : ∀ t, theta t * ArithmeticFunction.vonMangoldt t = ArithmeticFunction.vonMangoldt t) :
    GMRationalSource N 1 0 zero (fun _ => 1) theta 1 1
      (gmRiemannPole 0) (gmRiemannPole (-1)) (gmRiemannRemainder N) := by
  constructor
  · refine ⟨1, fun _ => 1, fun _ => gmRiemannPole 0, fun _ => gmRiemannPole 2,
      fun _ => ∑' i, 1 / (zero i * (2-zero i)), fun _ => 1, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _
      simpa only [mul_one, add_zero] using src.first
    · simp
    · simp only [Fin.sum_univ_one, one_mul, htheta]
      have hi : (∑' k : ℕ+, ArithmeticFunction.vonMangoldt (k : ℕ) / ((k : ℕ) : ℝ)^2) =
          ∑' k : ℕ, ArithmeticFunction.vonMangoldt k / (k : ℝ)^2 := by
        apply tsum_pnat_eq_tsum_of_eq_zero (f := fun k : ℕ => ArithmeticFunction.vonMangoldt k / (k : ℝ)^2)
        simp
      rw [hi, gm_neg_zeta_log_derivative_two, neg_div, neg_neg]
      rfl
    · simp
    · simp
    · norm_num
  · have hconst : 0 ≤ Real.log (2*Real.pi) + Real.eulerMascheroniConstant - 1 := by
      have hlog := Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
        (show 2 ≤ 2*Real.pi by linarith [Real.pi_gt_three])
      linarith [Real.log_two_gt_d9, Real.one_half_lt_eulerMascheroniConstant]
    rw [src.second]
    simpa only [gmRiemannPole, zero_add, one_mul, mul_one, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hconst] using
      norm_add_le (-gmRiemannPole 2)
        ((Real.log (2*Real.pi) + Real.eulerMascheroniConstant - 1 : ℝ) : ℂ)
  · simpa only [gmRiemannRemainder, one_mul] using
      gm_riemann_remainder_integrals (x := (N : ℝ)) (by exact_mod_cast hN)
  · have hfun : gmChebyshev theta = gmChebyshev (fun _ => 1) := by
      funext x
      simp only [gmChebyshev, htheta, one_mul]
    simpa only [one_mul, hfun] using src.integrated N hN

theorem GMRiemannSource.toRational {ι : Type*} {zero : ι → ℂ} (src : GMRiemannSource zero)
    (N : ℕ) (hN : 1 < N) (theta : ℕ → ℝ)
    (htheta : ∀ t, theta t * ArithmeticFunction.vonMangoldt t = ArithmeticFunction.vonMangoldt t) :
    GMRationalSource N 1 0 zero (fun _ => 1) theta 1 1
      (gmRiemannPole 0) (gmRiemannPole (-1)) (gmRiemannRemainder N) :=
  src.toGMRiemannIdentities.toRational N hN theta htheta

end OnePlusThree

import OnePlusThree.TailAssembly
import OnePlusThree.FiniteBinInputs
import OnePlusThree.RHSource
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace OnePlusThree

/-- The four published assertions actually used, with the original
thresholds, normalizations and weak upper prime endpoints (v4, 2025-10-02).
M is the prime reciprocal (Meissel--Mertens) constant from Corollary 1.3. -/
structure LeeNosalPaper (M : ℝ) : Prop where
  theta : ∀ x : ℝ, 2657 ≤ x →
    |(∑ p ∈ primesThroughReal x, Real.log p) - x| ≤
      Real.sqrt x * Real.log x * (Real.log x - Real.log (Real.log x)) / (8 * Real.pi)
  reciprocal : ∀ x : ℝ, 24.4 ≤ x →
    |(∑ p ∈ primesThroughReal x, 1/(p:ℝ)) - Real.log (Real.log x) - M| ≤
      3 * Real.log x / (8 * Real.pi * Real.sqrt x)
  direct : ∀ x : ℝ, 23.8 ≤ x →
    |Real.exp Real.eulerMascheroniConstant * Real.log x *
      (∏ p ∈ primesThroughReal x, (1-1/(p:ℝ))) - 1| ≤
      3 * Real.log x / (8 * Real.pi * Real.sqrt x)
  inverse : ∀ x : ℝ, 24.2 ≤ x →
    |Real.exp (-Real.eulerMascheroniConstant) / Real.log x *
      (∏ p ∈ primesThroughReal x, (1-1/(p:ℝ))⁻¹) - 1| ≤
      3 * Real.log x / (8 * Real.pi * Real.sqrt x)

/-- Precise external citation: under ordinary RH the same M works for the
four assertions of v4; it cancels when two reciprocal-prime sums are subtracted. -/
def LeeNosalCitation : Prop := RiemannHypothesis → ∃ M : ℝ, LeeNosalPaper M

theorem LeeNosalCitation.of_primitiveGRH (citation : LeeNosalCitation)
    (grh : PrimitiveDirichletGRH) : ∃ M : ℝ, LeeNosalPaper M :=
  citation (riemannHypothesis_of_primitiveGRH grh)

/-- The finite computation of Oliveira e Silva, Herzog and Pardi, with both
primes odd, strict lower endpoint and inclusive upper endpoint. -/
def OliveiraHerzogPardiCitation : Prop :=
  ∀ N : ℕ, Even N → 4 < N → N ≤ 4 * 10 ^ 18 →
    ∃ p q : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ p + q = N

theorem OliveiraHerzogPardiCitation.project_low (citation : OliveiraHerzogPardiCitation) :
    ∀ N : ℕ, Even N → 4 ≤ N → N ≤ 4 * 10 ^ 18 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N :=
  low_prime_pair_of_oliveira_herzog_pardi citation

private theorem leeNosal_error_at_exp {t : ℝ} (ht : 0 ≤ t) :
    3 * t / (8 * Real.pi * Real.sqrt (Real.exp t)) ≤
      0.12 * t * Real.exp (-t / 2) := by
  have hc : 3 / (8 * Real.pi) ≤ (0.12 : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [Real.pi_gt_d2]
  rw [← Real.exp_half, show -t / 2 = -(t/2) by ring, Real.exp_neg]
  calc
    _ = (3 / (8*Real.pi)) * t * (Real.exp (t/2))⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ht) (by positivity)

theorem LeeNosalPaper.project_theta {M : ℝ} (src : LeeNosalPaper M)
    (x : ℝ) (hx : 2657 ≤ x) :
    |(∑ p ∈ primesThroughReal x, Real.log p) - x| ≤ Real.sqrt x * (Real.log x)^2 / 25 := by
  have he := Real.exp_one_lt_three
  have hl : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have hlog := Real.log_nonneg hl
  have hprod := mul_nonneg (Real.sqrt_nonneg x) (by linarith : 0 ≤ Real.log x)
  refine (src.theta x hx).trans ?_
  calc
    _ ≤ Real.sqrt x * Real.log x * Real.log x / (8 * Real.pi) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hprod) (by positivity)
    _ = (Real.sqrt x * (Real.log x)^2) / (8 * Real.pi) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [Real.pi_gt_d2])

theorem LeeNosalPaper.project_reciprocal {M : ℝ} (src : LeeNosalPaper M) :
    LeeNosalReciprocal M := by
  intro t ht
  have h3 := Real.add_one_le_exp 3
  have h9 := Real.exp_le_exp.mpr (show (9 : ℝ) ≤ t by linarith)
  have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (4 : ℝ)) (by linarith : 4 ≤ Real.exp 3) 3
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp
  have h := src.reciprocal (Real.exp t) (by linarith)
  rw [Real.log_exp] at h
  rw [← sub_sub]
  exact h.trans (leeNosal_error_at_exp (by linarith))

theorem LeeNosalPaper.project_inverse {M : ℝ} (src : LeeNosalPaper M)
    (y : ℝ) (hy : 1000000 ≤ y) :
    |(∏ p ∈ primesThroughReal y, (1-1/(p:ℝ))⁻¹) /
      (Real.exp Real.eulerMascheroniConstant * Real.log y) - 1| ≤ primeBinRho (Real.log 1000000) := by
  have hy₀ : 0 < y := by linarith
  have h₂ : (2 : ℝ) ≤ Real.log 1000000 := by
    apply (Real.le_log_iff_exp_le (by norm_num)).mpr
    rw [show (2:ℝ) = (2:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
    nlinarith [sq_nonneg (Real.exp 1), Real.exp_one_lt_three, Real.exp_pos 1,
      mul_nonneg (sub_nonneg.mpr Real.exp_one_lt_three.le) (by positivity : 0 ≤ 3 + Real.exp 1)]
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 1000000) hy
  have h := src.inverse y (by linarith)
  rw [Real.exp_neg] at h
  have he := leeNosal_error_at_exp (show 0 ≤ Real.log y by linarith)
  rw [Real.exp_log hy₀] at he
  apply le_trans _ (primeBinRho_antitone h₂ hlog)
  change _ ≤ 0.12 * Real.log y * Real.exp (-Real.log y / 2)
  convert h.trans he using 1
  ring_nf

theorem LeeNosalPaper.project_mertens {M : ℝ} (src : LeeNosalPaper M)
    (N : ℕ) (hL : 12000 ≤ Real.log N) :
    Real.exp (-Real.eulerMascheroniConstant) * (1 - 0.12 * (0.06 * Real.log N) *
      Real.exp (-(0.5 * (0.06 * Real.log N)))) ≤
      (0.06 * Real.log N) * ∏ p ∈ primesThroughReal (tailSmallCutoff N), (1-1/(p:ℝ)) := by
  have hN : 0 < (N:ℝ) := by
    by_contra! hn
    have hzero := le_antisymm hn (Nat.cast_nonneg N)
    rw [hzero, Real.log_zero] at hL
    norm_num at hL
  have hz : Real.log (tailSmallCutoff N) = 0.06 * Real.log N := by
    rw [tailSmallCutoff, Real.log_rpow hN]
    ring
  have hzpos : 0 < tailSmallCutoff N := Real.rpow_pos_of_pos hN _
  have hcut : 23.8 ≤ tailSmallCutoff N := by
    have h := Real.add_one_le_exp (Real.log (tailSmallCutoff N))
    rw [Real.exp_log hzpos, hz] at h
    linarith
  have h := (abs_le.mp (src.direct _ hcut)).1
  have he := leeNosal_error_at_exp (show 0 ≤ Real.log (tailSmallCutoff N) by rw [hz]; linarith)
  rw [Real.exp_log hzpos, hz] at he
  rw [hz] at h
  rw [Real.exp_neg, ← div_eq_inv_mul]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [show -(0.5 * (0.06 * Real.log N)) = -(0.06 * Real.log N)/2 by ring]
  linarith

end OnePlusThree

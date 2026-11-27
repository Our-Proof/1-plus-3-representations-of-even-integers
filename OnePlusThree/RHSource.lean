module

public import OnePlusThree.PaperCore
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

namespace OnePlusThree

/-- The primitive Dirichlet GRH statement used in the manuscript.
Its modulus ranges over all positive integers. -/
abbrev PrimitiveDirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- The principal character of conductor one supplies ζ on the open critical strip. -/
theorem zeta_strip_of_primitiveGRH (hGRH : PrimitiveDirichletGRH) {s : ℂ}
    (hpos : 0 < s.re) (hlt : s.re < 1) (hz : riemannZeta s = 0) : s.re = 1 / 2 := by
  apply hGRH 1 (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one
    s hpos hlt
  simpa only [DirichletCharacter.LFunction_modOne_eq] using hz

/-- Ordinary RH in Mathlib's definition, as used by the conditional bounds of Lee and Nosal.
Reflection identifies the nontrivial zeros outside the open critical strip
with zeros in the closed right half-plane Re s ≥ 1. -/
theorem riemannHypothesis_of_primitiveGRH (hGRH : PrimitiveDirichletGRH) : RiemannHypothesis := by
  intro s hz hnontrivial hne
  have hs : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hgamma : Complex.Gammaℝ s ≠ 0 := by
    intro hg
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hg
    cases n with
    | zero => exact hs (by simpa using hn)
    | succ n => exact hnontrivial ⟨n, by simpa [Nat.cast_succ, neg_mul] using hn⟩
  apply zeta_strip_of_primitiveGRH hGRH _ _ hz
  · by_contra! hleft
    have hright : 1 ≤ (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have hc : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs] at hz
      exact (div_eq_zero_iff.mp hz).resolve_right hgamma
    apply riemannZeta_ne_zero_of_one_le_re hright
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)),
      completedRiemannZeta_one_sub, hc, zero_div]
  · exact lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz

/-- The computation of Oliveira e Silva, Herzog and Pardi uses odd primes and the
range 4 < N ≤ 4·10^18. At N = 4 the prime pair is (2,2). -/
theorem low_prime_pair_of_oliveira_herzog_pardi
    (published : ∀ N : ℕ, Even N → 4 < N → N ≤ 4 * 10 ^ 18 →
      ∃ p q : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ p + q = N)
    (N : ℕ) (heven : Even N) (hfour : 4 ≤ N) (hupper : N ≤ 4 * 10 ^ 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  rcases hfour.eq_or_lt with rfl | hgt
  · exact ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩
  · obtain ⟨p, q, hp, _, hq, _, hsum⟩ := published N heven hgt hupper
    exact ⟨p, q, hp, hq, hsum⟩

end OnePlusThree

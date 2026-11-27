module

public import OnePlusThree.ZeroTerm
public import OnePlusThree.Secondary
public import OnePlusThree.Progression
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

public section

open scoped BigOperators

namespace OnePlusThree

/-- The external cyclotomic data used at a single modulus. The zeros are indexed
with multiplicity. The Frobenius weight is one function on positive integers in
both the explicit formula and its first pole. The formulas are Grenié–Molteni
(3.4), (3.6), (4.3) and Lemmas 3.1–3.2, 3.4–3.5 and 3.10 over ℚ, for a singleton
class. The degree-one instance uses the zeta-function explicit formula. -/
structure CyclotomicProgressionFormula (N d : ℕ) (ι χ : Type*) where
  characters : Finset χ
  zeta : ℂ → ℂ
  conductor : χ → ℕ
  conductorPositive : ∀ c, 0 < conductor c
  conductorDivides : ∀ c ∈ characters, conductor c ∣ d
  primitiveCharacter : ∀ c, DirichletCharacter ℂ (conductor c)
  primitive : ∀ c ∈ characters, (primitiveCharacter c).IsPrimitive
  factorization : ∀ s : ℂ, 0 < s.re → s.re < 1 →
    zeta s = ∏ c ∈ characters,
      @DirichletCharacter.LFunction (conductor c) ⟨(conductorPositive c).ne'⟩ (primitiveCharacter c) s
  absDiscriminant : ℕ
  characterCount : characters.card = d.totient
  conductorDiscriminant : absDiscriminant = ∏ c ∈ characters, conductor c
  zero : ι → ℂ
  nontrivial : ∀ i, 0 < (zero i).re ∧ (zero i).re < 1 ∧ zeta (zero i) = 0
  epsilon : ι → ℂ
  unitCoefficients : ∀ i, ‖epsilon i‖ = 1
  summableMass : (∀ i, (zero i).re = 1 / 2) → Summable fun i => 1 / ‖zero i * (zero i + 1)‖
  realPlaces : ℕ
  gm310 : (∀ i, (zero i).re = 1 / 2) → (∑' i, 1 / ‖zero i * (zero i + 1)‖) ≤
    0.5375 * Real.log (absDiscriminant : ℝ) - 1.0355 * (d.totient : ℝ) +
      5.3879 - 0.2635 * (realPlaces : ℝ)
  theta : ℕ → ℝ
  weightRange : ∀ k, theta k ∈ Set.Icc (0 : ℝ) 1
  unramified : d.Coprime N → ∀ p, p.Prime → ¬ p ∣ d →
    ∀ j, theta (p ^ j) = if Nat.ModEq d (p ^ j) N then 1 else 0
  delta : ℝ
  deltaRange : delta ∈ Set.Icc (0 : ℝ) 1
  signatureTerm : ℝ
  signatureRange : signatureTerm ∈ Set.Icc (0 : ℝ) (d.totient : ℝ)
  firstPole : ℝ
  secondPole : ℝ
  remainder : ℝ
  gm33 : firstPole = -(2 * (∑' i, epsilon i / (zero i * (2 - zero i))).re) -
    (d.totient : ℝ) * (∑' k : ℕ,
      (theta (k+2) * ArithmeticFunction.vonMangoldt (k+2)) / ((k : ℝ)+2)^2) +
      (d.totient : ℝ) * delta - signatureTerm + 5/2
  gm34 : |secondPole| ≤ Real.log (absDiscriminant : ℝ) + (d.totient : ℝ) *
    (∑' k : ℕ, ArithmeticFunction.vonMangoldt (k+2) / ((k : ℝ)+2)^2) +
    (Real.log (2*Real.pi) + Real.eulerMascheroniConstant - 1) * (d.totient : ℝ) * delta
  gm35 : remainder = (N : ℝ) * (Real.log N - 1) -
    signatureTerm * (((N : ℝ)+1) * Real.log ((N : ℝ)+1) - N) +
    delta * (d.totient : ℝ) / 2 * (Real.log ((N : ℝ)^2-1) +
      (N : ℝ) * Real.log (((N : ℝ)+1)/((N : ℝ)-1)))
  gm43 : (d.totient : ℝ) * (∑ t ∈ Finset.range (N+1),
    ((N : ℝ) - (t : ℝ)) * theta t * ArithmeticFunction.vonMangoldt t) =
    (N : ℝ)^2 / 2 -
      (∑' i, epsilon i * ((N : ℝ) : ℂ) ^ (zero i + 1) / (zero i * (zero i + 1))).re -
      (N : ℝ) * firstPole + secondPole + remainder

/-- Reindex the integrated Frobenius sum over rational prime powers, retaining
the triangular endpoint weight and the raw class coefficient. -/
theorem progression_integrated_frobenius_mass {N : ℕ} (hN : N ≠ 0) (theta : ℕ → ℝ) :
    (∑ t ∈ Finset.range (N+1),
      ((N : ℝ) - (t : ℝ)) * theta t * ArithmeticFunction.vonMangoldt t) =
    (N : ℝ) * (∑ p ∈ (Finset.range (N+1)).filter Nat.Prime,
      progressionPrimePowerMass N p (fun j => theta (p ^ j))) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  rw [progression_sum_prime_powers hN (fun t => ((N : ℝ) - (t : ℝ)) * theta t),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  unfold progressionPrimePowerMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hN']

/-- Division by N in the integrated formula shifts every zero power down by one. -/
theorem integrated_zero_series_normalization {ι : Type*} {N : ℝ} (hN : 0 < N)
    (zeros coefficients : ι → ℂ) :
    (∑' i, coefficients i * (N : ℂ) ^ (zeros i + 1) / (zeros i * (zeros i + 1))).re / N =
      (∑' i, coefficients i * (N : ℂ) ^ zeros i / (zeros i * (zeros i + 1))).re := by
  have h : (∑' i, coefficients i * (N : ℂ) ^ (zeros i + 1) /
      (zeros i * (zeros i + 1))) / (N : ℂ) =
      ∑' i, coefficients i * (N : ℂ) ^ zeros i / (zeros i * (zeros i + 1)) := by
    rw [← tsum_div_const]
    exact tsum_congr fun i => integrated_zero_power_normalization hN (zeros i) (coefficients i)
  simpa only [Complex.div_ofReal_re] using congrArg Complex.re h

/-- Lemma 2 with the article's original von Mangoldt sum as conclusion.
The hypotheses supply the cyclotomic Frobenius and explicit-formula data, the
stated Dirichlet GRH, and one scalar certificate at 42.83. -/
theorem progression_lemma_two {N d : ℕ} {ι χ : Type*}
    (hL : 42.83 ≤ Real.log N) (hodd : Odd d) (hlevel : (d : ℝ) ≤ Real.sqrt N)
    (hcop : d.Coprime N) (formula : CyclotomicProgressionFormula N d ι χ)
    (hGRH : ∀ (q : ℕ) [NeZero q] (c : DirichletCharacter ℂ q), c.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction c s = 0 → s.re = 1 / 2)
    (hendpoint : (3 * 42.83 + 10 + 30 / 42.83 : ℝ) ≤ Real.exp (42.83 / 2) / 800) :
    |(∑ t ∈ Finset.range N,
      (if d ∣ N - t ∧ t.Coprime N then 1 - (t : ℝ) / N else 0) *
        ArithmeticFunction.vonMangoldt t) - (N : ℝ) / (2 * (d.totient : ℝ))| ≤
      0.27 * Real.log N * Real.sqrt N := by
  have htwo : 2 ≤ N := by
    by_contra! h
    rcases (show N = 0 ∨ N = 1 by omega) with h | h <;> subst N <;> norm_num at hL
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd : 0 < d := by obtain ⟨k, hk⟩ := hodd; omega
  have hdegree : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hdegreeOne : (1 : ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hlogd := modulus_log_le_half_log hN hd hlevel
  have hdisc := log_discriminant_le_of_conductors formula.characters formula.conductor
    formula.characterCount formula.conductorDiscriminant (fun c hc =>
      ⟨formula.conductorPositive c, Nat.le_of_dvd hd (formula.conductorDivides c hc)⟩)
  have hcritical (i : ι) : (formula.zero i).re = 1 / 2 := by
    obtain ⟨ha, hb, hz⟩ := formula.nontrivial i
    exact critical_line_of_dirichlet_factors formula.characters formula.zeta _ formula.factorization
      (fun c hc => @hGRH (formula.conductor c) ⟨(formula.conductorPositive c).ne'⟩
        (formula.primitiveCharacter c) (formula.primitive c hc)) ha hb hz
  have hmass := zero_mass_uniform hodd hL hlogd
    (cyclotomic_zero_mass_from_discriminant hd hdisc (formula.gm310 hcritical))
  have hfirst := gm_first_pole_from_identity formula.zero formula.epsilon formula.theta
    hdegreeOne hcritical formula.unitCoefficients (formula.summableMass hcritical) (fun k => (formula.weightRange k).1)
    (fun k => (formula.weightRange k).2) formula.deltaRange.1 formula.deltaRange.2
    formula.signatureRange.1 formula.signatureRange.2 formula.gm33
  have hsecond := gm_second_pole_from_estimate hN hdegree hdisc formula.deltaRange.1
    formula.deltaRange.2 formula.gm34
  have hremainder := gm_archimedean_bound (by exact_mod_cast htwo : (2 : ℝ) ≤ N)
    (by linarith : 1 ≤ Real.log (N : ℝ)) hdegreeOne formula.signatureRange.1
    formula.signatureRange.2 formula.deltaRange.1 formula.deltaRange.2 formula.gm35
  have hNnat : N ≠ 0 := by omega
  have hdegreeN := mul_pos hdegree hN
  have hdN : d ≤ N := by
    exact_mod_cast hlevel.trans (Real.sqrt_le_self_iff.mpr
      (Or.inr (by exact_mod_cast (show 1 ≤ N by omega))))
  have hcontains : d.primeFactors ∪ N.primeFactors ⊆ (Finset.range (N+1)).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have := Nat.le_of_dvd hd hdiv; omega), hprime⟩
    · obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have := Nat.le_of_dvd (show 0 < N by omega) hdiv; omega), hprime⟩
  rw [progression_residue_mass_eq hNnat]
  apply progression_bound_of_prime_power_formula hNnat hL hlogd _ hcontains
    (fun p j => formula.theta (p^j)) (progressionResidueCoefficient N d) _ _ _
    ((∑' i, 1 / ‖formula.zero i * (formula.zero i + 1)‖) / (d.totient : ℝ))
    (-(∑' i, formula.epsilon i * ((N : ℝ) : ℂ) ^ formula.zero i /
      (formula.zero i * (formula.zero i + 1))).re / (d.totient : ℝ))
    (-formula.firstPole / (d.totient : ℝ)) (formula.secondPole / ((d.totient : ℝ) * N))
    (formula.remainder / ((d.totient : ℝ) * N)) _ hmass _ _ _ _ hendpoint
  · intro p hp hexc
    exact progression_unramified_agreement hNnat hd.ne' (Finset.mem_filter.mp hp).2 hexc _
      (formula.unramified hcop p (Finset.mem_filter.mp hp).2)
  · intro p _ j
    exact formula.weightRange _
  · intro p _ j
    exact progression_residue_coefficient_range N d p j
  · have hraw := formula.gm43
    rw [progression_integrated_frobenius_mass hNnat formula.theta, ← mul_assoc] at hraw
    have hformula := (eq_div_iff hdegreeN.ne').mpr ((mul_comm _ _).trans hraw)
    have hzero := (div_eq_iff hN.ne').mp
      (integrated_zero_series_normalization hN formula.zero formula.epsilon)
    rw [hformula, hzero]
    field_simp [hdegree.ne', hN.ne']
    ring
  · rw [abs_div, abs_neg, abs_of_pos hdegree]
    have h := (Complex.abs_re_le_norm _).trans (critical_line_zero_sum hN formula.zero
      formula.epsilon hcritical formula.unitCoefficients (formula.summableMass hcritical))
    exact (div_le_div_of_nonneg_right h hdegree.le).trans_eq (by ring)
  · simpa only [abs_div, abs_neg, abs_of_pos hdegree] using hfirst
  · simpa only [abs_div, abs_of_pos hdegreeN] using hsecond
  · simpa only [abs_div, abs_of_pos hdegreeN] using hremainder

end OnePlusThree

module

public import OnePlusThree.GMSource
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Polynomial.Basic

public section

open scoped BigOperators ComplexConjugate

namespace OnePlusThree

/-- The inertia subgroup and any lift of the Frobenius generator used at
the primes dividing the modulus in GM §2. -/
structure GMCyclotomicInertia (d : ℕ) where
  inertia : ℕ → Subgroup (ZMod d)ˣ
  frobenius : ℕ → (ZMod d)ˣ

@[expose] noncomputable def GMCyclotomicInertia.elements {d : ℕ} [NeZero d]
    (localData : GMCyclotomicInertia d) (p : ℕ) : Finset (ZMod d)ˣ := by
  classical
  exact Finset.univ.filter fun u => u ∈ localData.inertia p

/-- The average of the singleton conjugacy-class indicator on the entire
ramified Frobenius coset. At an unramified prime Frobenius is p modulo d. -/
@[expose] noncomputable def cyclotomicPowerTheta (N d p j : ℕ) [NeZero d]
    (localData : GMCyclotomicInertia d) : ℝ :=
  if p ∣ d then
    (((localData.elements p).filter (fun u : (ZMod d)ˣ =>
      (((localData.frobenius p)^j * u : (ZMod d)ˣ) : ZMod d) = (N : ZMod d))).card : ℝ)
      / (localData.elements p).card
  else if Nat.ModEq d (p ^ j) N then 1 else 0

theorem cyclotomic_power_theta_range (N d p j : ℕ) [NeZero d] (localData : GMCyclotomicInertia d) :
    cyclotomicPowerTheta N d p j localData ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cyclotomicPowerTheta
  split
  · constructor
    · positivity
    · by_cases h : (localData.elements p).card = 0
      · simp [h]
      · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
        exact_mod_cast Finset.card_filter_le (localData.elements p) (fun u : (ZMod d)ˣ =>
          (((localData.frobenius p)^j * u : (ZMod d)ˣ) : ZMod d) = (N : ZMod d))
  · split <;> constructor <;> norm_num

/-- The value at 1 enforces the harmless exponent-zero convention of the
progression interface. The von Mangoldt weight at 1 is zero. -/
@[expose] noncomputable def cyclotomicTheta (N d t : ℕ) [NeZero d] (localData : GMCyclotomicInertia d) : ℝ :=
  if t = 1 then (if Nat.ModEq d 1 N then 1 else 0) else
  if IsPrimePow t then cyclotomicPowerTheta N d t.minFac (t.factorization t.minFac) localData else 0

theorem cyclotomic_theta_range (N d t : ℕ) [NeZero d] (localData : GMCyclotomicInertia d) :
    cyclotomicTheta N d t localData ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cyclotomicTheta
  split
  · split <;> constructor <;> norm_num
  · split
    · apply cyclotomic_power_theta_range
    · exact ⟨le_rfl, zero_le_one⟩

theorem cyclotomic_theta_prime_power {N d p j : ℕ} [NeZero d] (localData : GMCyclotomicInertia d)
    (hp : p.Prime) (hj : 0 < j) :
    cyclotomicTheta N d (p ^ j) localData = cyclotomicPowerTheta N d p j localData := by
  have hpow : IsPrimePow (p ^ j) := (isPrimePow_nat_iff _).mpr ⟨p,j,hp,hj,rfl⟩
  simp only [cyclotomicTheta, ite_eq_right hpow.ne_one, ite_eq_left hpow,
    hp.pow_minFac hj.ne', Nat.factorization_pow_self hp]

theorem cyclotomic_theta_unramified (N d : ℕ) [NeZero d] (localData : GMCyclotomicInertia d) {p : ℕ}
    (hp : p.Prime) (hpd : ¬ p ∣ d) (j : ℕ) :
    cyclotomicTheta N d (p ^ j) localData = if Nat.ModEq d (p ^ j) N then 1 else 0 := by
  cases j with
  | zero => simp [cyclotomicTheta]
  | succ j => rw [cyclotomic_theta_prime_power localData hp (Nat.succ_pos _),
                    cyclotomicPowerTheta, ite_eq_right hpd]

/-- The primitive Dirichlet factor belonging to an ordinary character modulo d. -/
@[expose] noncomputable def cyclotomicPrimitiveL {d : ℕ} [NeZero d]
    (c : DirichletCharacter ℂ d) : ℂ → ℂ :=
  @DirichletCharacter.LFunction c.conductor ⟨c.conductor_ne_zero⟩ c.primitiveCharacter

/-- Analytic continuation of the cyclotomic Dedekind zeta on the open strip,
written by its classical primitive-character factorization. -/
@[expose] noncomputable def cyclotomicZetaProduct (d : ℕ) [NeZero d] (s : ℂ) : ℂ :=
  ∏ c : DirichletCharacter ℂ d, cyclotomicPrimitiveL c s

private theorem cyclotomic_characters_one : (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {1} := by
  ext c
  exact iff_of_true (Finset.mem_univ c) (Finset.mem_singleton.mpr (Subsingleton.elim c 1))

theorem cyclotomicZetaProduct_one : cyclotomicZetaProduct 1 = riemannZeta := by
  funext s
  rw [cyclotomicZetaProduct, cyclotomic_characters_one, Finset.prod_singleton, cyclotomicPrimitiveL]
  have atOne {q : ℕ} [NeZero q] (hq : q = 1) (c : DirichletCharacter ℂ q) :
      DirichletCharacter.LFunction c s = riemannZeta s := by
    subst q
    rw [DirichletCharacter.LFunction_modOne_eq]
  exact @atOne _ ⟨(1 : DirichletCharacter ℂ 1).conductor_ne_zero⟩
    DirichletCharacter.conductor_one _

theorem cyclotomic_character_count (d : ℕ) [NeZero d] :
    (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d

/-- The GM multiset uses the zero multiplicities of ζ itself. Storing the
nonzero modulus inside the predicate gives one index family on all naturals. -/
abbrev CyclotomicGMZero (d : ℕ) :=
  {a : ℂ × ℕ // ∃ hd : NeZero d, 0 < a.1.re ∧ a.1.re < 1 ∧
    @cyclotomicZetaProduct d hd a.1 = 0 ∧
    (a.2 : ℕ∞) < analyticOrderAt (@cyclotomicZetaProduct d hd) a.1}

@[expose] def cyclotomicGMOrdinate {d : ℕ} (i : CyclotomicGMZero d) : ℂ := i.val.1

private theorem cyclotomicGM_nontrivial {d : ℕ} [NeZero d] (i : CyclotomicGMZero d) :
    0 < (cyclotomicGMOrdinate i).re ∧ (cyclotomicGMOrdinate i).re < 1 ∧
      cyclotomicZetaProduct d (cyclotomicGMOrdinate i) = 0 := by
  obtain ⟨_, h₁,h₂,h₃,_⟩ := i.property
  exact ⟨h₁,h₂,h₃⟩

/-- Conductor–discriminant formula for the cyclotomic extension, used as
the positive discriminant in the rational-base GM estimates. -/
@[expose] noncomputable def cyclotomicAbsDiscriminant (d : ℕ) [NeZero d] : ℕ :=
  ∏ c : DirichletCharacter ℂ d, c.conductor

theorem cyclotomicAbsDiscriminant_one : cyclotomicAbsDiscriminant 1 = 1 := by
  rw [cyclotomicAbsDiscriminant, cyclotomic_characters_one, Finset.prod_singleton,
    DirichletCharacter.conductor_one]

@[expose] def cyclotomicRealPlaces (d : ℕ) : ℕ := if d ≤ 2 then 1 else 0

@[expose] def cyclotomicClassDelta (N d : ℕ) : ℝ := if Nat.ModEq d N 1 then 1 else 0

/-- The simultaneous witnesses in GM §2, Lemmas 3.1–3.2, 3.4–3.5,
(3.4), (3.6) and (4.3). The signature is retained only through its
published range and its occurrence in those identities. -/
structure GMCyclotomicClassSource (N d : ℕ) [NeZero d] where
  localData : GMCyclotomicInertia d
  signature : ℝ
  epsilon : CyclotomicGMZero d → ℂ
  firstPole : ℂ
  secondPole : ℂ
  remainder : ℝ
  signatureRange : signature ∈ Set.Icc (0 : ℝ) (d.totient : ℝ)
  unitCoefficients : ∀ i, ‖epsilon i‖ = 1
  identities : GMRationalSource N d.totient (Real.log (cyclotomicAbsDiscriminant d : ℝ))
    cyclotomicGMOrdinate epsilon (fun t => cyclotomicTheta N d t localData)
    (cyclotomicClassDelta N d) signature firstPole secondPole remainder

/-- The analytic literature specialized at explicitly identified cyclotomic
objects. The same GM Lemma 3.2 coefficients serve both kernels, while the
Dirichlet character factorization enters only in transferring GRH. -/
structure CyclotomicGMLiterature : Prop where
  zero_bound : ∀ d : ℕ, [NeZero d] → Odd d → 1 < d → (∀ i : CyclotomicGMZero d,
    (cyclotomicGMOrdinate i).re = 1/2) → ∃ B : ℝ,
      HasSum (fun i : CyclotomicGMZero d => 1 / ‖cyclotomicGMOrdinate i * (cyclotomicGMOrdinate i+1)‖) B ∧ B ≤
      0.5375 * Real.log (cyclotomicAbsDiscriminant d : ℝ) - 1.0355 * (d.totient : ℝ) +
        5.3879 - 0.2635 * (cyclotomicRealPlaces d : ℝ)
  riemann : GMRiemannSource (@cyclotomicGMOrdinate 1)
  explicit_formula : ∀ N d : ℕ, [NeZero d] → Odd d → 1 < d → 1 < N → d.Coprime N →
    Nonempty (GMCyclotomicClassSource N d)

private noncomputable def gmCyclotomicClassAt (source : CyclotomicGMLiterature)
    (N d : ℕ) [NeZero d] (hodd : Odd d) (hN : 1 < N) (hcop : d.Coprime N) : GMCyclotomicClassSource N d := by
  by_cases hd : d = 1
  · subst d
    let localData : GMCyclotomicInertia 1 := ⟨fun _ => ⊥, fun _ => 1⟩
    have htheta (t : ℕ) : cyclotomicTheta N 1 t localData * ArithmeticFunction.vonMangoldt t =
        ArithmeticFunction.vonMangoldt t := by
      by_cases ht : IsPrimePow t
      · obtain ⟨p,j,hp,_,rfl⟩ := (isPrimePow_nat_iff _).mp ht
        rw [cyclotomic_theta_unramified N 1 localData hp hp.not_dvd_one, ite_eq_left Nat.modEq_one, one_mul]
      · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr ht, mul_zero]
    refine ⟨localData, 1, fun _ => 1, gmRiemannPole 0, gmRiemannPole (-1),
      gmRiemannRemainder N, by norm_num, fun _ => norm_one, ?_⟩
    simpa only [Nat.totient_one, Nat.cast_one, cyclotomicAbsDiscriminant_one, Real.log_one,
      cyclotomicClassDelta, ite_eq_left Nat.modEq_one] using source.riemann.toRational N hN _ htheta
  · have hd₀ : d ≠ 0 := NeZero.ne d
    exact Classical.choice (source.explicit_formula N d hodd (by omega) hN hcop)

private theorem gmCyclotomicMass (source : CyclotomicGMLiterature) (d : ℕ) [NeZero d]
    (hodd : Odd d) (hc : ∀ i : CyclotomicGMZero d, (cyclotomicGMOrdinate i).re = 1/2) :
    ∃ B : ℝ, HasSum (fun i : CyclotomicGMZero d =>
      1 / ‖cyclotomicGMOrdinate i * (cyclotomicGMOrdinate i+1)‖) B ∧ B ≤
      0.5375 * Real.log (cyclotomicAbsDiscriminant d : ℝ) - 1.0355 * (d.totient : ℝ) +
        5.3879 - 0.2635 * (cyclotomicRealPlaces d : ℝ) := by
  by_cases hd : d = 1
  · subst d
    obtain ⟨B,hB,hbound⟩ := source.riemann.zero_bound hc
    exact ⟨B,hB,hbound.trans (by norm_num [cyclotomicAbsDiscriminant_one, cyclotomicRealPlaces])⟩
  · have hd₀ : d ≠ 0 := NeZero.ne d
    exact source.zero_bound d hodd (by omega) hc

/-- Assemble all witnesses expected by Lemma 2 using the class defined by
N, with no choice of Dirichlet weights assigned to individual zeta zeros. -/
noncomputable def cyclotomicProgressionFormula_of_literature
    (source : CyclotomicGMLiterature) (N d : ℕ) [NeZero d]
    (hodd : Odd d) (hN : 1 < N) (hcop : d.Coprime N) :
    CyclotomicProgressionFormula N d (CyclotomicGMZero d) (DirichletCharacter ℂ d) := by
  classical
  let gm := gmCyclotomicClassAt source N d hodd hN hcop
  exact {
    characters := Finset.univ
    zeta := cyclotomicZetaProduct d
    conductor := DirichletCharacter.conductor
    conductorPositive := fun c => Nat.pos_of_ne_zero c.conductor_ne_zero
    conductorDivides := fun c _ => c.conductor_dvd_level
    primitiveCharacter := DirichletCharacter.primitiveCharacter
    primitive := fun c _ => c.primitiveCharacter_isPrimitive
    factorization := fun _ _ _ => rfl
    absDiscriminant := cyclotomicAbsDiscriminant d
    characterCount := cyclotomic_character_count d
    conductorDiscriminant := rfl
    zero := cyclotomicGMOrdinate
    nontrivial := cyclotomicGM_nontrivial
    epsilon := gm.epsilon
    unitCoefficients := gm.unitCoefficients
    summableMass := fun hc => by obtain ⟨_,hb,_⟩ := gmCyclotomicMass source d hodd hc; exact hb.summable
    realPlaces := cyclotomicRealPlaces d
    gm310 := fun hc => by
      obtain ⟨_,hb,hle⟩ := gmCyclotomicMass source d hodd hc
      exact hb.tsum_eq.trans_le hle
    theta := fun t => cyclotomicTheta N d t gm.localData
    weightRange := fun t => cyclotomic_theta_range N d t gm.localData
    unramified := fun _ _ hp hpd => cyclotomic_theta_unramified N d gm.localData hp hpd
    delta := cyclotomicClassDelta N d
    deltaRange := by unfold cyclotomicClassDelta; split <;> constructor <;> norm_num
    signatureTerm := gm.signature
    signatureRange := gm.signatureRange
    firstPole := gm.firstPole.re
    secondPole := gm.secondPole.re
    remainder := gm.remainder
    gm33 := gm.identities.gm33
    gm34 := gm.identities.gm34
    gm35 := gm.identities.gm35
    gm43 := gm.identities.gm43 }

end OnePlusThree

module
public import OnePlusThree.R3ZeroMass
public import OnePlusThree.RHSource
public import OnePlusThree.APWeighted
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

public section
namespace OnePlusThree

private theorem r3_endpoint_exp_twenty : (2 : ℝ)^20 ≤ Real.exp 20 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.exp_one_gt_two.le 20
  rw [← Real.exp_nat_mul] at h
  norm_num at h ⊢
  exact h

/-- Left endpoint of the normalized secondary error in Lemma 2. -/
theorem r3_progression_endpoint_scalar :
    (3 * 42.83 + 10 + 30 / 42.83 : ℝ) ≤ Real.exp (42.83 / 2) / 4000 := by
  have h := r3_endpoint_exp_twenty.trans (Real.exp_le_exp.mpr (by norm_num : (20:ℝ) ≤ 42.83/2))
  norm_num at h
  linarith


theorem r3_progression_secondary_and_replacement {L N logd zeroSum pole gammaTerm remainder
    replacement : ℝ} (hL : 42.83 ≤ L) (hN : 1 ≤ N)
    (hd : logd ≤ L / 2) (hzero : zeroSum ≤ 0.26975 * L)
    (hpole : |pole| ≤ 2 * zeroSum + 7)
    (hgamma : |gammaTerm| ≤ (logd + 4) / N)
    (hrem : |remainder| ≤ 3 * L + 3)
    (hrepl : |replacement| ≤ (3 / 2 : ℝ) * L ^ 2 / Real.log 2) :
    |pole + gammaTerm + remainder + replacement| ≤ 3 * L ^ 2 + 10 * L + 30 := by
  have hLpos : 0 < L := by linarith
  have hquot : (logd + 4) / N ≤ L / 2 + 4 := by
    apply (div_le_iff₀ (show 0 < N by linarith)).mpr
    nlinarith [mul_nonneg (show 0 ≤ N - 1 by linarith)
      (show 0 ≤ L / 2 + 4 by linarith)]
  have hlog2 : 1 / 2 ≤ Real.log (2 : ℝ) := by linarith [Real.log_two_gt_d9]
  have hsq : (3 / 2 : ℝ) * L ^ 2 / Real.log 2 ≤ 3 * L ^ 2 := by
    apply (div_le_iff₀ (show 0 < Real.log (2 : ℝ) by linarith)).mpr
    nlinarith [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hlog2)]
  linarith [abs_add_le pole gammaTerm, abs_add_le (pole + gammaTerm) remainder,
    abs_add_le (pole + gammaTerm + remainder) replacement]

/-- The endpoint supplied by the numerical certificate propagates to the
entire half-line by the tangent inequality for exp. -/
theorem r3_progression_secondary_halfline {L : ℝ} (hL : 42.83 ≤ L)
    (hendpoint : (3 * 42.83 + 10 + 30 / 42.83 : ℝ) ≤ Real.exp (42.83 / 2) / 4000) :
    3 * L ^ 2 + 10 * L + 30 ≤ L * Real.exp (L / 2) / 4000 := by
  have hLpos : 0 < L := by linarith
  have hfrac : 30 / L ≤ (30 / 42.83 : ℝ) := by
    apply (div_le_iff₀ hLpos).mpr
    linarith
  have hmajor : 3 * L + 10 + 30 / L ≤
      (3 * 42.83 + 10 + 30 / 42.83 : ℝ) * (1 + (L - 42.83) / 2) := by
    linarith
  have hfirst := mul_le_mul_of_nonneg_right hendpoint
    (show 0 ≤ 1 + (L - 42.83) / 2 by linarith)
  have hexp : 1 + (L - 42.83) / 2 ≤ Real.exp ((L - 42.83) / 2) := by
    linarith [Real.add_one_le_exp ((L - 42.83) / 2)]
  have hsecond := mul_le_mul_of_nonneg_left hexp
    (show 0 ≤ Real.exp (42.83 / 2) / 4000 by positivity)
  have hprod : Real.exp (42.83 / 2) * Real.exp ((L - 42.83) / 2) = Real.exp (L / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have htotal : 3 * L + 10 + 30 / L ≤ Real.exp (L / 2) / 4000 := by
    linarith
  have hclear := mul_le_mul_of_nonneg_right htotal hLpos.le
  field_simp [ne_of_gt hLpos] at hclear ⊢
  nlinarith

/-- Final error in Lemma 2 from the zero-sum contribution, the additive
secondary allowance, and the single numerical endpoint. -/
theorem r3_progression_final_error {A main L N zeroError secondaryError : ℝ}
    (hN : 0 < N) (hlog : L = Real.log N) (hL : 42.83 ≤ L)
    (hdecomp : A - main = zeroError + secondaryError)
    (hzero : |zeroError| ≤ 0.26975 * L * Real.sqrt N)
    (hsecondary : |secondaryError| ≤ 3 * L ^ 2 + 10 * L + 30)
    (hendpoint : (3 * 42.83 + 10 + 30 / 42.83 : ℝ) ≤ Real.exp (42.83 / 2) / 4000) :
    |A - main| ≤ 0.27 * L * Real.sqrt N := by
  have h := r3_progression_secondary_halfline hL hendpoint
  rw [Real.exp_half, hlog, Real.exp_log hN] at h
  rw [hlog] at hzero hsecondary ⊢
  rw [hdecomp]
  linarith [abs_add_le zeroError secondaryError]

/-- The progression bound in prime-power coordinates.  The explicit-formula
inputs concern the Frobenius-weighted mass.  The conclusion concerns the
ordinary mass after the ramified-prime and coprimality corrections. -/
theorem r3_progression_bound_of_prime_power_formula {N d : ℕ} (hN : N ≠ 0)
    (hL : 42.83 ≤ Real.log N) (hd : Real.log (d : ℝ) ≤ Real.log N / 2)
    (bases : Finset ℕ) (hcontains : d.primeFactors ∪ N.primeFactors ⊆ bases)
    (raw ordinary : ℕ → ℕ → ℝ)
    (hagree : ∀ p ∈ bases, p ∉ d.primeFactors ∪ N.primeFactors → raw p = ordinary p)
    (hraw : ∀ p ∈ d.primeFactors ∪ N.primeFactors, ∀ j, raw p j ∈ Set.Icc (0 : ℝ) 1)
    (hordinary : ∀ p ∈ d.primeFactors ∪ N.primeFactors, ∀ j, ordinary p j ∈ Set.Icc (0 : ℝ) 1)
    (zeroSum zeroError pole gammaTerm remainder : ℝ)
    (hformula : (∑ p ∈ bases, progressionPrimePowerMass N p (raw p)) -
        (N : ℝ) / (2 * (Nat.totient d : ℝ)) = zeroError + pole + gammaTerm + remainder)
    (hzeroSum : zeroSum ≤ 0.26975 * Real.log N)
    (hzero : |zeroError| ≤ zeroSum * Real.sqrt N)
    (hpole : |pole| ≤ 2 * zeroSum + 7)
    (hgamma : |gammaTerm| ≤ (Real.log d + 4) / N)
    (hrem : |remainder| ≤ 3 * Real.log N + 3)
    (hendpoint : (3 * 42.83 + 10 + 30 / 42.83 : ℝ) ≤ Real.exp (42.83 / 2) / 4000) :
    |(∑ p ∈ bases, progressionPrimePowerMass N p (ordinary p)) -
        (N : ℝ) / (2 * (Nat.totient d : ℝ))| ≤ 0.27 * Real.log N * Real.sqrt N := by
  have hrepl := progression_change_coefficients hN hd bases hcontains raw ordinary hagree hraw
    hordinary
  rw [abs_sub_comm] at hrepl
  have hsecondary := r3_progression_secondary_and_replacement hL
    (show (1 : ℝ) ≤ N by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)
    hd hzeroSum hpole hgamma hrem hrepl
  apply r3_progression_final_error (N := (N : ℝ)) (zeroError := zeroError)
    (secondaryError := pole + gammaTerm + remainder +
      ((∑ p ∈ bases, progressionPrimePowerMass N p (ordinary p)) -
        ∑ p ∈ bases, progressionPrimePowerMass N p (raw p)))
    (by exact_mod_cast Nat.pos_of_ne_zero hN) rfl hL
  · linarith only [hformula]
  · exact hzero.trans (mul_le_mul_of_nonneg_right hzeroSum (Real.sqrt_nonneg _))
  · exact hsecondary
  · exact hendpoint


/-- Raw integrated explicit formula and completed logarithmic derivative used by the
new manuscript, with a separate source for the trivial extension. -/
structure R3CyclotomicLiterature : Prop where
  riemann : GMRiemannIdentities (@cyclotomicGMOrdinate 1)
  explicit_formula : ∀ N d : ℕ, [NeZero d] → Odd d → 1 < d → 1 < N → d.Coprime N →
    Nonempty (GMCyclotomicClassSource N d)
  completed : ∀ d : ℕ, [NeZero d] → Odd d → R3CompletedZetaSource
    (cyclotomicZetaProduct d) (@cyclotomicGMOrdinate d) (d.totient : ℝ)
    (Real.log (cyclotomicAbsDiscriminant d : ℝ))

private noncomputable def r3GMCyclotomicClassAt (source : R3CyclotomicLiterature)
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


theorem r3_progression_lemma {N d : ℕ} (source : R3CyclotomicLiterature) (hGRH : PrimitiveDirichletGRH)
    (hL : 42.83 ≤ Real.log N) (hodd : Odd d) (hlevel : (d : ℝ) ≤ Real.sqrt N) (hcop : d.Coprime N) :
    |(∑ t ∈ Finset.range N,
      (if d ∣ N - t ∧ t.Coprime N then 1 - (t : ℝ) / N else 0) *
        ArithmeticFunction.vonMangoldt t) - (N : ℝ) / (2 * (d.totient : ℝ))| ≤
      0.27 * Real.log N * Real.sqrt N := by
  classical
  have htwo : 2 ≤ N := by
    by_contra! h
    rcases (show N = 0 ∨ N = 1 by omega) with h | h <;> subst N <;> norm_num at hL
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd : 0 < d := by obtain ⟨k, hk⟩ := hodd; omega
  let _ : NeZero d := ⟨hd.ne'⟩
  let gm := r3GMCyclotomicClassAt source N d hodd htwo hcop
  let theta (t : ℕ) := cyclotomicTheta N d t gm.localData
  have hweights (t : ℕ) : theta t ∈ Set.Icc (0 : ℝ) 1 := cyclotomic_theta_range N d t gm.localData
  have hdelta : cyclotomicClassDelta N d ∈ Set.Icc (0 : ℝ) 1 := by
    unfold cyclotomicClassDelta; split <;> constructor <;> norm_num
  have hdegree : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hdegreeOne : (1 : ℝ) ≤ d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hlogd := modulus_log_le_half_log hN hd hlevel
  have hdisc := log_discriminant_le_of_conductors
    (Finset.univ : Finset (DirichletCharacter ℂ d)) DirichletCharacter.conductor
    (cyclotomic_character_count d) (rfl : cyclotomicAbsDiscriminant d = _) (fun c _ =>
      ⟨Nat.pos_of_ne_zero c.conductor_ne_zero, Nat.le_of_dvd hd c.conductor_dvd_level⟩)
  have hcritical (i : CyclotomicGMZero d) : (cyclotomicGMOrdinate i).re = 1/2 := by
    obtain ⟨_,ha,hb,hz,_⟩ := i.property
    exact critical_line_of_dirichlet_factors (Finset.univ : Finset (DirichletCharacter ℂ d))
      (cyclotomicZetaProduct d) cyclotomicPrimitiveL (fun _ _ _ => rfl)
      (fun c _ => @hGRH c.conductor ⟨c.conductor_ne_zero⟩ c.primitiveCharacter c.primitiveCharacter_isPrimitive)
      ha hb hz
  have hDelta : 0 < cyclotomicAbsDiscriminant d := Finset.prod_pos fun c _ => Nat.pos_of_ne_zero c.conductor_ne_zero
  have hmass := r3_uniform_zero_mass (source.completed d hodd) hcritical hodd
    (Real.log_nonneg (by exact_mod_cast hDelta : (1 : ℝ) ≤ cyclotomicAbsDiscriminant d)) hdisc hlogd hL
  have hfirst := gm_first_pole_from_identity (@cyclotomicGMOrdinate d) gm.epsilon theta
    hdegreeOne hcritical gm.unitCoefficients hmass.1 (fun k => (hweights k).1)
    (fun k => (hweights k).2) hdelta.1 hdelta.2
    gm.signatureRange.1 gm.signatureRange.2 gm.identities.gm33
  have hsecond := gm_second_pole_from_estimate hN hdegree hdisc hdelta.1
    hdelta.2 gm.identities.gm34
  have hremainder := gm_archimedean_bound (by exact_mod_cast htwo : (2 : ℝ) ≤ N)
    (by linarith : 1 ≤ Real.log (N : ℝ)) hdegreeOne gm.signatureRange.1
    gm.signatureRange.2 hdelta.1 hdelta.2 gm.identities.gm35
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
  apply r3_progression_bound_of_prime_power_formula hNnat hL hlogd _ hcontains
    (fun p j => theta (p^j)) (progressionResidueCoefficient N d) _ _ _
    ((∑' i, 1 / ‖(@cyclotomicGMOrdinate d) i * ((@cyclotomicGMOrdinate d) i + 1)‖) / (d.totient : ℝ))
    (-(∑' i, gm.epsilon i * ((N : ℝ) : ℂ) ^ (@cyclotomicGMOrdinate d) i /
      ((@cyclotomicGMOrdinate d) i * ((@cyclotomicGMOrdinate d) i + 1))).re / (d.totient : ℝ))
    (-gm.firstPole.re / (d.totient : ℝ)) (gm.secondPole.re / ((d.totient : ℝ) * N))
    (gm.remainder / ((d.totient : ℝ) * N)) _ hmass.2 _ _ _ _ r3_progression_endpoint_scalar
  · intro p hp hexc
    exact progression_unramified_agreement hNnat hd.ne' (Finset.mem_filter.mp hp).2 hexc _
      (cyclotomic_theta_unramified N d gm.localData (Finset.mem_filter.mp hp).2)
  · intro p _ j
    exact hweights _
  · intro p _ j
    exact progression_residue_coefficient_range N d p j
  · have hraw := gm.identities.gm43
    rw [progression_integrated_frobenius_mass hNnat theta, ← mul_assoc] at hraw
    have hformula := (eq_div_iff hdegreeN.ne').mpr ((mul_comm _ _).trans hraw)
    have hzero := (div_eq_iff hN.ne').mp
      (integrated_zero_series_normalization hN (@cyclotomicGMOrdinate d) gm.epsilon)
    rw [hformula, hzero]
    field_simp [hdegree.ne', hN.ne']
    ring
  · rw [abs_div, abs_neg, abs_of_pos hdegree]
    have h := (Complex.abs_re_le_norm _).trans (critical_line_zero_sum hN (@cyclotomicGMOrdinate d)
      gm.epsilon hcritical gm.unitCoefficients hmass.1)
    exact (div_le_div_of_nonneg_right h hdegree.le).trans_eq (by ring)
  · simpa only [abs_div, abs_neg, abs_of_pos hdegree] using hfirst
  · simpa only [abs_div, abs_of_pos hdegreeN] using hsecond
  · simpa only [abs_div, abs_of_pos hdegreeN] using hremainder


theorem r3_paperProgressionEstimate (source : R3CyclotomicLiterature) (hGRH : PrimitiveDirichletGRH)
    {N : ℕ} (hL : 42.83 ≤ Real.log N) : PaperProgressionEstimate N := by
  intro d hd hlevel hcop
  rw [paperProgressionMass_eq_vonMangoldt]
  exact r3_progression_lemma source hGRH hL hd hlevel hcop

end OnePlusThree


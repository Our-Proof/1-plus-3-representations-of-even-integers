module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

public section

open scoped BigOperators

namespace OnePlusThree

/-- Replacing the coefficient at each power of one prime costs at most log N.
The exponents are 1 through the integer logarithm, so a possible endpoint
`p ^ j = N` is included with its exact zero weight. -/
theorem progression_prime_chain_loss {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0)
    (difference : ℕ → ℝ) (hcoeff : ∀ j, |difference j| ≤ 1) :
    |∑ i ∈ Finset.range (Nat.log p N),
      (1 - ((p ^ (i + 1) : ℕ) : ℝ) / N) * Real.log p * difference (i + 1)| ≤
        Real.log N := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hpR.le
  calc
    _ ≤ ∑ i ∈ Finset.range (Nat.log p N),
        |(1 - ((p ^ (i + 1) : ℕ) : ℝ) / N) * Real.log p * difference (i + 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (Nat.log p N), Real.log p := by
      apply Finset.sum_le_sum
      intro i hi
      have hpow := Nat.pow_le_of_le_log (b := p) hN (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
      have hquot : ((p ^ (i + 1) : ℕ) : ℝ) / N ≤ 1 := by
        apply (div_le_iff₀ hNpos).mpr
        simpa using (show ((p ^ (i + 1) : ℕ) : ℝ) ≤ N by exact_mod_cast hpow)
      have hweight : 0 ≤ 1 - ((p ^ (i + 1) : ℕ) : ℝ) / N := sub_nonneg.mpr hquot
      have hle : 1 - ((p ^ (i + 1) : ℕ) : ℝ) / N ≤ 1 := by
        linarith [div_nonneg (Nat.cast_nonneg (p ^ (i + 1)) (α := ℝ)) hNpos.le]
      rw [abs_mul, abs_of_nonneg (mul_nonneg hweight hlog)]
      exact (mul_le_mul_of_nonneg_left (hcoeff _) (mul_nonneg hweight hlog)).trans
        (by simpa using mul_le_mul_of_nonneg_right hle hlog)
    _ = Real.log ((p : ℝ) ^ Nat.log p N) := by simp [Real.log_pow]
    _ ≤ _ := by
      apply Real.log_le_log (pow_pos (lt_trans zero_lt_one hpR) _)
      exact_mod_cast Nat.pow_log_le_self p hN

/-- Counting distinct prime factors by their contribution to log n. -/
theorem progression_prime_count_log (n : ℕ) :
    (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log n := by
  rw [Real.log_nat_eq_sum_factorization n]
  simp only [Finsupp.sum, Nat.support_factorization]
  calc
    _ = ∑ _p ∈ n.primeFactors, Real.log 2 := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hprime, hdvd, hn⟩ := Nat.mem_primeFactors.mp hp
      have hv : (1 : ℝ) ≤ n.factorization p := by
        exact_mod_cast hprime.factorization_pos_of_dvd hn hdvd
      have hlog : Real.log 2 ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hprime.two_le)
      exact hlog.trans (by
        simpa using mul_le_mul_of_nonneg_right hv
          (Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hprime.one_lt.le)))

/-- All ramified bases and all bases dividing N, counted once even on overlap. -/
theorem progression_exceptional_bases {d N : ℕ} (hN : N ≠ 0)
    (hd : Real.log (d : ℝ) ≤ Real.log N / 2) (loss : ℕ → ℝ)
    (hchain : ∀ p ∈ d.primeFactors ∪ N.primeFactors, |loss p| ≤ Real.log N) :
    |∑ p ∈ d.primeFactors ∪ N.primeFactors, loss p| ≤
        (3 / 2 : ℝ) * (Real.log N) ^ 2 / Real.log 2 := by
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)
  have hcount := Finset.card_union_le d.primeFactors N.primeFactors
  have hcountR : ((d.primeFactors ∪ N.primeFactors).card : ℝ) ≤
      (d.primeFactors.card : ℝ) + (N.primeFactors.card : ℝ) := by exact_mod_cast hcount
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hcardlog := mul_le_mul_of_nonneg_right hcountR hlog2.le
  have hbound : ((d.primeFactors ∪ N.primeFactors).card : ℝ) * Real.log 2 ≤
      (3 / 2 : ℝ) * Real.log N := by
    linarith [progression_prime_count_log d, progression_prime_count_log N]
  calc
    _ ≤ ∑ p ∈ d.primeFactors ∪ N.primeFactors, |loss p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ d.primeFactors ∪ N.primeFactors, Real.log N := Finset.sum_le_sum hchain
    _ = ((d.primeFactors ∪ N.primeFactors).card : ℝ) * Real.log N := by simp
    _ ≤ _ := by
      apply (le_div_iff₀ hlog2).mpr
      nlinarith [mul_le_mul_of_nonneg_right hbound hlog]

/-- The triangular prime-power mass of a fixed base with prescribed coefficients. -/
@[expose] noncomputable def progressionPrimePowerMass (N p : ℕ) (coeff : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (Nat.log p N),
    (1 - ((p ^ (i + 1) : ℕ) : ℝ) / N) * Real.log p * coeff (i + 1)

/-- The ordinary residue-class coefficient at a prime power. -/
@[expose] noncomputable def progressionResidueCoefficient (N d p j : ℕ) : ℝ :=
  if Nat.ModEq d (p ^ j) N ∧ (p ^ j).Coprime N then 1 else 0

theorem progression_residue_coefficient_range (N d p j : ℕ) :
    progressionResidueCoefficient N d p j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold progressionResidueCoefficient
  split <;> constructor <;> norm_num

/-- Off the prime divisors of dN the unramified Frobenius formula agrees
with the actual residue-class coefficient after the coprimality filter. -/
theorem progression_unramified_agreement {N d p : ℕ} (hN : N ≠ 0) (hd : d ≠ 0)
    (hp : p.Prime) (hgood : p ∉ d.primeFactors ∪ N.primeFactors)
    (raw : ℕ → ℝ)
    (hunramified : ¬ p ∣ d → ∀ j, raw j = if Nat.ModEq d (p ^ j) N then 1 else 0) :
    raw = progressionResidueCoefficient N d p := by
  have hpd : ¬ p ∣ d := fun h =>
    hgood (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp, h, hd⟩))
  have hpN : ¬ p ∣ N := fun h =>
    hgood (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp, h, hN⟩))
  funext j
  have hcop : (p ^ j).Coprime N := (hp.coprime_iff_not_dvd.mpr hpN).pow_left j
  rw [hunramified hpd j]
  unfold progressionResidueCoefficient
  by_cases hres : Nat.ModEq d (p ^ j) N
  · rw [ite_eq_left hres, ite_eq_left ⟨hres, hcop⟩]
  · rw [ite_eq_right hres, ite_eq_right (fun h => hres h.1)]

/-- Passage from Frobenius coefficients to ordinary residue coefficients.
At all primes outside the exceptional set, the coefficients coincide.
On the exceptional set, each is between zero and one. -/
theorem progression_change_coefficients {N d : ℕ} (hN : N ≠ 0)
    (hd : Real.log (d : ℝ) ≤ Real.log N / 2) (bases : Finset ℕ)
    (hcontains : d.primeFactors ∪ N.primeFactors ⊆ bases)
    (raw ordinary : ℕ → ℕ → ℝ)
    (hagree : ∀ p ∈ bases, p ∉ d.primeFactors ∪ N.primeFactors → raw p = ordinary p)
    (hraw : ∀ p ∈ d.primeFactors ∪ N.primeFactors, ∀ j, raw p j ∈ Set.Icc (0 : ℝ) 1)
    (hordinary : ∀ p ∈ d.primeFactors ∪ N.primeFactors, ∀ j, ordinary p j ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ p ∈ bases, progressionPrimePowerMass N p (raw p)) -
      ∑ p ∈ bases, progressionPrimePowerMass N p (ordinary p)| ≤
      (3 / 2 : ℝ) * (Real.log N) ^ 2 / Real.log 2 := by
  rw [← Finset.sum_sub_distrib]
  have hrestrict := Finset.sum_subset (f := fun p =>
      progressionPrimePowerMass N p (raw p) - progressionPrimePowerMass N p (ordinary p))
      hcontains (fun p hp hout => by rw [hagree p hp hout, sub_self])
  rw [← hrestrict]
  apply progression_exceptional_bases hN hd
  intro p hp
  have hprime : p.Prime := by
    rcases Finset.mem_union.mp hp with h | h <;> exact (Nat.mem_primeFactors.mp h).1
  unfold progressionPrimePowerMass
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  apply progression_prime_chain_loss hprime hN (fun j => raw p j - ordinary p j)
  intro j
  rcases hraw p hp j with ⟨h₁, h₂⟩
  rcases hordinary p hp j with ⟨h₃, h₄⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Combining (2.2) with the loss at the exceptional base primes. -/
theorem progression_secondary_and_replacement {L N logd zeroSum pole gammaTerm remainder
    replacement : ℝ} (hL : 42.83 ≤ L) (hN : 1 ≤ N)
    (hd : logd ≤ L / 2) (hzero : zeroSum ≤ 0.26875 * L)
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
theorem progression_secondary_halfline {L : ℝ} (hL : 42.83 ≤ L)
    (hendpoint : (3 * 42.83 + 10 + 30 / 42.83 : ℝ) ≤ Real.exp (42.83 / 2) / 800) :
    3 * L ^ 2 + 10 * L + 30 ≤ L * Real.exp (L / 2) / 800 := by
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
    (show 0 ≤ Real.exp (42.83 / 2) / 800 by positivity)
  have hprod : Real.exp (42.83 / 2) * Real.exp ((L - 42.83) / 2) = Real.exp (L / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have htotal : 3 * L + 10 + 30 / L ≤ Real.exp (L / 2) / 800 := by
    linarith
  have hclear := mul_le_mul_of_nonneg_right htotal hLpos.le
  field_simp [ne_of_gt hLpos] at hclear ⊢
  nlinarith

/-- Final error in Lemma 2 from the zero-sum contribution, the additive
secondary allowance, and the single numerical endpoint. -/
theorem progression_final_error {A main L N zeroError secondaryError : ℝ}
    (hN : 0 < N) (hlog : L = Real.log N) (hL : 42.83 ≤ L)
    (hdecomp : A - main = zeroError + secondaryError)
    (hzero : |zeroError| ≤ 0.26875 * L * Real.sqrt N)
    (hsecondary : |secondaryError| ≤ 3 * L ^ 2 + 10 * L + 30)
    (hendpoint : (3 * 42.83 + 10 + 30 / 42.83 : ℝ) ≤ Real.exp (42.83 / 2) / 800) :
    |A - main| ≤ 0.27 * L * Real.sqrt N := by
  have h := progression_secondary_halfline hL hendpoint
  rw [Real.exp_half, hlog, Real.exp_log hN] at h
  rw [hlog] at hzero hsecondary ⊢
  rw [hdecomp]
  linarith [abs_add_le zeroError secondaryError]

/-- The progression bound in prime-power coordinates.  The explicit-formula
inputs concern the Frobenius-weighted mass.  The conclusion concerns the
ordinary mass after the ramified-prime and coprimality corrections. -/
theorem progression_bound_of_prime_power_formula {N d : ℕ} (hN : N ≠ 0)
    (hL : 42.83 ≤ Real.log N) (hd : Real.log (d : ℝ) ≤ Real.log N / 2)
    (bases : Finset ℕ) (hcontains : d.primeFactors ∪ N.primeFactors ⊆ bases)
    (raw ordinary : ℕ → ℕ → ℝ)
    (hagree : ∀ p ∈ bases, p ∉ d.primeFactors ∪ N.primeFactors → raw p = ordinary p)
    (hraw : ∀ p ∈ d.primeFactors ∪ N.primeFactors, ∀ j, raw p j ∈ Set.Icc (0 : ℝ) 1)
    (hordinary : ∀ p ∈ d.primeFactors ∪ N.primeFactors, ∀ j, ordinary p j ∈ Set.Icc (0 : ℝ) 1)
    (zeroSum zeroError pole gammaTerm remainder : ℝ)
    (hformula : (∑ p ∈ bases, progressionPrimePowerMass N p (raw p)) -
        (N : ℝ) / (2 * (Nat.totient d : ℝ)) = zeroError + pole + gammaTerm + remainder)
    (hzeroSum : zeroSum ≤ 0.26875 * Real.log N)
    (hzero : |zeroError| ≤ zeroSum * Real.sqrt N)
    (hpole : |pole| ≤ 2 * zeroSum + 7)
    (hgamma : |gammaTerm| ≤ (Real.log d + 4) / N)
    (hrem : |remainder| ≤ 3 * Real.log N + 3)
    (hendpoint : (3 * 42.83 + 10 + 30 / 42.83 : ℝ) ≤ Real.exp (42.83 / 2) / 800) :
    |(∑ p ∈ bases, progressionPrimePowerMass N p (ordinary p)) -
        (N : ℝ) / (2 * (Nat.totient d : ℝ))| ≤ 0.27 * Real.log N * Real.sqrt N := by
  have hrepl := progression_change_coefficients hN hd bases hcontains raw ordinary hagree hraw
    hordinary
  rw [abs_sub_comm] at hrepl
  have hsecondary := progression_secondary_and_replacement hL
    (show (1 : ℝ) ≤ N by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN)
    hd hzeroSum hpole hgamma hrem hrepl
  apply progression_final_error (N := (N : ℝ)) (zeroError := zeroError)
    (secondaryError := pole + gammaTerm + remainder +
      ((∑ p ∈ bases, progressionPrimePowerMass N p (ordinary p)) -
        ∑ p ∈ bases, progressionPrimePowerMass N p (raw p)))
    (by exact_mod_cast Nat.pos_of_ne_zero hN) rfl hL
  · linarith only [hformula]
  · exact hzero.trans (mul_le_mul_of_nonneg_right hzeroSum (Real.sqrt_nonneg _))
  · exact hsecondary
  · exact hendpoint

/-- Finite change of coordinates from the von Mangoldt sum to prime bases
and positive exponents. It holds for every real weight, including weights
that vanish at the right endpoint. -/
theorem progression_sum_prime_powers {N : ℕ} (hN : N ≠ 0) (weight : ℕ → ℝ) :
    (∑ t ∈ Finset.range (N + 1), weight t * ArithmeticFunction.vonMangoldt t) =
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
        ∑ i ∈ Finset.range (Nat.log p N), weight (p ^ (i + 1)) * Real.log p := by
  classical
  have hfilter :
      (∑ t ∈ (Finset.range (N + 1)).filter IsPrimePow,
        weight t * ArithmeticFunction.vonMangoldt t) =
      ∑ t ∈ Finset.range (N + 1), weight t * ArithmeticFunction.vonMangoldt t := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht hout
    have hnot : ¬ IsPrimePow t := fun h => hout (Finset.mem_filter.mpr ⟨ht, h⟩)
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot, mul_zero]
  rw [← hfilter, Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun x _ => x.1 ^ (x.2 + 1))
  · rintro ⟨p, i⟩ h
    obtain ⟨hp, hi⟩ := Finset.mem_sigma.mp h
    have hprime := (Finset.mem_filter.mp hp).2
    have hpow := Nat.pow_le_of_le_log (b := p) hN (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpow),
      (isPrimePow_nat_iff _).mpr ⟨p, i + 1, hprime, Nat.succ_pos _, rfl⟩⟩
  · rintro ⟨p,i⟩ hpi ⟨q,j⟩ hqj heq
    change p ^ (i + 1) = q ^ (j + 1) at heq
    have hp := (Finset.mem_filter.mp (Finset.mem_sigma.mp hpi).1).2
    have hq := (Finset.mem_filter.mp (Finset.mem_sigma.mp hqj).1).2
    have hbase := congrArg Nat.minFac heq
    rw [hp.pow_minFac (Nat.succ_ne_zero _), hq.pow_minFac (Nat.succ_ne_zero _)] at hbase
    change p = q at hbase
    subst q
    have hij := Nat.succ.inj (Nat.pow_right_injective hp.two_le heq)
    subst j
    rfl
  · intro t ht
    obtain ⟨htN, htprime⟩ := Finset.mem_filter.mp ht
    have hbound := Nat.le_of_lt_succ (Finset.mem_range.mp htN)
    obtain ⟨p, hpt, k, _, hp, hk, hpow⟩ := (isPrimePow_nat_iff_bounded t).mp htprime
    cases k with
    | zero => omega
    | succ i =>
      refine ⟨⟨p, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨?_, hp⟩, ?_⟩, hpow⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hpt.trans hbound))
      · exact Finset.mem_range.mpr (Nat.le_log_of_pow_le hp.one_lt (hpow ▸ hbound))
  · rintro ⟨p,i⟩ h
    have hp := (Finset.mem_filter.mp (Finset.mem_sigma.mp h).1).2
    change weight (p ^ (i + 1)) * Real.log p =
      weight (p ^ (i + 1)) * ArithmeticFunction.vonMangoldt (p ^ (i + 1))
    rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero _),
      ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- Identification of the paper's A_d, in its original variable t, with the
ordinary residue-class mass in the explicit-formula comparison. -/
theorem progression_residue_mass_eq {N d : ℕ} (hN : N ≠ 0) :
    (∑ t ∈ Finset.range N,
      (if d ∣ N - t ∧ t.Coprime N then 1 - (t : ℝ) / N else 0) *
        ArithmeticFunction.vonMangoldt t) =
    ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
      progressionPrimePowerMass N p (progressionResidueCoefficient N d p) := by
  classical
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hreindex := progression_sum_prime_powers hN
    (fun t => if d ∣ N - t ∧ t.Coprime N then 1 - (t : ℝ) / N else 0)
  rw [Finset.sum_range_succ] at hreindex
  have hend : (if d ∣ N - N ∧ N.Coprime N then 1 - (N : ℝ) / N else 0) = 0 := by
    simp [div_self hNreal]
  rw [hend, zero_mul, add_zero] at hreindex
  rw [hreindex]
  apply Finset.sum_congr rfl
  intro p hp
  unfold progressionPrimePowerMass
  apply Finset.sum_congr rfl
  intro i hi
  have hpow := Nat.pow_le_of_le_log (b := p) hN (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
  unfold progressionResidueCoefficient
  by_cases h : d ∣ N - p ^ (i + 1) ∧ (p ^ (i + 1)).Coprime N
  · have hmod : Nat.ModEq d (p ^ (i + 1)) N ∧ (p ^ (i + 1)).Coprime N :=
      ⟨(Nat.modEq_iff_dvd' hpow).mpr h.1, h.2⟩
    rw [ite_eq_left h, ite_eq_left hmod, mul_one]
  · have hmod : ¬ (Nat.ModEq d (p ^ (i + 1)) N ∧ (p ^ (i + 1)).Coprime N) :=
      fun hm => h ⟨(Nat.modEq_iff_dvd' hpow).mp hm.1, hm.2⟩
    rw [ite_eq_right h, ite_eq_right hmod, mul_zero, zero_mul]

end OnePlusThree

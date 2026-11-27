module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace OnePlusThree

/-- The mass of the outcome in which precisely the primes in `chosen` are inserted. -/
noncomputable def insertionWeight (eligible chosen : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  (∏ p ∈ chosen, g p) * ∏ p ∈ eligible \ chosen, (1 - g p)

theorem insertionWeight_nonneg {eligible chosen : Finset ℕ} (hchosen : chosen ⊆ eligible)
    (g : ℕ → ℝ) (hzero : ∀ p ∈ eligible, 0 ≤ g p) (hone : ∀ p ∈ eligible, g p ≤ 1) :
    0 ≤ insertionWeight eligible chosen g :=
  mul_nonneg (Finset.prod_nonneg fun p hp => hzero p (hchosen hp))
    (Finset.prod_nonneg fun p hp => sub_nonneg.mpr (hone p (Finset.mem_sdiff.mp hp).1))

/-- Summing all outcomes containing the required primes leaves just their product. -/
theorem insertion_marginal (eligible required : Finset ℕ) (g : ℕ → ℝ)
    (hrequired : required ⊆ eligible) :
    (∑ chosen ∈ eligible.powerset,
      if required ⊆ chosen then insertionWeight eligible chosen g else 0) =
      ∏ p ∈ required, g p := by
  classical
  calc
    _ = ∑ chosen ∈ eligible.powerset, (∏ p ∈ chosen, g p) *
        ∏ p ∈ eligible \ chosen, (if p ∈ required then 0 else 1 - g p) := by
      apply Finset.sum_congr rfl
      intro chosen _
      by_cases hall : required ⊆ chosen
      · rw [if_pos hall, insertionWeight]
        congr 1
        apply Finset.prod_congr rfl
        intro p hp
        exact (if_neg (fun hr => (Finset.mem_sdiff.mp hp).2 (hall hr))).symm
      · obtain ⟨p, hr, hc⟩ : ∃ p ∈ required, p ∉ chosen := by
          by_contra hex
          apply hall
          intro p hp
          by_contra hn
          exact hex ⟨p, hp, hn⟩
        have hz : (∏ q ∈ eligible \ chosen,
            (if q ∈ required then 0 else 1 - g q)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hrequired hr, hc⟩) (by simp [hr])
        rw [if_neg hall, hz, mul_zero]
    _ = ∏ p ∈ eligible, (g p + (if p ∈ required then 0 else 1 - g p)) :=
      (Finset.prod_add g (fun p => if p ∈ required then 0 else 1 - g p) eligible).symm
    _ = _ := by
      symm
      apply Finset.prod_subset_one_on_sdiff hrequired
      · intro p hp
        simp [if_neg (Finset.mem_sdiff.mp hp).2]
      · intro p hp
        simp [hp]

/-- The finite product weights have total mass one. -/
theorem insertion_total_mass (eligible : Finset ℕ) (g : ℕ → ℝ) :
    ∑ chosen ∈ eligible.powerset, insertionWeight eligible chosen g = 1 := by
  simpa using insertion_marginal eligible ∅ g (Finset.empty_subset _)

private theorem squarefree_dvd_iff_subset {d m : ℕ} (hd : Squarefree d) (hm : m ≠ 0) :
    d ∣ m ↔ d.primeFactors ⊆ m.primeFactors := by
  simpa only [Nat.prod_primeFactors_of_squarefree hd] using
    (Nat.prod_primeFactors_dvd_iff (n := d) hm)

/-- The divisibility criterion behind (3.1). Primes of `d` dividing `N` must be inserted,
and the other primes of `d` must already divide the original complement. -/
theorem insertion_dvd_iff {N d m : ℕ} (hd : Squarefree d) (hN : N ≠ 0) (hm : m ≠ 0)
    (hcop : m.Coprime N) (chosen : Finset ℕ) (hchosen : chosen ⊆ N.primeFactors) :
    d ∣ m * ∏ p ∈ chosen, p ↔ d / d.gcd N ∣ m ∧ (d.gcd N).primeFactors ⊆ chosen := by
  have hp : ∀ p ∈ chosen, Nat.Prime p :=
    fun _ h => (Nat.mem_primeFactors.mp (hchosen h)).1
  have hprod : (∏ p ∈ chosen, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun p h => (hp p h).ne_zero)
  rw [squarefree_dvd_iff_subset hd (mul_ne_zero hm hprod), Nat.primeFactors_mul hm hprod,
    Nat.primeFactors_prod hp, squarefree_dvd_iff_subset
      (hd.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d N))) hm,
    Nat.primeFactors_div_gcd hd hN, Nat.primeFactors_gcd hd.ne_zero hN]
  constructor
  · intro hall
    constructor
    · intro p h
      obtain ⟨hdp, hnp⟩ := Finset.mem_sdiff.mp h
      exact (Finset.mem_union.mp (hall hdp)).resolve_right (fun hc => hnp (hchosen hc))
    · intro p h
      obtain ⟨hdp, hnp⟩ := Finset.mem_inter.mp h
      exact (Finset.mem_union.mp (hall hdp)).resolve_left (fun hm' =>
        Finset.disjoint_left.mp hcop.disjoint_primeFactors hm' hnp)
  · rintro ⟨hout, hin⟩ p hdp
    by_cases hnp : p ∈ N.primeFactors
    · exact Finset.mem_union.mpr (Or.inr (hin (Finset.mem_inter.mpr ⟨hdp, hnp⟩)))
    · exact Finset.mem_union.mpr (Or.inl (hout (Finset.mem_sdiff.mpr ⟨hdp, hnp⟩)))

/-- Divisible mass in the artificially completed sequence, the first equality in (3.1).
The indices may be restricted to the positive support of the original weights. -/
theorem completed_divisible_mass {N d : ℕ} (hd : Squarefree d) (hN : N ≠ 0)
    (eligible indices : Finset ℕ) (g weight : ℕ → ℝ) (complement : ℕ → ℕ)
    (heligible : eligible ⊆ N.primeFactors) (hrequired : (d.gcd N).primeFactors ⊆ eligible)
    (hm : ∀ t ∈ indices, complement t ≠ 0) (hcop : ∀ t ∈ indices, (complement t).Coprime N) :
    (∑ t ∈ indices, weight t * ∑ chosen ∈ eligible.powerset,
      if d ∣ complement t * ∏ p ∈ chosen, p then insertionWeight eligible chosen g else 0) =
      (∏ p ∈ (d.gcd N).primeFactors, g p) *
        ∑ t ∈ indices, (if d / d.gcd N ∣ complement t then weight t else 0) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hdiv : d / d.gcd N ∣ complement t
  · rw [if_pos hdiv, mul_comm (∏ p ∈ (d.gcd N).primeFactors, g p)]
    congr 1
    rw [← insertion_marginal eligible _ g hrequired]
    apply Finset.sum_congr rfl
    intro chosen hc
    simp [insertion_dvd_iff hd hN (hm t ht) (hcop t ht) chosen
      (Finset.Subset.trans (Finset.mem_powerset.mp hc) heligible), hdiv]
  · rw [if_neg hdiv, mul_zero]
    suffices (∑ chosen ∈ eligible.powerset,
        if d ∣ complement t * ∏ p ∈ chosen, p then insertionWeight eligible chosen g else 0) = 0 by
      rw [this, mul_zero]
    apply Finset.sum_eq_zero
    intro chosen hc
    simp [insertion_dvd_iff hd hN (hm t ht) (hcop t ht) chosen
      (Finset.Subset.trans (Finset.mem_powerset.mp hc) heligible), hdiv]

/-- On squarefree moduli the independent prime densities multiply to the inverse totient. -/
theorem insertion_density_totient {d : ℕ} (hd : Squarefree d) :
    (∏ p ∈ d.primeFactors, (((p - 1 : ℕ) : ℝ))⁻¹) = (d.totient : ℝ)⁻¹ := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hd,
    Nat.div_self (Nat.pos_of_ne_zero hd.ne_zero), one_mul, Nat.cast_prod,
    Finset.prod_inv_distrib]

/-- Multiplication by the inserted-prime density preserves the uniform progression error. -/
theorem completed_divisible_error {N d : ℕ} (hd : Squarefree d) (hN : N ≠ 0)
    (g : ℕ → ℝ) (mass main err : ℝ)
    (hzero : ∀ p ∈ (d.gcd N).primeFactors, 0 ≤ g p)
    (hone : ∀ p ∈ (d.gcd N).primeFactors, g p ≤ 1)
    (hprogress : |mass - main * ∏ p ∈ (d / d.gcd N).primeFactors, g p| ≤ err) :
    |(∏ p ∈ (d.gcd N).primeFactors, g p) * mass -
      main * ∏ p ∈ d.primeFactors, g p| ≤ err := by
  classical
  have hdisj : Disjoint (d.gcd N).primeFactors (d / d.gcd N).primeFactors := by
    rw [Nat.primeFactors_gcd hd.ne_zero hN, Nat.primeFactors_div_gcd hd hN]
    exact Finset.disjoint_left.mpr fun _ hi ho =>
      (Finset.mem_sdiff.mp ho).2 (Finset.mem_inter.mp hi).2
  have hunion : (d.gcd N).primeFactors ∪ (d / d.gcd N).primeFactors = d.primeFactors := by
    rw [Nat.primeFactors_gcd hd.ne_zero hN, Nat.primeFactors_div_gcd hd hN]
    ext p
    by_cases hp : p ∈ N.primeFactors <;> simp [hp]
  have hprod : (∏ p ∈ (d.gcd N).primeFactors, g p) *
      (∏ p ∈ (d / d.gcd N).primeFactors, g p) = ∏ p ∈ d.primeFactors, g p := by
    rw [← Finset.prod_union hdisj, hunion]
  rw [← hprod, show (∏ p ∈ (d.gcd N).primeFactors, g p) * mass -
    main * ((∏ p ∈ (d.gcd N).primeFactors, g p) * ∏ p ∈ (d / d.gcd N).primeFactors, g p) =
    (∏ p ∈ (d.gcd N).primeFactors, g p) *
      (mass - main * ∏ p ∈ (d / d.gcd N).primeFactors, g p) by ring,
    abs_mul, abs_of_nonneg (Finset.prod_nonneg hzero)]
  have hle : ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ g p) → (∀ p ∈ s, g p ≤ 1) →
      (∏ p ∈ s, g p) ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      intro h0 h1
      have hn : ∀ q ∈ s, 0 ≤ g q := fun q hq => h0 q (Finset.mem_insert_of_mem hq)
      have hu : ∀ q ∈ s, g q ≤ 1 := fun q hq => h1 q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hp]
      exact (mul_le_of_le_one_left (Finset.prod_nonneg hn)
        (h1 _ (Finset.mem_insert_self p s))).trans (ih hn hu)
  exact (mul_le_of_le_one_left (abs_nonneg _) (hle _ hzero hone)).trans hprogress

/-- Equation (3.1) with its arithmetic density: a progression estimate at the
coprime modulus gives the same error at the full squarefree modulus. -/
theorem completed_progression {N d : ℕ} (hd : Squarefree d) (hN : N ≠ 0)
    (eligible indices : Finset ℕ) (weight : ℕ → ℝ) (complement : ℕ → ℕ) (main err : ℝ)
    (heligible : eligible ⊆ N.primeFactors) (hrequired : (d.gcd N).primeFactors ⊆ eligible)
    (hm : ∀ t ∈ indices, complement t ≠ 0) (hcop : ∀ t ∈ indices, (complement t).Coprime N)
    (hprogress : |(∑ t ∈ indices, if d / d.gcd N ∣ complement t then weight t else 0) -
      main / ((d / d.gcd N).totient : ℝ)| ≤ err) :
    |(∑ t ∈ indices, weight t * ∑ chosen ∈ eligible.powerset,
      if d ∣ complement t * ∏ p ∈ chosen, p then
        insertionWeight eligible chosen (fun p => ((p - 1 : ℕ) : ℝ)⁻¹) else 0) -
      main / (d.totient : ℝ)| ≤ err := by
  rw [completed_divisible_mass hd hN _ _ _ _ _ heligible hrequired hm hcop]
  have hquot : Squarefree (d / d.gcd N) :=
    hd.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d N))
  have hbound : ∀ p ∈ (d.gcd N).primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
    intro p hp
    apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp hp).1.one_lt
  simpa only [div_eq_mul_inv, insertion_density_totient hd] using
    (completed_divisible_error hd hN (fun p => ((p - 1 : ℕ) : ℝ)⁻¹) _ main err
      (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hbound
      (by simpa only [div_eq_mul_inv, insertion_density_totient hquot] using hprogress))

end OnePlusThree

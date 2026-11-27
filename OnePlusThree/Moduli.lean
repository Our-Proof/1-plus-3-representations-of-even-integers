module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.List.Prime
public import Mathlib.Data.List.Sublists
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity

public section

open scoped BigOperators

namespace OnePlusThree

/-- Different sublists of distinct primes give different moduli. -/
theorem sieve_sublist_products_nodup (primes : List ℕ) (hn : primes.Nodup)
    (hp : ∀ p ∈ primes, Nat.Prime p) :
    (primes.sublists'.map List.prod).Nodup := by
  induction primes with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hnot, hnodup⟩ := List.nodup_cons.mp hn
    have hprime := hp p (by simp)
    have htail : ∀ r ∈ ps, Nat.Prime r := fun r hr => hp r (List.mem_cons_of_mem p hr)
    have h := ih hnodup htail
    rw [List.sublists'_cons, List.map_append]
    have heq : ((ps.sublists'.map (p :: ·)).map List.prod) =
        (ps.sublists'.map List.prod).map (p * ·) := by simp [List.map_map, Function.comp_def]
    rw [heq]
    apply h.append (h.map (mul_right_injective₀ hprime.ne_zero))
    intro n hn hm
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hn
    obtain ⟨d, _, hd⟩ := List.mem_map.mp hm
    have hdiv : p ∣ s.prod := hd ▸ Nat.dvd_mul_right p d
    have hsub := (List.mem_sublists'.mp hs).subset
    apply hnot
    apply hsub
    exact mem_list_primes_of_dvd_prod hprime.prime (fun r hr => (htail r (hsub hr)).prime) hdiv

/-- The retained modulus support and the sum of the retained-subset
indicators have exactly the same cardinality, including the empty subset. -/
theorem sieve_filtered_sublist_moduli_card (primes : List ℕ) (keep : List ℕ → Bool)
    (hn : primes.Nodup) (hp : ∀ p ∈ primes, Nat.Prime p) :
    (((primes.sublists'.filter keep).map List.prod).toFinset).card =
      (primes.sublists'.map (fun s => if keep s then 1 else 0)).sum := by
  have h := sieve_sublist_products_nodup primes hn hp
  have hsub := (List.filter_sublist (l := primes.sublists') (p := keep)).map List.prod
  rw [List.toFinset_card_of_nodup (h.sublist hsub), List.length_map]
  generalize primes.sublists' = sets
  induction sets with
  | nil => simp
  | cons s ss ih => cases hk : keep s <;> simp [hk, ih, Nat.add_comm]

/-- The modulus for a list of retained factors is bounded by the
exponential of its total logarithmic cost. -/
theorem sieve_factor_list_le_exp (factors : List ℕ) (cost : ℕ → ℕ) (h : ℝ)
    (hlog : ∀ p ∈ factors, Real.log p ≤ (cost p : ℝ) * h) :
    (factors.prod : ℝ) ≤ Real.exp (((factors.map cost).sum : ℝ) * h) := by
  induction factors with
  | nil => simp
  | cons p t ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, Nat.cast_mul, Nat.cast_add,
      add_mul, Real.exp_add]
    exact mul_le_mul (Real.le_exp_of_log_le (hlog p (by simp)))
      (ih (fun q hq => hlog q (List.mem_cons_of_mem _ hq)))
      (Nat.cast_nonneg _) (Real.exp_nonneg _)

/-- Converts the integer conclusion of rosser_cost_le_capacity into the
modulus bound used to count the lower and upper sieve supports. -/
theorem sieve_modulus_le_exp_capacity (factors : List ℕ) (cost : ℕ → ℕ) (k : ℕ) {h : ℝ}
    (hh : 0 ≤ h) (hlog : ∀ p ∈ factors, Real.log p ≤ (cost p : ℝ) * h)
    (hcap : (factors.map cost).sum ≤ k) : (factors.prod : ℝ) ≤ Real.exp ((k : ℝ) * h) := by
  apply (sieve_factor_list_le_exp factors cost h hlog).trans
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hcap) hh)

/-- Prime divisibility recovers each selected prime from the product, so
passing from retained subsets to supported moduli preserves their counts. -/
theorem sieve_prime_dvd_product_iff (factors : Finset ℕ) {q : ℕ} (hq : q.Prime)
    (hprime : ∀ p ∈ factors, Nat.Prime p) : q ∣ ∏ p ∈ factors, p ↔ q ∈ factors := by
  constructor
  · intro h
    obtain ⟨p, hp, hd⟩ := (hq.prime.dvd_finsetProd_iff (fun n : ℕ => n)).mp h
    rw [(Nat.prime_dvd_prime_iff_eq hq (hprime p hp)).mp hd]
    exact hp
  · exact Finset.dvd_prod_of_mem (fun n : ℕ => n)

theorem sieve_prime_subsets_eq_of_prod_eq {s t : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p)
    (heq : (∏ p ∈ s, p) = ∏ p ∈ t, p) : s = t := by
  ext q
  constructor
  · intro hq
    apply (sieve_prime_dvd_product_iff t (hs q hq) ht).mp
    rw [← heq]
    exact Finset.dvd_prod_of_mem (fun n : ℕ => n) hq
  · intro hq
    apply (sieve_prime_dvd_product_iff s (ht q hq) hs).mp
    rw [heq]
    exact Finset.dvd_prod_of_mem (fun n : ℕ => n) hq

/-- Every middle prime lies strictly above every prime used in the small
sieve product. This supplies the separation hypothesis for both ranges. -/
theorem sieve_prime_not_dvd_small_product (small : Finset ℕ) {q : ℕ} (hq : q.Prime)
    (hsmall : ∀ p ∈ small, Nat.Prime p) (hlt : ∀ p ∈ small, p < q) :
    ¬ q ∣ ∏ p ∈ small, p := by
  intro h
  exact (lt_irrefl q) (hlt q ((sieve_prime_dvd_product_iff small hq hsmall).mp h))

/-- A middle prime dividing a tagged modulus must be its tag, since every
other prime factor divides the small-prime product. -/
theorem sieve_modulus_tag {P q r d : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hqP : ¬ q ∣ P) (hdP : d ∣ P) (hdiv : q ∣ r * d) : q = r := by
  rcases hq.dvd_mul.mp hdiv with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hq hr).mp h
  · exact (hqP (dvd_trans h hdP)).elim

/-- The lower family and all tagged upper families count each modulus once. -/
theorem sieve_moduli_card (P : ℕ) (middle lower : Finset ℕ) (upper : ℕ → Finset ℕ)
    (hprime : ∀ q ∈ middle, Nat.Prime q)
    (hsep : ∀ q ∈ middle, ¬ q ∣ P)
    (hl : ∀ d ∈ lower, d ∣ P)
    (hu : ∀ q ∈ middle, ∀ d ∈ upper q, d ∣ P) :
    (lower ∪ middle.biUnion (fun q => (upper q).image (q * ·))).card =
      lower.card + ∑ q ∈ middle, (upper q).card := by
  classical
  have hdisj : Disjoint lower (middle.biUnion (fun q => (upper q).image (q * ·))) := by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨q, hq, hx⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
    exact hsep q hq (dvd_trans (Nat.dvd_mul_right q d) (hl _ hn))
  have hpair : (middle : Set ℕ).PairwiseDisjoint (fun q => (upper q).image (q * ·)) := by
    intro q hq r hr hne
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hn
    obtain ⟨b, hb, hbr⟩ := Finset.mem_image.mp hm
    apply hne
    apply sieve_modulus_tag (hprime q hq) (hprime r hr) (hsep q hq) (hu r hr b hb)
    rw [hbr, ← ha]
    exact Nat.dvd_mul_right q a
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair]
  congr 1
  exact Finset.sum_congr rfl fun q hq =>
    Finset.card_image_of_injective _ (mul_right_injective₀ (hprime q hq).ne_zero)

/-- The first alternative in the minimum in (4.3), also used with the
larger bound on the moduli in the half-line sieve. -/
theorem sieve_moduli_count_le (P cap : ℕ) (middle lower : Finset ℕ) (upper : ℕ → Finset ℕ)
    (hprime : ∀ q ∈ middle, Nat.Prime q)
    (hsep : ∀ q ∈ middle, ¬ q ∣ P)
    (hl : ∀ d ∈ lower, d ∣ P)
    (hu : ∀ q ∈ middle, ∀ d ∈ upper q, d ∣ P)
    (hlrange : ∀ d ∈ lower, d ∈ Finset.Icc 1 cap)
    (hurange : ∀ q ∈ middle, ∀ d ∈ upper q, q * d ∈ Finset.Icc 1 cap) :
    lower.card + ∑ q ∈ middle, (upper q).card ≤ cap := by
  classical
  rw [← sieve_moduli_card P middle lower upper hprime hsep hl hu]
  have hsub : lower ∪ middle.biUnion (fun q => (upper q).image (q * ·)) ⊆
      Finset.Icc 1 cap := by
    intro n hn
    rcases Finset.mem_union.mp hn with h | h
    · exact hlrange n h
    · obtain ⟨q, hq, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
      exact hurange q hq d hd
  simpa using Finset.card_le_card hsub

/-- Group the weighted upper supports by cost. Each bucket contributes at
most the certified prime count times its upper weight and support bound. -/
theorem sieve_cost_buckets (middle bins : Finset ℕ) (bin : ℕ → ℕ)
    (upper : ℕ → Finset ℕ) (weight weightBound : ℕ → ℝ)
    (count supportBound : ℕ → ℕ)
    (hmap : ∀ q ∈ middle, bin q ∈ bins)
    (hweight : ∀ q ∈ middle, weight q ≤ weightBound (bin q))
    (hnonneg : ∀ j ∈ bins, 0 ≤ weightBound j)
    (hsupport : ∀ q ∈ middle, (upper q).card ≤ supportBound (bin q))
    (hcount : ∀ j ∈ bins, (middle.filter (fun q => bin q = j)).card ≤ count j) :
    (∑ q ∈ middle, weight q * ((upper q).card : ℝ)) ≤
      ∑ j ∈ bins, (count j : ℝ) * (weightBound j * supportBound j) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_le_sum
  intro j hj
  calc
    _ ≤ ∑ _q ∈ middle.filter (fun q => bin q = j), weightBound j * (supportBound j : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hm, heq⟩ := Finset.mem_filter.mp hq
      apply mul_le_mul
      · simpa only [← heq] using hweight q hm
      · have hc := hsupport q hm
        rw [heq] at hc
        exact_mod_cast hc
      · positivity
      · exact hnonneg j hj
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hcount j hj
      · exact mul_nonneg (hnonneg j hj) (by positivity)

/-- The two independent bounds in (4.3) give the minimum, with the
factor 1/λ already included in the normalized weights. -/
theorem sieve_modulus_cost_min (middle : Finset ℕ) (lower : Finset ℕ) (upper : ℕ → Finset ℕ)
    (weight : ℕ → ℝ) (D bucketBound : ℝ)
    (hweight : ∀ q ∈ middle, weight q ≤ 1)
    (hcap : (lower.card : ℝ) + ∑ q ∈ middle, ((upper q).card : ℝ) ≤ D)
    (hbuckets : (∑ q ∈ middle, weight q * ((upper q).card : ℝ)) ≤ bucketBound) :
    (lower.card : ℝ) + (∑ q ∈ middle, weight q * ((upper q).card : ℝ)) ≤
      min D ((lower.card : ℝ) + bucketBound) := by
  apply le_min
  · apply le_trans _ hcap
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro q hq
    simpa using mul_le_mul_of_nonneg_right (hweight q hq) (Nat.cast_nonneg (α := ℝ) (upper q).card)
  · exact add_le_add le_rfl hbuckets

/-- Formula (4.3) with the original Richert weights and the common factor
1/λ outside the sum, in the form used by the closed-cell estimate. -/
theorem sieve_cost_raw_min (middle bins lower : Finset ℕ) (bin : ℕ → ℕ)
    (upper : ℕ → Finset ℕ) (weight weightBound : ℕ → ℝ) (count supportBound : ℕ → ℕ)
    {parameter D : ℝ} (hparam : 0 < parameter)
    (hunit : ∀ q ∈ middle, weight q ≤ parameter)
    (hcap : (lower.card : ℝ) + ∑ q ∈ middle, ((upper q).card : ℝ) ≤ D)
    (hmap : ∀ q ∈ middle, bin q ∈ bins)
    (hweight : ∀ q ∈ middle, weight q ≤ weightBound (bin q))
    (hnonneg : ∀ j ∈ bins, 0 ≤ weightBound j)
    (hsupport : ∀ q ∈ middle, (upper q).card ≤ supportBound (bin q))
    (hcount : ∀ j ∈ bins, (middle.filter (fun q => bin q = j)).card ≤ count j) :
    (lower.card : ℝ) + (∑ q ∈ middle, weight q * ((upper q).card : ℝ)) / parameter ≤
      min D ((lower.card : ℝ) +
        (∑ j ∈ bins, (count j : ℝ) * (weightBound j * supportBound j)) / parameter) := by
  have hscale : (∑ q ∈ middle, (weight q / parameter) * ((upper q).card : ℝ)) =
      (∑ q ∈ middle, weight q * ((upper q).card : ℝ)) / parameter := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => mul_right_comm _ _ _
  rw [← hscale]
  apply sieve_modulus_cost_min middle lower upper (fun q => weight q / parameter)
  · intro q hq
    exact (div_le_iff₀ hparam).mpr (by simpa using hunit q hq)
  · exact hcap
  · rw [hscale]
    exact div_le_div_of_nonneg_right (sieve_cost_buckets middle bins bin upper weight weightBound
      count supportBound hmap hweight hnonneg hsupport hcount) hparam.le

/-- The error incurred by one signed sieve supported on a finite set. -/
theorem sieve_abs_remainder (support : Finset ℕ) (coeff remainder : ℕ → ℝ) {E : ℝ}
    (hc : ∀ d ∈ support, |coeff d| ≤ 1)
    (he : ∀ d ∈ support, |remainder d| ≤ E) :
    |∑ d ∈ support, coeff d * remainder d| ≤ (support.card : ℝ) * E := by
  calc
    _ ≤ ∑ d ∈ support, |coeff d * remainder d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ support, E := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul]
      simpa using mul_le_mul (hc d hd) (he d hd) (abs_nonneg _) zero_le_one
    _ = _ := by simp

/-- Turn the two support counts of (4.3) into a bound for the signed
lower-sieve error minus the weighted sum of upper-sieve errors. -/
theorem sieve_signed_remainder (middle lower : Finset ℕ) (upper : ℕ → Finset ℕ)
    (lowerCoeff : ℕ → ℝ) (upperCoeff : ℕ → ℕ → ℝ) (remainder weight : ℕ → ℝ) {E : ℝ}
    (hl : ∀ d ∈ lower, |lowerCoeff d| ≤ 1)
    (hu : ∀ q ∈ middle, ∀ d ∈ upper q, |upperCoeff q d| ≤ 1)
    (hle : ∀ d ∈ lower, |remainder d| ≤ E)
    (hue : ∀ q ∈ middle, ∀ d ∈ upper q, |remainder (q * d)| ≤ E)
    (hw : ∀ q ∈ middle, 0 ≤ weight q) :
    |(∑ d ∈ lower, lowerCoeff d * remainder d) -
        ∑ q ∈ middle, weight q * ∑ d ∈ upper q, upperCoeff q d * remainder (q * d)| ≤
      ((lower.card : ℝ) + ∑ q ∈ middle, weight q * ((upper q).card : ℝ)) * E := by
  rw [add_mul, Finset.sum_mul]
  apply le_trans (b := |∑ d ∈ lower, lowerCoeff d * remainder d| +
    |∑ q ∈ middle, weight q * ∑ d ∈ upper q, upperCoeff q d * remainder (q * d)|)
  · simpa only [sub_eq_add_neg, abs_neg] using
      abs_add_le (∑ d ∈ lower, lowerCoeff d * remainder d)
        (-(∑ q ∈ middle, weight q * ∑ d ∈ upper q, upperCoeff q d * remainder (q * d)))
  apply add_le_add (sieve_abs_remainder _ _ _ hl hle)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro q hq
  rw [abs_mul, abs_of_nonneg (hw q hq), mul_assoc]
  exact mul_le_mul_of_nonneg_left (sieve_abs_remainder _ _ _ (hu q hq) (hue q hq)) (hw q hq)

end OnePlusThree

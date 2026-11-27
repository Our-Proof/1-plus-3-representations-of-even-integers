import OnePlusThree.Moments
import OnePlusThree.Product
import Mathlib.Tactic

open scoped BigOperators

namespace OnePlusThree

theorem r3Low_oddPrimes_nat (n : ℕ) :
    oddPrimesBefore (n : ℝ) = (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q) := by
  ext q
  simp only [mem_oddPrimesBefore, Finset.mem_filter, Finset.mem_range, Nat.cast_lt]

private theorem low_prod_compare (s : Finset ℕ) (f g : ℕ → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hg a (by simp))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
      ((hf a (by simp)).trans (hg a (by simp)))

theorem r3Low_primes_four : oddPrimesBefore 4 = {3} := by
  rw [show (4:ℝ) = (4:ℕ) by norm_num, r3Low_oddPrimes_nat]
  decide

theorem r3Low_primes_fourteen : oddPrimesBefore 14 = {3,5,7,11,13} := by
  rw [show (14:ℝ) = (14:ℕ) by norm_num, r3Low_oddPrimes_nat]
  decide

theorem r3Low_primes_thirtyEight : oddPrimesBefore 38 =
    {3,5,7,11,13,17,19,23,29,31,37} := by
  rw [show (38:ℝ) = (38:ℕ) by norm_num, r3Low_oddPrimes_nat]
  decide

theorem r3Low_primes_sixtySeven : oddPrimesBefore 67 =
    {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} := by
  rw [show (67:ℝ) = (67:ℕ) by norm_num, r3Low_oddPrimes_nat]
  decide

theorem r3Low_exact_volumes :
    tailSieveVolume 38 = 51765/262144 ∧
    tailSieveVolume 14 = 33/128 ∧ tailSieveVolume 4 = 1/2 ∧
    tailSieveVolume 67 = 1075901049/6174015488 := by
  unfold tailSieveVolume
  rw [r3Low_primes_four, r3Low_primes_fourteen, r3Low_primes_thirtyEight,
    r3Low_primes_sixtySeven]
  norm_num [Finset.prod_insert]

theorem r3Low_exact_supports :
    2^(oddPrimesBefore 38).card = 2048 ∧ 2^(oddPrimesBefore 14).card = 32 ∧
    2^(oddPrimesBefore 4).card = 2 ∧ 2^(oddPrimesBefore 67).card = 131072 := by
  rw [r3Low_primes_four, r3Low_primes_fourteen, r3Low_primes_thirtyEight,
    r3Low_primes_sixtySeven]
  decide

theorem r3Low_primes_subset {u v : ℝ} (h : u ≤ v) : oddPrimesBefore u ⊆ oddPrimesBefore v :=
  fun _ hp => mem_oddPrimesBefore.mpr
    ⟨(mem_oddPrimesBefore.mp hp).1.trans_le h, (mem_oddPrimesBefore.mp hp).2⟩

theorem r3Low_volume_antitone {u v : ℝ} (h : u ≤ v) : tailSieveVolume v ≤ tailSieveVolume u := by
  have hprod : (∏ q ∈ oddPrimesBefore v \ oddPrimesBefore u, (1 - 1 / ((q:ℝ)-1))) ≤ 1 := by
    conv_rhs => rw [show (1:ℝ) = ∏ _q ∈ oddPrimesBefore v \ oddPrimesBefore u, (1:ℝ) by simp]
    apply low_prod_compare
    · intro q hq
      have h3 : (3:ℝ) ≤ q := by exact_mod_cast (mem_oddPrimesBefore.mp (Finset.mem_sdiff.mp hq).1).2.2
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    · intro q hq
      have h3 : (3:ℝ) ≤ q := by exact_mod_cast (mem_oddPrimesBefore.mp (Finset.mem_sdiff.mp hq).1).2.2
      exact sub_le_self _ (div_nonneg (by norm_num) (by linarith))
  calc tailSieveVolume v =
      (∏ q ∈ oddPrimesBefore v \ oddPrimesBefore u, (1 - 1 / ((q:ℝ)-1))) * tailSieveVolume u := by
        symm
        exact Finset.prod_sdiff (r3Low_primes_subset h)
    _ ≤ 1 * tailSieveVolume u := mul_le_mul_of_nonneg_right hprod (tailSieveVolume_pos u).le
    _ = _ := one_mul _

theorem r3Low_sixth_moment (s : Finset ℕ) (g : ℕ → ℝ) (hc : s.card ≤ 6)
    (hg : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1/40) : rosserMoment s g 6 ≤ (1/40:ℝ)^6 := by
  by_cases h : s.card = 6
  · have hs : s.powersetCard 6 = {s} := by
      rw [← h, Finset.powersetCard_self]
    simp only [rosserMoment, hs, Finset.sum_singleton]
    calc (∏ p ∈ s, g p) ≤ ∏ _p ∈ s, (1/40:ℝ) :=
          low_prod_compare s _ _ (fun i hi => (hg i hi).1) (fun i hi => (hg i hi).2)
      _ = _ := by simp [h]
  · have hz := Finset.powersetCard_eq_empty.mpr (show s.card < 6 by omega)
    simp [rosserMoment, hz]

theorem r3Low_density_and_support {z : ℝ} (hz : z ≤ 67) :
    0.174262 < tailSieveVolume z - (1/40:ℝ)^6 ∧
    2^(oddPrimesBefore z).card ≤ (131072:ℕ) := by
  constructor
  · have hv := r3Low_volume_antitone hz
    rw [r3Low_exact_volumes.2.2.2] at hv
    linarith
  · rw [← r3Low_exact_supports.2.2.2]
    exact Nat.pow_le_pow_right (by decide) (Finset.card_le_card (r3Low_primes_subset hz))

theorem r3Low_full_density {z : ℝ} (hz : z ≤ 67) : 0.1742627 < tailSieveVolume z := by
  apply lt_of_lt_of_le _ (r3Low_volume_antitone hz)
  rw [r3Low_exact_volumes.2.2.2]
  norm_num

end OnePlusThree

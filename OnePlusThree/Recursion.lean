import OnePlusThree.Rosser
import OnePlusThree.Moduli
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace OnePlusThree

@[simp] theorem rosserVolume_nil {α : Type*} (density : α → ℝ) :
    rosserVolume density [] = 1 := rfl

@[simp] theorem rosserVolume_cons {α : Type*} (density : α → ℝ)
    (prime : α) (primes : List α) :
    rosserVolume density (prime :: primes) =
      (1 - density prime) * rosserVolume density primes := rfl

noncomputable def rosserUpperGap {α : Type*} (cost : α → ℕ) (density : α → ℝ)
    (capacity : ℕ) (primes : List α) : ℝ :=
  rosserMain cost density true capacity primes - rosserVolume density primes

noncomputable def rosserLowerGap {α : Type*} (cost : α → ℕ) (density : α → ℝ)
    (capacity : ℕ) (primes : List α) : ℝ :=
  rosserVolume density primes - rosserMain cost density false capacity primes

@[simp] theorem rosserUpperGap_nil {α : Type*} (cost : α → ℕ)
    (density : α → ℝ) (capacity : ℕ) :
    rosserUpperGap cost density capacity [] = 0 := by
  simp [rosserUpperGap, rosserMain_nil]

@[simp] theorem rosserLowerGap_nil {α : Type*} (cost : α → ℕ)
    (density : α → ℝ) (capacity : ℕ) :
    rosserLowerGap cost density capacity [] = 0 := by
  simp [rosserLowerGap, rosserMain_nil]

/-- Equation (4.4). If the largest prime fails its capacity test, the lost
contribution is its density times the volume before inserting it. -/
theorem rosserUpperGap_cons {α : Type*} (cost : α → ℕ) (density : α → ℝ)
    (capacity : ℕ) (prime : α) (primes : List α) :
    rosserUpperGap cost density capacity (prime :: primes) =
      rosserUpperGap cost density capacity primes +
        density prime * (if 3 * cost prime < capacity then
          rosserLowerGap cost density (capacity - cost prime) primes
          else rosserVolume density primes) := by
  unfold rosserUpperGap rosserLowerGap
  rw [rosserMain_cons, rosserVolume_cons]
  by_cases h : 3 * cost prime < capacity
  · simp [h, Nat.not_le.mpr h]
    ring
  · simp [h, Nat.le_of_not_gt h]
    ring

/-- Equation (4.5), in particular at every valid lower capacity.
The unchecked root always reverses the sign of the selected term. -/
theorem rosserLowerGap_cons {α : Type*} (cost : α → ℕ) (density : α → ℝ)
    (capacity : ℕ) (prime : α) (primes : List α) :
    rosserLowerGap cost density capacity (prime :: primes) =
      rosserLowerGap cost density capacity primes +
        density prime * rosserUpperGap cost density (capacity - cost prime) primes := by
  unfold rosserLowerGap rosserUpperGap
  rw [rosserMain_cons, rosserVolume_cons]
  simp
  ring

/-- A successful upper test leaves enough capacity for every possible
unchecked first choice in the lower recursion on the preceding primes. -/
theorem rosserUpperGap_valid_lower {α : Type*} (cost : α → ℕ) (capacity : ℕ)
    (prime : α) (primes : List α)
    (ordered : ∀ p ∈ primes, cost p ≤ cost prime) (passed : 3 * cost prime < capacity) :
    ∀ p ∈ primes, cost p ≤ capacity - cost prime := by
  intro p hp
  have := ordered p hp
  omega

theorem rosserVolume_bounds {α : Type*} (density : α → ℝ) (primes : List α)
    (probability : ∀ p ∈ primes, 0 ≤ density p ∧ density p ≤ 1) :
    0 ≤ rosserVolume density primes ∧ rosserVolume density primes ≤ 1 := by
  induction primes with
  | nil => simp
  | cons prime primes ih =>
    obtain ⟨hp, hp'⟩ := probability prime (by simp)
    obtain ⟨hv, hv'⟩ := ih (fun p h => probability p (List.mem_cons_of_mem _ h))
    rw [rosserVolume_cons]
    constructor
    · exact mul_nonneg (sub_nonneg.mpr hp') hv
    · calc
        (1 - density prime) * rosserVolume density primes ≤
            1 * rosserVolume density primes := by
                apply mul_le_mul_of_nonneg_right _ hv
                exact sub_le_self _ hp
        _ ≤ 1 := by simpa using hv'

/-- Nonnegative gaps for the actual Rosser sums, starting from an empty sieve. -/
theorem rosserGaps_nonneg {α : Type*} (cost : α → ℕ) (density : α → ℝ)
    (primes : List α) (probability : ∀ p ∈ primes, 0 ≤ density p ∧ density p ≤ 1) :
    ∀ k, 0 ≤ rosserUpperGap cost density k primes ∧
      0 ≤ rosserLowerGap cost density k primes := by
  induction primes with
  | nil => simp
  | cons prime primes ih =>
    have tailProb : ∀ p ∈ primes, 0 ≤ density p ∧ density p ≤ 1 :=
      fun p h => probability p (List.mem_cons_of_mem _ h)
    have hp := (probability prime (by simp)).1
    intro k
    constructor
    · rw [rosserUpperGap_cons]
      apply add_nonneg (ih tailProb k).1
      apply mul_nonneg hp
      split
      · exact (ih tailProb _).2
      · exact (rosserVolume_bounds density primes tailProb).1
    · rw [rosserLowerGap_cons]
      exact add_nonneg (ih tailProb k).2 (mul_nonneg hp (ih tailProb _).1)

theorem rosserVolume_append {α : Type*} (density : α → ℝ) (newPrimes oldPrimes : List α) :
    rosserVolume density (newPrimes ++ oldPrimes) =
      rosserVolume density newPrimes * rosserVolume density oldPrimes := by
  induction newPrimes with
  | nil => simp
  | cons prime primes ih => simp [ih, mul_assoc]

/-- Within a cost interval the current volume is bounded by its value at entry. -/
theorem rosserVolume_append_le {α : Type*} (density : α → ℝ) (newPrimes oldPrimes : List α)
    (newProb : ∀ p ∈ newPrimes, 0 ≤ density p ∧ density p ≤ 1)
    (oldProb : ∀ p ∈ oldPrimes, 0 ≤ density p ∧ density p ≤ 1) :
    rosserVolume density (newPrimes ++ oldPrimes) ≤ rosserVolume density oldPrimes := by
  rw [rosserVolume_append]
  simpa using mul_le_mul_of_nonneg_right (rosserVolume_bounds density newPrimes newProb).2
    (rosserVolume_bounds density oldPrimes oldProb).1

/-- On a failed upper test in one cost bin, substitute the initial volume.
This is the componentwise domination used to build the block operator in (4.6). -/
theorem rosserUpperGap_cons_le_bin {α : Type*} (cost : α → ℕ) (density : α → ℝ)
    (capacity : ℕ) (prime : α) (newPrimes oldPrimes : List α)
    (hp : 0 ≤ density prime)
    (newProb : ∀ p ∈ newPrimes, 0 ≤ density p ∧ density p ≤ 1)
    (oldProb : ∀ p ∈ oldPrimes, 0 ≤ density p ∧ density p ≤ 1) :
    rosserUpperGap cost density capacity (prime :: (newPrimes ++ oldPrimes)) ≤
      rosserUpperGap cost density capacity (newPrimes ++ oldPrimes) +
        density prime * (if 3 * cost prime < capacity then
          rosserLowerGap cost density (capacity - cost prime) (newPrimes ++ oldPrimes)
          else rosserVolume density oldPrimes) := by
  rw [rosserUpperGap_cons]
  by_cases h : 3 * cost prime < capacity
  · simp [h]
  · simp only [h, ite_false]
    exact add_le_add (le_refl _)
      (mul_le_mul_of_nonneg_left (rosserVolume_append_le density newPrimes oldPrimes
        newProb oldProb) hp)

/-- Each retained subset contributes one to the support count in (4.3). -/
def rosserSupportTerm {α : Type*} (cost : α → ℕ) (upper : Bool)
    (capacity : ℕ) (s : List α) : ℕ :=
  if rosserCoefficient cost upper capacity s = 0 then 0 else 1

def rosserSupportCount {α : Type*} (cost : α → ℕ) (upper : Bool)
    (capacity : ℕ) (primes : List α) : ℕ :=
  ((rosserSubsets primes).map (rosserSupportTerm cost upper capacity)).sum

/-- The actual integer moduli with nonzero Rosser coefficient. -/
def rosserModulusSupport (cost : ℕ → ℕ) (upper : Bool) (capacity : ℕ)
    (primes : List ℕ) : Finset ℕ :=
  (((rosserSubsets primes).filter (fun s => decide (rosserCoefficient cost upper capacity s ≠ 0))).map
    List.prod).toFinset

theorem rosserModulusSupport_card (cost : ℕ → ℕ) (upper : Bool) (capacity : ℕ)
    (primes : List ℕ) (distinct : primes.Nodup)
    (prime : ∀ p ∈ primes, Nat.Prime p) :
    (rosserModulusSupport cost upper capacity primes).card =
      rosserSupportCount cost upper capacity primes := by
  unfold rosserModulusSupport rosserSupportCount
  rw [rosserSubsets_eq_sublists, sieve_filtered_sublist_moduli_card primes _ distinct prime]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  by_cases h : rosserCoefficient cost upper capacity s = 0 <;> simp [rosserSupportTerm, h]

theorem rosserModulusSupport_mem {cost : ℕ → ℕ} {upper : Bool} {k d : ℕ} {primes : List ℕ}
    (hd : d ∈ rosserModulusSupport cost upper k primes) :
    ∃ s, s.Sublist primes ∧ rosserCoefficient cost upper k s ≠ 0 ∧ s.prod = d := by
  unfold rosserModulusSupport at hd
  rw [rosserSubsets_eq_sublists, List.mem_toFinset, List.mem_map] at hd
  obtain ⟨s, h, eq⟩ := hd
  obtain ⟨hs, hc⟩ := List.mem_filter.mp h
  exact ⟨s, List.mem_sublists'.mp hs, of_decide_eq_true hc, eq⟩

theorem rosserModulusSupport_dvd {cost : ℕ → ℕ} {upper : Bool} {k d : ℕ} {primes : List ℕ}
    (hd : d ∈ rosserModulusSupport cost upper k primes) : d ∣ primes.prod := by
  obtain ⟨s, hs, _, rfl⟩ := rosserModulusSupport_mem hd
  exact hs.prod_dvd_prod

theorem rosserModulusSupport_le_exp {cost : ℕ → ℕ} {upper : Bool} {k d : ℕ} {primes : List ℕ}
    {h : ℝ} (hh : 0 ≤ h) (hlog : ∀ p ∈ primes, Real.log p ≤ (cost p : ℝ) * h)
    (ordered : primes.Pairwise (fun p q => cost q ≤ cost p))
    (initial : upper = false → ∀ p ∈ primes, cost p ≤ k)
    (hd : d ∈ rosserModulusSupport cost upper k primes) : (d : ℝ) ≤ Real.exp ((k : ℝ) * h) := by
  obtain ⟨s, hs, hc, rfl⟩ := rosserModulusSupport_mem hd
  apply sieve_modulus_le_exp_capacity s cost k hh (fun p hp => hlog p (hs.subset hp))
  exact rosser_cost_le_capacity cost upper k s (ordered.sublist hs)
    (fun hl p hp => initial hl p (hs.subset hp)) hc

private theorem rosserSupportTerm_cons {α : Type*} (cost : α → ℕ) (upper : Bool)
    (capacity : ℕ) (prime : α) (primes : List α) :
    rosserSupportTerm cost upper capacity (prime :: primes) =
      if upper = true ∧ capacity ≤ 3 * cost prime then 0
      else rosserSupportTerm cost (!upper) (capacity - cost prime) primes := by
  by_cases h : upper = true ∧ capacity ≤ 3 * cost prime <;>
    simp [rosserSupportTerm, rosserCoefficient, h]

@[simp] theorem rosserSupportCount_nil {α : Type*} (cost : α → ℕ) (upper : Bool)
    (capacity : ℕ) : rosserSupportCount cost upper capacity [] = 1 := by
  simp [rosserSupportCount, rosserSubsets, rosserSupportTerm, rosserCoefficient]

/-- Counting accepted subsets by their greatest prime gives the support-count
version of the one-prime update. Its failed upper branch contributes zero. -/
theorem rosserSupportCount_cons {α : Type*} (cost : α → ℕ) (upper : Bool)
    (capacity : ℕ) (prime : α) (primes : List α) :
    rosserSupportCount cost upper capacity (prime :: primes) =
      rosserSupportCount cost upper capacity primes +
        (if upper = true ∧ capacity ≤ 3 * cost prime then 0
         else rosserSupportCount cost (!upper) (capacity - cost prime) primes) := by
  simp only [rosserSupportCount, rosserSubsets, List.map_append, List.sum_append,
    List.map_map, Function.comp_def, rosserSupportTerm_cons]
  by_cases h : upper = true ∧ capacity ≤ 3 * cost prime <;>
    simp [h]

/-- The transition for selecting one prime of the bin. -/
def rosserSupportTransfer (binCost : ℕ) : AddMonoid.End (Bool → ℕ → ℕ) where
  toFun state upper k := if upper = true ∧ k ≤ 3 * binCost then 0 else state (!upper) (k - binCost)
  map_zero' := by
    funext upper k
    split <;> rfl
  map_add' u v := by
    funext upper k
    by_cases h : upper = true ∧ k ≤ 3 * binCost <;> simp [h, Pi.add_apply]

private theorem rosserSupportCount_block_pow {α : Type*} (cost : α → ℕ) (binCost : ℕ)
    (primes oldPrimes : List α) (equalCost : ∀ p ∈ primes, cost p = binCost) :
    (fun upper k => rosserSupportCount cost upper k (primes ++ oldPrimes)) =
      ((1 + rosserSupportTransfer binCost) ^ primes.length)
        (fun upper k => rosserSupportCount cost upper k oldPrimes) := by
  induction primes with
  | nil => rfl
  | cons p ps ih =>
    have hp := equalCost p (by simp)
    have tailCost : ∀ q ∈ ps, cost q = binCost :=
      fun q hq => equalCost q (List.mem_cons_of_mem _ hq)
    rw [List.length_cons, pow_succ']
    change _ = (1 + rosserSupportTransfer binCost)
      (((1 + rosserSupportTransfer binCost) ^ ps.length)
        (fun upper k => rosserSupportCount cost upper k oldPrimes))
    rw [← ih tailCost]
    funext upper k
    change rosserSupportCount cost upper k (p :: (ps ++ oldPrimes)) =
      rosserSupportCount cost upper k (ps ++ oldPrimes) +
        (if upper = true ∧ k ≤ 3 * binCost then 0
        else rosserSupportCount cost (!upper) (k - binCost) (ps ++ oldPrimes))
    rw [rosserSupportCount_cons, hp]

/-- The support update over the entire bin has binomial coefficients. In contrast
to the density-gap block update, every admissible subset receives unit weight. -/
theorem rosserSupportCount_block {α : Type*} (cost : α → ℕ) (binCost : ℕ)
    (primes oldPrimes : List α) (equalCost : ∀ p ∈ primes, cost p = binCost) :
    (fun upper k => rosserSupportCount cost upper k (primes ++ oldPrimes)) =
      (∑ r ∈ Finset.range (primes.length + 1),
        rosserSupportTransfer binCost ^ r * (primes.length.choose r : AddMonoid.End (Bool → ℕ → ℕ)))
        (fun upper k => rosserSupportCount cost upper k oldPrimes) := by
  rw [rosserSupportCount_block_pow cost binCost primes oldPrimes equalCost,
    add_comm 1 (rosserSupportTransfer binCost), (Commute.one_right _).add_pow]
  simp only [one_pow, mul_one]

end OnePlusThree

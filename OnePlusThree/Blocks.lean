import OnePlusThree.Recursion
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace OnePlusThree

/-- The two capacity arrays and the single driving coordinate of (4.6). -/
inductive RosserCoordinate
  | upper (capacity : ℕ)
  | lower (capacity : ℕ)
  | volume

private def rosserSource (cost : ℕ) : RosserCoordinate → Option RosserCoordinate
  | .upper k => if 3 * cost < k then some (.lower (k - cost)) else some .volume
  | .lower k => if cost ≤ k then some (.upper (k - cost)) else none
  | .volume => none

/-- The operator B of a fixed cost interval. An absent source gives a zero row. -/
noncomputable def rosserBinTransfer (cost : ℕ) : Module.End ℝ (RosserCoordinate → ℝ) where
  toFun f i := ((rosserSource cost i).map f).getD 0
  map_add' f g := by
    funext i
    cases h : rosserSource cost i <;> simp [h, Pi.add_apply]
  map_smul' a f := by
    funext i
    cases h : rosserSource cost i <;> simp [h, Pi.smul_apply]

private theorem rosserBinTransfer_mono (cost : ℕ) :
    Monotone (rosserBinTransfer cost) := by
  intro f g h i
  cases hi : rosserSource cost i with
  | none => simp [rosserBinTransfer, hi]
  | some j => simpa [rosserBinTransfer, hi] using h j

@[simp] theorem rosserBinTransfer_pow_volume (cost r : ℕ) (state : RosserCoordinate → ℝ) :
    ((rosserBinTransfer cost ^ (r + 1)) state) .volume = 0 := by
  rw [pow_succ', Module.End.mul_apply]
  rfl

/-- A transfer from a capacity row either consumes one cost unit or visits the
driving coordinate for the final step. Hence powers above floor(K/j)+1 can be omitted. -/
theorem rosserBinTransfer_pow_capacity (cost r : ℕ) (state : RosserCoordinate → ℝ) :
    ∀ k, k < r * cost →
      ((rosserBinTransfer cost ^ (r + 1)) state) (.upper k) = 0 ∧
      ((rosserBinTransfer cost ^ (r + 1)) state) (.lower k) = 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    intro k h
    rw [Nat.succ_mul] at h
    have hnext : cost ≤ k → k - cost < r * cost := by omega
    rw [pow_succ' _ (r + 1), Module.End.mul_apply]
    constructor
    · by_cases hk : 3 * cost < k
      · simpa [rosserBinTransfer, rosserSource, hk] using
          (ih (k - cost) (hnext (by omega))).2
      · simpa [rosserBinTransfer, rosserSource, hk] using
          rosserBinTransfer_pow_volume cost r state
    · by_cases hk : cost ≤ k
      · simpa [rosserBinTransfer, rosserSource, hk] using
          (ih (k - cost) (hnext hk)).1
      · simp [rosserBinTransfer, rosserSource, hk]

/-- The polynomial identity before evaluating the indeterminate at the transfer operator.
The inner sum gives the elementary symmetric sum over distinct primes of cardinality r. -/
theorem rosser_bin_polynomial {α R : Type*} [CommSemiring R]
    (primes : Finset α) (density : α → R) :
    (∏ p ∈ primes, (1 + Polynomial.C (density p) * Polynomial.X)) =
      ∑ r ∈ Finset.range (primes.card + 1),
        Polynomial.C (∑ subset ∈ primes.powersetCard r, ∏ p ∈ subset, density p) *
          Polynomial.X ^ r := by
  classical
  rw [Finset.prod_one_add, Finset.sum_powerset]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun subset h => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, (Finset.mem_powersetCard.mp h).2]

/-- Equation (4.6) in the potentially noncommutative algebra of operators.
The factors on the left are composed in the specified list order. -/
theorem rosser_bin_operator {α R A : Type*} [DecidableEq α]
    [CommSemiring R] [Semiring A] [Algebra R A]
    (transfer : A) (density : α → R) (primes : List α) (distinct : primes.Nodup) :
    (primes.map (fun p => 1 + algebraMap R A (density p) * transfer)).prod =
      ∑ r ∈ Finset.range (primes.toFinset.card + 1),
        algebraMap R A (∑ subset ∈ primes.toFinset.powersetCard r, ∏ p ∈ subset, density p) *
          transfer ^ r := by
  classical
  calc
    _ = Polynomial.aeval transfer
        (∏ p ∈ primes.toFinset, (1 + Polynomial.C (density p) * Polynomial.X)) := by
      induction primes with
      | nil => simp
      | cons p tail ih =>
        obtain ⟨hp, ht⟩ := List.nodup_cons.mp distinct
        simp [List.toFinset_cons, hp, ih ht]
    _ = _ := by
      rw [rosser_bin_polynomial]
      simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]

/-- Setting every accepted-prime weight equal to one yields the binomial
coefficients used in the transfer operator for support counts. -/
theorem rosser_bin_count_operator {α A : Type*} [DecidableEq α] [Semiring A]
    (transfer : A) (primes : List α) (distinct : primes.Nodup) :
    (primes.map (fun _ => 1 + transfer)).prod =
      ∑ r ∈ Finset.range (primes.toFinset.card + 1),
        (primes.toFinset.card.choose r : A) * transfer ^ r := by
  simpa using rosser_bin_operator transfer (fun _ : α => (1 : ℕ)) primes distinct

/-- Invalid lower capacities are masked for this cost interval. A retained upper
transition calls a valid lower capacity. The volume coordinate initially carries
the volume on entering the interval. -/
noncomputable def rosserBinState {α : Type*} (cost : α → ℕ) (density : α → ℝ)
    (binCost : ℕ) (primes : List α) : RosserCoordinate → ℝ
  | .upper k => rosserUpperGap cost density k primes
  | .lower k => if binCost ≤ k then rosserLowerGap cost density k primes else 0
  | .volume => rosserVolume density primes

private theorem rosser_bin_factor_apply (binCost : ℕ) (weight : ℝ)
    (state : RosserCoordinate → ℝ) (i : RosserCoordinate) :
    ((1 + algebraMap ℝ (Module.End ℝ (RosserCoordinate → ℝ)) weight *
      rosserBinTransfer binCost) state) i = state i + weight * rosserBinTransfer binCost state i := rfl

private theorem rosser_bin_factor_mono (binCost : ℕ) {weight : ℝ} (h : 0 ≤ weight) :
    Monotone ⇑(1 + algebraMap ℝ (Module.End ℝ (RosserCoordinate → ℝ)) weight *
      rosserBinTransfer binCost) := by
  intro f g hfg i
  rw [rosser_bin_factor_apply, rosser_bin_factor_apply]
  exact add_le_add (hfg i) (mul_le_mul_of_nonneg_left (rosserBinTransfer_mono _ hfg i) h)

private theorem rosser_bin_cons_le {α : Type*} (cost : α → ℕ) (density : α → ℝ)
    (binCost : ℕ) (prime : α) (primes : List α) (hcost : cost prime = binCost)
    (hg : 0 ≤ density prime) (hvolume : 0 ≤ rosserVolume density primes) :
    rosserBinState cost density binCost (prime :: primes) ≤
      (1 + algebraMap ℝ (Module.End ℝ (RosserCoordinate → ℝ)) (density prime) *
        rosserBinTransfer binCost) (rosserBinState cost density binCost primes) := by
  intro i
  rw [rosser_bin_factor_apply]
  cases i with
  | upper k =>
    by_cases h : 3 * binCost < k
    · have hk : binCost ≤ k - binCost := by omega
      simp [rosserBinState, rosserBinTransfer, rosserSource, rosserUpperGap_cons, hcost, h, hk]
    · simp [rosserBinState, rosserBinTransfer, rosserSource, rosserUpperGap_cons, hcost, h]
  | lower k =>
    by_cases h : binCost ≤ k <;>
      simp [rosserBinState, rosserBinTransfer, rosserSource, rosserLowerGap_cons, hcost, h]
  | volume =>
    simp only [rosserBinState, rosserVolume_cons]
    have hshift : rosserBinTransfer binCost (rosserBinState cost density binCost primes)
        RosserCoordinate.volume = 0 := rfl
    rw [hshift, mul_zero, add_zero]
    simpa using mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) hg) hvolume

/-- Componentwise comparison of the true gaps after an entire cost interval with
its fixed-volume majorant, using (4.4) and (4.5) at every new prime. -/
theorem rosser_block_dominates {α : Type*} (cost : α → ℕ) (density : α → ℝ)
    (binCost : ℕ) (primes old : List α) (equalCost : ∀ p ∈ primes, cost p = binCost)
    (probability : ∀ p ∈ primes ++ old, 0 ≤ density p ∧ density p ≤ 1) :
    rosserBinState cost density binCost (primes ++ old) ≤
      (primes.map (fun p => 1 + algebraMap ℝ (Module.End ℝ (RosserCoordinate → ℝ))
        (density p) * rosserBinTransfer binCost)).prod (rosserBinState cost density binCost old) := by
  induction primes with
  | nil => simp
  | cons p tail ih =>
    have hp := (probability p (by simp)).1
    have htail : ∀ q ∈ tail ++ old, 0 ≤ density q ∧ density q ≤ 1 :=
      fun q hq => probability q (List.mem_cons_of_mem _ hq)
    have h := rosser_bin_cons_le cost density binCost p (tail ++ old)
      (equalCost p (by simp)) hp (rosserVolume_bounds density _ htail).1
    exact h.trans (rosser_bin_factor_mono binCost hp
      (ih (fun q hq => equalCost q (List.mem_cons_of_mem _ hq)) htail))

/-- A certified upper bound for the polynomial applied at entry and a positive
lower bound for the volume ratio give the normalized bounds at the next bin. -/
theorem rosser_block_normalized_le {α : Type*} [DecidableEq α]
    (cost : α → ℕ) (density : α → ℝ) (binCost : ℕ) (primes old : List α)
    (distinct : primes.Nodup) (equalCost : ∀ p ∈ primes, cost p = binCost)
    (probability : ∀ p ∈ primes ++ old, 0 ≤ density p ∧ density p ≤ 1)
    (entryVolume : 0 < rosserVolume density old) (i : RosserCoordinate)
    {upper volumeLower : ℝ} (hupper : 0 ≤ upper) (hpositive : 0 < volumeLower)
    (hlower : volumeLower ≤ rosserVolume density primes)
    (hcertificate :
      ((∑ r ∈ Finset.range (primes.toFinset.card + 1),
        algebraMap ℝ (Module.End ℝ (RosserCoordinate → ℝ))
          (∑ subset ∈ primes.toFinset.powersetCard r, ∏ p ∈ subset, density p) *
            rosserBinTransfer binCost ^ r) (rosserBinState cost density binCost old)) i ≤
              upper * rosserVolume density old) :
    (rosserBinState cost density binCost (primes ++ old) i) /
      rosserVolume density (primes ++ old) ≤ upper / volumeLower := by
  have h := rosser_block_dominates cost density binCost primes old equalCost probability i
  rw [rosser_bin_operator (rosserBinTransfer binCost) density primes distinct] at h
  rw [rosserVolume_append]
  apply (div_le_div_iff₀ (mul_pos (hpositive.trans_le hlower) entryVolume) hpositive).mpr
  calc
    _ ≤ (upper * rosserVolume density old) * volumeLower :=
      mul_le_mul_of_nonneg_right (h.trans hcertificate) hpositive.le
    _ = upper * (volumeLower * rosserVolume density old) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlower entryVolume.le) hupper

end OnePlusThree

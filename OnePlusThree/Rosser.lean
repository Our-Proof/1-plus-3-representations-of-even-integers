import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.List.Sublists
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace OnePlusThree

/-- Enumerate all subsets of the input list in their original factor order. -/
def rosserSubsets {α : Type*} : List α → List (List α)
  | [] => [[]]
  | p :: ps => rosserSubsets ps ++ (rosserSubsets ps).map (p :: ·)

theorem rosserSubsets_eq_sublists {α : Type*} (ps : List α) :
    rosserSubsets ps = ps.sublists' := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [rosserSubsets, List.sublists'_cons, ih]

/-- The selected products range over exactly the divisors of the sieve product.
This characterization even allows repeated primes in the input list. -/
theorem rosser_dvd_iff_selection (d : ℕ) (ps : List ℕ)
    (hprime : ∀ p ∈ ps, Nat.Prime p) :
    d ∣ ps.prod ↔ ∃ s ∈ rosserSubsets ps, s.prod = d := by
  induction ps generalizing d with
  | nil => simp [rosserSubsets, Nat.dvd_one, eq_comm]
  | cons p ps ih =>
    have hp := hprime p (by simp)
    have ht : ∀ q ∈ ps, Nat.Prime q := fun q hq => hprime q (by simp [hq])
    simp only [List.prod_cons, rosserSubsets]
    constructor
    · intro hd
      by_cases h : p ∣ d
      · obtain ⟨m, rfl⟩ := h
        obtain ⟨s, hs, he⟩ := (ih m ht).mp ((Nat.mul_dvd_mul_iff_left hp.pos).mp hd)
        exact ⟨p :: s, List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨s, hs, rfl⟩)),
          by simp [he]⟩
      · have hc := (hp.coprime_iff_not_dvd.mpr h).symm
        obtain ⟨s, hs, he⟩ := (ih d ht).mp (hc.dvd_of_dvd_mul_left hd)
        exact ⟨s, List.mem_append.mpr (Or.inl hs), he⟩
    · rintro ⟨s, hs, rfl⟩
      rcases List.mem_append.mp hs with hh | hh
      · exact dvd_mul_of_dvd_right ((ih s.prod ht).mpr ⟨s, hh, rfl⟩) p
      · obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hh
        exact Nat.mul_dvd_mul_left p ((ih tail.prod ht).mpr ⟨tail, htail, rfl⟩)

/-- Signed Rosser coefficient. Read the selected factors from largest to smallest. -/
def rosserCoefficient {α : Type*} (cost : α → ℕ) : Bool → ℕ → List α → ℤ
  | _, _, [] => 1
  | upper, k, p :: ps =>
    if upper = true ∧ k ≤ 3 * cost p then 0
    else -(rosserCoefficient cost (!upper) (k - cost p) ps)

/-- Read the checked positions in descending prime order; each accepted prime
consumes its cost and exchanges the checked and unchecked positions. -/
def rosserRetains {α : Type*} (cost : α → ℕ) : Bool → ℕ → List α → Bool
  | _, _, [] => true
  | upper, k, p :: ps =>
    if upper = true ∧ k ≤ 3 * cost p then false
    else rosserRetains cost (!upper) (k - cost p) ps

/-- On a squarefree divisor, the recurrence gives the manuscript's coefficient:
the arithmetic Möbius function when every required check succeeds, and zero otherwise. -/
theorem rosserCoefficient_eq_moebius (cost : ℕ → ℕ) (upper : Bool)
    (k : ℕ) (s : List ℕ) (hdist : s.Nodup) (hprime : ∀ p ∈ s, Nat.Prime p) :
    rosserCoefficient cost upper k s =
      if rosserRetains cost upper k s then ArithmeticFunction.moebius s.prod else 0 := by
  induction s generalizing upper k with
  | nil => simp [rosserCoefficient, rosserRetains]
  | cons p ps ih =>
    have hp := hprime p (by simp)
    obtain ⟨hpnot, hn⟩ := List.nodup_cons.mp hdist
    have ht : ∀ q ∈ ps, Nat.Prime q := fun q hq => hprime q (by simp [hq])
    have hc : p.Coprime ps.prod := Nat.coprime_list_prod_right_iff.mpr
      (fun q hq => (Nat.coprime_primes hp (ht q hq)).mpr (by
        intro heq
        exact hpnot (heq ▸ hq)))
    by_cases hf : upper = true ∧ k ≤ 3 * cost p
    · simp [rosserCoefficient, rosserRetains, hf]
    · have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc
      by_cases hr : rosserRetains cost (!upper) (k - cost p) ps = true <;>
        simp [rosserCoefficient, rosserRetains, hf, ih (!upper) (k - cost p) hn ht,
          hr, hm, ArithmeticFunction.moebius_apply_prime hp]

/-- The sum with a multiplicative weight, evaluated by splitting on the largest prime.
The explicit signed subset expansion is proved by `rosserMain_eq_sum`. -/
def rosserMain {α : Type*} (cost : α → ℕ) (g : α → ℝ) : Bool → ℕ → List α → ℝ
  | _, _, [] => 1
  | upper, k, p :: ps =>
    rosserMain cost g upper k ps -
      (if upper = true ∧ k ≤ 3 * cost p then 0
       else g p * rosserMain cost g (!upper) (k - cost p) ps)

@[simp] theorem rosserMain_nil {α : Type*} (cost : α → ℕ) (g : α → ℝ)
    (upper : Bool) (k : ℕ) : rosserMain cost g upper k [] = 1 := rfl

theorem rosserMain_cons {α : Type*} (cost : α → ℕ) (g : α → ℝ)
    (upper : Bool) (k : ℕ) (p : α) (ps : List α) :
    rosserMain cost g upper k (p :: ps) = rosserMain cost g upper k ps -
      (if upper = true ∧ k ≤ 3 * cost p then 0
       else g p * rosserMain cost g (!upper) (k - cost p) ps) := rfl

def rosserTerm {α : Type*} (cost : α → ℕ) (g : α → ℝ)
    (upper : Bool) (k : ℕ) (s : List α) : ℝ :=
  (rosserCoefficient cost upper k s : ℝ) * (s.map g).prod

private theorem rosserTerm_cons {α : Type*} (cost : α → ℕ) (g : α → ℝ)
    (upper : Bool) (k : ℕ) (p : α) (s : List α) :
    rosserTerm cost g upper k (p :: s) =
      (if upper = true ∧ k ≤ 3 * cost p then 0 else -g p) *
        rosserTerm cost g (!upper) (k - cost p) s := by
  by_cases h : upper = true ∧ k ≤ 3 * cost p
  · simp [rosserTerm, rosserCoefficient, h]
  · simp [rosserTerm, rosserCoefficient, h]
    ring

theorem rosserMain_eq_sum {α : Type*} (cost : α → ℕ) (g : α → ℝ)
    (upper : Bool) (k : ℕ) (ps : List α) :
    rosserMain cost g upper k ps =
      ((rosserSubsets ps).map (rosserTerm cost g upper k)).sum := by
  induction ps generalizing upper k with
  | nil => simp [rosserSubsets, rosserTerm, rosserCoefficient]
  | cons p ps ih =>
    rw [rosserMain_cons, ih upper k, ih (!upper) (k - cost p)]
    simp only [rosserSubsets, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, rosserTerm_cons, List.sum_map_mul_left]
    split_ifs <;> ring

/-- Exact sieve density under independent choices with probabilities `g p`. -/
def rosserVolume {α : Type*} (g : α → ℝ) (ps : List α) : ℝ :=
  (ps.map (fun p => 1 - g p)).prod

private theorem rosserVolume_nonneg {α : Type*} (g : α → ℝ)
    (hg : ∀ p, g p ≤ 1) (ps : List α) : 0 ≤ rosserVolume g ps := by
  induction ps with
  | nil => simp [rosserVolume]
  | cons p ps ih => exact mul_nonneg (sub_nonneg.mpr (hg p)) ih

/-- The upper truncation discards a term with a minus sign. Passing a check
reverses the bounds for the remaining list, as required by inclusion-exclusion. -/
theorem rosser_bounds {α : Type*} (cost : α → ℕ) (g : α → ℝ)
    (hg₀ : ∀ p, 0 ≤ g p) (hg₁ : ∀ p, g p ≤ 1) (k : ℕ) (ps : List α) :
    rosserMain cost g false k ps ≤ rosserVolume g ps ∧
      rosserVolume g ps ≤ rosserMain cost g true k ps := by
  induction ps generalizing k with
  | nil => simp [rosserVolume]
  | cons p ps ih =>
    have heq : rosserVolume g (p :: ps) = (1 - g p) * rosserVolume g ps := rfl
    obtain ⟨hl, hu⟩ := ih k
    obtain ⟨hl', hu'⟩ := ih (k - cost p)
    rw [heq, rosserMain_cons, rosserMain_cons]
    constructor
    · simp only [Bool.false_eq_true, false_and, ite_false, Bool.not_false]
      nlinarith [mul_le_mul_of_nonneg_left hu' (hg₀ p)]
    · by_cases h : k ≤ 3 * cost p
      · simp [h]
        nlinarith [mul_nonneg (hg₀ p) (rosserVolume_nonneg g hg₁ ps)]
      · simp [h]
        nlinarith [mul_le_mul_of_nonneg_left hl' (hg₀ p)]

/-- In the pointwise sieve the density variable is the divisibility indicator. -/
def rosserDivides (n p : ℕ) : ℝ := if p ∣ n then 1 else 0

/-- For a squarefree selection, the product of the individual incidence factors
is exactly the incidence factor of its modulus. -/
theorem rosserDivides_prod (n : ℕ) (s : List ℕ) (hdist : s.Nodup)
    (hprime : ∀ p ∈ s, Nat.Prime p) :
    (s.map (rosserDivides n)).prod = rosserDivides n s.prod := by
  induction s with
  | nil => simp [rosserDivides]
  | cons p ps ih =>
    have hp := hprime p (by simp)
    obtain ⟨hpnot, hps⟩ := List.nodup_cons.mp hdist
    have ht : ∀ q ∈ ps, Nat.Prime q := fun q hq => hprime q (by simp [hq])
    have hc : p.Coprime ps.prod := Nat.coprime_list_prod_right_iff.mpr
      (fun q hq => (Nat.coprime_primes hp (ht q hq)).mpr (by
        intro heq
        exact hpnot (heq ▸ hq)))
    have heq : p * ps.prod ∣ n ↔ p ∣ n ∧ ps.prod ∣ n :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [List.map_cons, List.prod_cons, ih hps ht]
    by_cases h₁ : p ∣ n <;> by_cases h₂ : ps.prod ∣ n <;>
      simp [rosserDivides, heq, h₁, h₂]

theorem rosserVolume_divides (n : ℕ) (ps : List ℕ)
    (hprime : ∀ p ∈ ps, Nat.Prime p) :
    rosserVolume (rosserDivides n) ps = if ps.prod.Coprime n then 1 else 0 := by
  induction ps with
  | nil => simp [rosserVolume]
  | cons p ps ih =>
    have hp := hprime p (by simp)
    have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hprime q (by simp [hq])
    change (1 - rosserDivides n p) * rosserVolume (rosserDivides n) ps = _
    rw [ih hps]
    by_cases hd : p ∣ n <;> by_cases hc : ps.prod.Coprime n <;>
      simp [rosserDivides, List.prod_cons, Nat.coprime_mul_iff_left,
        hp.coprime_iff_not_dvd, hd, hc]

/-- Equation (4.2), with the signed sums written over ordered subsets of
the sieving primes. A selected prime contributes exactly when it divides `n`. -/
theorem rosser_pointwise (cost : ℕ → ℕ) (n k : ℕ) (ps : List ℕ)
    (hprime : ∀ p ∈ ps, Nat.Prime p) :
    ((rosserSubsets ps).map (rosserTerm cost (rosserDivides n) false k)).sum ≤
      (if ps.prod.Coprime n then 1 else 0) ∧
      (if ps.prod.Coprime n then 1 else 0) ≤
        ((rosserSubsets ps).map (rosserTerm cost (rosserDivides n) true k)).sum := by
  have h := rosser_bounds cost (rosserDivides n)
    (fun p => by unfold rosserDivides; split <;> norm_num)
    (fun p => by unfold rosserDivides; split <;> norm_num) k ps
  rwa [rosserVolume_divides n ps hprime, rosserMain_eq_sum, rosserMain_eq_sum] at h

/-- Every accepted list fits in the initial cost budget. A lower sieve requires
the initial capacity to accommodate its largest candidate. -/
theorem rosser_cost_le_capacity {α : Type*} (cost : α → ℕ) (upper : Bool)
    (k : ℕ) (s : List α) (hs : s.Pairwise (fun p q => cost q ≤ cost p))
    (hroot : upper = false → ∀ p ∈ s, cost p ≤ k)
    (hn : rosserCoefficient cost upper k s ≠ 0) : (s.map cost).sum ≤ k := by
  induction s generalizing upper k with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    have hpass : ¬ (upper = true ∧ k ≤ 3 * cost p) := by
      intro hf
      exact hn (by simp [rosserCoefficient, hf])
    have hnext : rosserCoefficient cost (!upper) (k - cost p) ps ≠ 0 := by
      intro hz
      exact hn (by simp [rosserCoefficient, hpass, hz])
    have hfits : cost p ≤ k := by
      cases upper with
      | false => exact hroot rfl p (by simp)
      | true =>
        have h : ¬ k ≤ 3 * cost p := fun hh => hpass ⟨rfl, hh⟩
        omega
    have hroot' : (!upper) = false → ∀ q ∈ ps, cost q ≤ k - cost p := by
      cases upper with
      | false => simp
      | true =>
        intro _ q hq
        have hh : ¬ k ≤ 3 * cost p := fun hj => hpass ⟨rfl, hj⟩
        have := hhead q hq
        omega
    have := ih (!upper) (k - cost p) htail hroot' hnext
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Sum the pointwise Rosser bounds against arbitrary finite nonnegative masses.
This applies both to the augmented sequence and to each of its prime restrictions. -/
theorem rosser_weighted_bounds {ι : Type*} (t : Finset ι) (mass : ι → ℝ)
    (n : ι → ℕ) (hm : ∀ i ∈ t, 0 ≤ mass i) (cost : ℕ → ℕ) (k : ℕ)
    (ps : List ℕ) (hprime : ∀ p ∈ ps, Nat.Prime p) :
    (∑ i ∈ t, mass i * ((rosserSubsets ps).map
      (rosserTerm cost (rosserDivides (n i)) false k)).sum) ≤
        ∑ i ∈ t, mass i * (if ps.prod.Coprime (n i) then 1 else 0) ∧
    (∑ i ∈ t, mass i * (if ps.prod.Coprime (n i) then 1 else 0)) ≤
        ∑ i ∈ t, mass i * ((rosserSubsets ps).map
          (rosserTerm cost (rosserDivides (n i)) true k)).sum := by
  constructor
  · exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (rosser_pointwise cost (n i) k ps hprime).1 (hm i hi)
  · exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (rosser_pointwise cost (n i) k ps hprime).2 (hm i hi)

/-- Interchange the weighted pointwise sum and the finite divisor expansion.
The inner sum on the right is the mass divisible by every selected prime. -/
theorem rosser_weighted_expansion {ι : Type*} (t : Finset ι) (mass : ι → ℝ)
    (n : ι → ℕ) (cost : ℕ → ℕ) (upper : Bool) (k : ℕ) (selections : List (List ℕ)) :
    (∑ i ∈ t, mass i * (selections.map (rosserTerm cost (rosserDivides (n i)) upper k)).sum) =
    (selections.map (fun s => (rosserCoefficient cost upper k s : ℝ) *
      ∑ i ∈ t, mass i * (s.map (rosserDivides (n i))).prod)).sum := by
  induction selections with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold rosserTerm
    ring

/-- The weighted Rosser sum as a sum of signed progression masses indexed
by the products of the selected prime factors. -/
theorem rosser_weighted_moduli {ι : Type*} (t : Finset ι) (mass : ι → ℝ)
    (n : ι → ℕ) (cost : ℕ → ℕ) (upper : Bool) (k : ℕ) (ps : List ℕ)
    (hdist : ps.Nodup) (hprime : ∀ p ∈ ps, Nat.Prime p) :
    (∑ i ∈ t, mass i * rosserMain cost (rosserDivides (n i)) upper k ps) =
    ((rosserSubsets ps).map (fun s => (rosserCoefficient cost upper k s : ℝ) *
      ∑ i ∈ t, mass i * rosserDivides (n i) s.prod)).sum := by
  simp only [rosserMain_eq_sum]
  rw [rosser_weighted_expansion]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s hs
  rw [rosserSubsets_eq_sublists, List.mem_sublists'] at hs
  have hn := List.Nodup.sublist hs hdist
  have hp : ∀ p ∈ s, Nat.Prime p := fun p hm => hprime p (hs.subset hm)
  simp only [rosserDivides_prod _ s hn hp]

end OnePlusThree

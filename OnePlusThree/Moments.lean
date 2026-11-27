import OnePlusThree.Blocks
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace OnePlusThree

/-- The coefficient used in the elementary-symmetric expansion of (4.6). -/
noncomputable def rosserMoment {α : Type*} (s : Finset α) (g : α → ℝ) (r : ℕ) : ℝ :=
  ∑ subset ∈ s.powersetCard r, ∏ p ∈ subset, g p

@[simp] theorem rosserMoment_zero {α : Type*} (s : Finset α) (g : α → ℝ) :
    rosserMoment s g 0 = 1 := by simp [rosserMoment]

@[simp] theorem rosserMoment_one {α : Type*} (s : Finset α) (g : α → ℝ) :
    rosserMoment s g 1 = ∑ p ∈ s, g p := by
  simp [rosserMoment, Finset.powersetCard_one]

theorem rosserMoment_nonneg {α : Type*} (s : Finset α) (g : α → ℝ)
    (hg : ∀ p ∈ s, 0 ≤ g p) (r : ℕ) : 0 ≤ rosserMoment s g r :=
  Finset.sum_nonneg fun _ ht => Finset.prod_nonneg fun p hp =>
    hg p ((Finset.mem_powersetCard.mp ht).1 hp)

private theorem rosserMoment_coeff {α : Type*} (s : Finset α) (g : α → ℝ) (r : ℕ) :
    (∏ p ∈ s, (1 + Polynomial.C (g p) * Polynomial.X)).coeff r = rosserMoment s g r := by
  classical
  rw [rosser_bin_polynomial, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq]
  by_cases hr : r < s.card + 1
  · simp [hr, rosserMoment]
  · have hzero : s.powersetCard r = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
    simp [hr, rosserMoment, hzero]

/-- The descending-degree update in the direct small-prime enumeration. -/
theorem rosserMoment_insert {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → ℝ) {p : α} (hp : p ∉ s) (r : ℕ) :
    rosserMoment (insert p s) g (r + 1) =
      rosserMoment s g (r + 1) + g p * rosserMoment s g r := by
  rw [← rosserMoment_coeff, Finset.prod_insert hp, add_mul, one_mul, mul_assoc,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
    rosserMoment_coeff, rosserMoment_coeff]

/-- Combining the primes enumerated directly with the remaining primes in a
cost interval convolves their elementary symmetric sums. -/
theorem rosser_moments_union {α : Type*} [DecidableEq α] (small rest : Finset α)
    (g : α → ℝ) (disjoint : Disjoint small rest) (r : ℕ) :
    rosserMoment (small ∪ rest) g r = ∑ ij ∈ Finset.antidiagonal r,
      rosserMoment small g ij.1 * rosserMoment rest g ij.2 := by
  rw [← rosserMoment_coeff, Finset.prod_union disjoint, Polynomial.coeff_mul]
  simp only [rosserMoment_coeff]

private theorem rosser_marked_moment {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * rosserMoment s g (k + 1) =
      ∑ t ∈ s.powersetCard k, (∏ p ∈ t, g p) * ∑ p ∈ s \ t, g p := by
  calc
    _ = ∑ t ∈ s.powersetCard (k + 1), ∑ _p ∈ t, ∏ q ∈ t, g q := by
      rw [rosserMoment, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp ht).2]
    _ = ∑ t ∈ s.powersetCard k, ∑ p ∈ s \ t, g p * ∏ q ∈ t, g q := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      apply Finset.sum_bij' (fun x _ => ⟨x.1.erase x.2, x.2⟩)
        (fun x _ => ⟨insert x.2 x.1, x.2⟩)
      case hi =>
        rintro ⟨t, p⟩ h
        obtain ⟨ht, hp⟩ := Finset.mem_sigma.mp h
        obtain ⟨hts, hcard⟩ := Finset.mem_powersetCard.mp ht
        rw [Finset.mem_sigma]
        change t.erase p ∈ s.powersetCard k ∧ p ∈ s \ t.erase p
        refine ⟨Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset _ _).trans hts, ?_⟩,
          Finset.mem_sdiff.mpr ⟨hts hp, Finset.notMem_erase _ _⟩⟩
        rw [Finset.card_erase_of_mem hp, hcard]
        omega
      case hj =>
        rintro ⟨t, p⟩ h
        obtain ⟨ht, hp⟩ := Finset.mem_sigma.mp h
        obtain ⟨hts, hcard⟩ := Finset.mem_powersetCard.mp ht
        obtain ⟨hps, hpt⟩ := Finset.mem_sdiff.mp hp
        rw [Finset.mem_sigma]
        change insert p t ∈ s.powersetCard (k + 1) ∧ p ∈ insert p t
        refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hps, hts⟩, ?_⟩,
          Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem hpt, hcard]
      case left_neg =>
        rintro ⟨t, p⟩ h
        have hp : p ∈ t := (Finset.mem_sigma.mp h).2
        change (⟨insert p (t.erase p), p⟩ : Σ _ : Finset α, α) = ⟨t, p⟩
        rw [Finset.insert_erase hp]
      case right_neg =>
        rintro ⟨t, p⟩ h
        have hpt := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp h).2).2
        change (⟨(insert p t).erase p, p⟩ : Σ _ : Finset α, α) = ⟨t, p⟩
        rw [Finset.erase_insert hpt]
      case h =>
        rintro ⟨t, p⟩ h
        exact (Finset.mul_prod_erase t g (Finset.mem_sigma.mp h).2).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _

private theorem rosser_moment_step {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → ℝ) (k : ℕ) (ceiling : ℝ)
    (hweights : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ ceiling) :
    ((∑ p ∈ s, g p) - (k : ℝ) * ceiling) * rosserMoment s g k ≤
      ((k + 1 : ℕ) : ℝ) * rosserMoment s g (k + 1) ∧
    ((k + 1 : ℕ) : ℝ) * rosserMoment s g (k + 1) ≤
      (∑ p ∈ s, g p) * rosserMoment s g k := by
  rw [rosser_marked_moment, rosserMoment, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun t ht => ?_
    obtain ⟨hts, hk⟩ := Finset.mem_powersetCard.mp ht
    rw [mul_comm (∏ p ∈ t, g p)]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p hp => (hweights p (hts hp)).1)
    have hmass : (∑ p ∈ t, g p) ≤ (k : ℝ) * ceiling := by
      calc
        _ ≤ ∑ _p ∈ t, ceiling := Finset.sum_le_sum fun p hp => (hweights p (hts hp)).2
        _ = _ := by simp [hk]
    have hsplit := Finset.sum_sdiff hts (f := g)
    linarith
  · refine Finset.sum_le_sum fun t ht => ?_
    obtain ⟨hts, _⟩ := Finset.mem_powersetCard.mp ht
    rw [mul_comm (∏ p ∈ t, g p)]
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p hp => (hweights p (hts hp)).1)
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun p hp _ => (hweights p hp).1)

private noncomputable def orderedRosserMoment {α : Type*}
    (s : Finset α) (g : α → ℝ) (r : ℕ) : ℝ :=
  (r.factorial : ℝ) * rosserMoment s g r

private theorem orderedRosserMoment_step {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → ℝ) (k : ℕ) (ceiling : ℝ)
    (hweights : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ ceiling) :
    ((∑ p ∈ s, g p) - (k : ℝ) * ceiling) * orderedRosserMoment s g k ≤
      orderedRosserMoment s g (k + 1) ∧
    orderedRosserMoment s g (k + 1) ≤ (∑ p ∈ s, g p) * orderedRosserMoment s g k := by
  obtain ⟨hl, hu⟩ := rosser_moment_step s g k ceiling hweights
  have hn : 0 ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
  unfold orderedRosserMoment
  rw [Nat.factorial_succ, Nat.cast_mul]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hn]
  · linarith only [mul_le_mul_of_nonneg_left hu hn]

private theorem orderedRosserMoment_le {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → ℝ) (ceiling : ℝ)
    (hweights : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ ceiling) (r : ℕ) :
    orderedRosserMoment s g r ≤ (∑ p ∈ s, g p) ^ r := by
  induction r with
  | zero => simp [orderedRosserMoment, rosserMoment]
  | succ r ih =>
    rw [pow_succ']
    exact (orderedRosserMoment_step s g r ceiling hweights).2.trans
      (mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun p hp => (hweights p hp).1))

/-- After k+1 independent draws, the missing ordered mass is bounded by one
collision contribution per unordered pair of positions. -/
private theorem rosserCollisionMass {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → ℝ) {ceiling : ℝ} (hceiling : 0 ≤ ceiling)
    (hweights : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ ceiling) (k : ℕ) :
    (∑ p ∈ s, g p) ^ (k + 1) - orderedRosserMoment s g (k + 1) ≤
      (k : ℝ) * ((k : ℝ) + 1) / 2 * ceiling * (∑ p ∈ s, g p) ^ k := by
  induction k with
  | zero =>
    simp [orderedRosserMoment, rosserMoment, Finset.powersetCard_one]
  | succ k ih =>
    have hmass : 0 ≤ ∑ p ∈ s, g p := Finset.sum_nonneg fun p hp => (hweights p hp).1
    have hstep := (orderedRosserMoment_step s g (k + 1) ceiling hweights).1
    have hle := orderedRosserMoment_le s g ceiling hweights (k + 1)
    calc
      _ ≤ (∑ p ∈ s, g p) * ((∑ p ∈ s, g p) ^ (k + 1) - orderedRosserMoment s g (k + 1)) +
            ((k + 1 : ℕ) : ℝ) * ceiling * orderedRosserMoment s g (k + 1) := by
        rw [pow_succ' _ (k + 1)]
        linarith only [hstep]
      _ ≤ (∑ p ∈ s, g p) * ((k : ℝ) * ((k : ℝ) + 1) / 2 * ceiling *
              (∑ p ∈ s, g p) ^ k) +
            ((k + 1 : ℕ) : ℝ) * ceiling * (∑ p ∈ s, g p) ^ (k + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hmass)
          (mul_le_mul_of_nonneg_left hle (mul_nonneg (Nat.cast_nonneg _) hceiling))
      _ = _ := by rw [pow_succ']; push_cast; ring

/-- The elementary symmetric moment bound (4.7), at order k+2.
The coefficient is the same powerset-cardinality sum as in (4.6). -/
theorem rosser_symmetric_moment_bounds {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → ℝ) {ceiling : ℝ} (hceiling : 0 ≤ ceiling)
    (hweights : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ ceiling) (k : ℕ) :
    (∑ p ∈ s, g p) ^ (k + 2) / ((k + 2).factorial : ℝ) -
        ceiling * (∑ p ∈ s, g p) ^ (k + 1) / (2 * (k.factorial : ℝ)) ≤
          rosserMoment s g (k + 2) ∧
    rosserMoment s g (k + 2) ≤ (∑ p ∈ s, g p) ^ (k + 2) / ((k + 2).factorial : ℝ) := by
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hf2 : (0 : ℝ) < ((k + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k+2)
  have hfactorial : ((k + 2).factorial : ℝ) =
      ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  constructor
  · have h := rosserCollisionMass s g hceiling hweights (k + 1)
    unfold orderedRosserMoment at h
    push_cast at h
    calc
      _ = ((∑ p ∈ s, g p) ^ (k + 2) -
          (((k : ℝ) + 1) * (((k : ℝ) + 1) + 1) / 2 * ceiling *
            (∑ p ∈ s, g p) ^ (k + 1))) / ((k + 2).factorial : ℝ) := by
        rw [hfactorial]
        have hk₁ : (k : ℝ) + 1 ≠ 0 := by positivity
        have hk₂ : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp
        ring
      _ ≤ _ := (div_le_iff₀ hf2).mpr (by linarith only [h])
  · apply (le_div_iff₀ hf2).mpr
    simpa [orderedRosserMoment, mul_comm] using orderedRosserMoment_le s g ceiling hweights (k+2)

/-- Directed scalar enclosures of the first moment give enclosures of all
higher elementary moments. The negative correction uses the upper mass. -/
theorem rosser_moments_from_mass_interval {α : Type*} [DecidableEq α]
    (s : Finset α) (g : α → ℝ) {ceiling lower upper : ℝ}
    (hceiling : 0 ≤ ceiling) (hweights : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ ceiling)
    (hlower : 0 ≤ lower) (hlo : lower ≤ ∑ p ∈ s, g p) (hhi : (∑ p ∈ s, g p) ≤ upper)
    (k : ℕ) :
    lower ^ (k + 2) / ((k + 2).factorial : ℝ) -
        ceiling * upper ^ (k + 1) / (2 * (k.factorial : ℝ)) ≤ rosserMoment s g (k + 2) ∧
      rosserMoment s g (k + 2) ≤ upper ^ (k + 2) / ((k + 2).factorial : ℝ) := by
  obtain ⟨hl, hu⟩ := rosser_symmetric_moment_bounds s g hceiling hweights k
  have hn := hlower.trans hlo
  constructor
  · refine le_trans (sub_le_sub ?_ ?_) hl
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hlower hlo _) (Nat.cast_nonneg _)
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hhi _) hceiling) (by positivity)
  · exact hu.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hn hhi _) (Nat.cast_nonneg _))

/-- For the split actually used in a certificate bin, upper bounds for the
directly enumerated coefficients combine with a scalar mass bound on the rest. -/
theorem rosser_mixed_bin_moment_upper {α : Type*} [DecidableEq α] (small rest : Finset α)
    (g : α → ℝ) (disjoint : Disjoint small rest)
    (weights : ∀ p ∈ small ∪ rest, 0 ≤ g p) {ceiling massUpper : ℝ}
    (hgmax : ∀ p ∈ rest, g p ≤ ceiling) (hmass : (∑ p ∈ rest, g p) ≤ massUpper)
    (smallUpper : ℕ → ℝ) (henum : ∀ k, rosserMoment small g k ≤ smallUpper k) (r : ℕ) :
    rosserMoment (small ∪ rest) g r ≤ ∑ ij ∈ Finset.antidiagonal r,
      smallUpper ij.1 * (massUpper ^ ij.2 / (ij.2.factorial : ℝ)) := by
  rw [rosser_moments_union small rest g disjoint]
  have hrest : ∀ p ∈ rest, 0 ≤ g p := fun p hp => weights p (Finset.mem_union_right _ hp)
  have hsmall : ∀ p ∈ small, 0 ≤ g p := fun p hp => weights p (Finset.mem_union_left _ hp)
  refine Finset.sum_le_sum fun ij _ => mul_le_mul (henum ij.1) ?_
    (rosserMoment_nonneg rest g hrest ij.2)
    ((rosserMoment_nonneg small g hsmall ij.1).trans (henum ij.1))
  apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos ij.2)).mpr
  have hu := orderedRosserMoment_le rest g ceiling (fun p hp => ⟨hrest p hp, hgmax p hp⟩) ij.2
  exact (by simpa only [orderedRosserMoment, mul_comm] using hu :
      rosserMoment rest g ij.2 * (ij.2.factorial : ℝ) ≤ (∑ p ∈ rest, g p) ^ ij.2).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg hrest) hmass _)

private theorem rosser_nonnegative_transfer_power (binCost : ℕ)
    (state : RosserCoordinate → ℝ) (hn : ∀ i, 0 ≤ state i) (r : ℕ) :
    ∀ i, 0 ≤ ((rosserBinTransfer binCost ^ r) state) i := by
  have hread (row : Option RosserCoordinate) (f : RosserCoordinate → ℝ)
      (hf : ∀ i, 0 ≤ f i) : 0 ≤ (row.map f).getD 0 := by
    cases row with
    | none => exact le_rfl
    | some i => exact hf i
  induction r with
  | zero => simpa using hn
  | succ r ih =>
    intro i
    rw [pow_succ', Module.End.mul_apply]
    exact hread _ _ ih

/-- A row of the block update may use certified *scalar* upper bounds on
the symmetric coefficients. Nonnegativity of every actual transfer row,
the substitution, and normalization by the new volume are proved here. -/
theorem rosser_normalized_bin_from_scalar_moments {α : Type*} [DecidableEq α]
    (cost : α → ℕ) (density : α → ℝ) (binCost : ℕ) (primes old : List α)
    (distinct : primes.Nodup) (equalCost : ∀ p ∈ primes, cost p = binCost)
    (probability : ∀ p ∈ primes ++ old, 0 ≤ density p ∧ density p ≤ 1)
    (entryVolume : 0 < rosserVolume density old) (i : RosserCoordinate)
    (momentUpper : ℕ → ℝ)
    (hmoments : ∀ r ∈ Finset.range (primes.toFinset.card + 1),
      rosserMoment primes.toFinset density r ≤ momentUpper r)
    {upper volumeLower : ℝ} (hupper : 0 ≤ upper) (hpositive : 0 < volumeLower)
    (hlower : volumeLower ≤ rosserVolume density primes)
    (hrow : (∑ r ∈ Finset.range (primes.toFinset.card + 1),
      momentUpper r * ((rosserBinTransfer binCost ^ r) (rosserBinState cost density binCost old)) i)
      ≤ upper * rosserVolume density old) :
    rosserBinState cost density binCost (primes ++ old) i /
      rosserVolume density (primes ++ old) ≤ upper / volumeLower := by
  apply rosser_block_normalized_le cost density binCost primes old distinct equalCost
    probability entryVolume i hupper hpositive hlower
  have oldProb : ∀ p ∈ old, 0 ≤ density p ∧ density p ≤ 1 :=
    fun p hp => probability p (List.mem_append_right _ hp)
  have hstate : ∀ j, 0 ≤ rosserBinState cost density binCost old j := by
    intro j
    cases j with
    | volume => exact entryVolume.le
    | upper k => exact (rosserGaps_nonneg cost density old oldProb k).1
    | lower k =>
      simp only [rosserBinState]
      split
      · exact (rosserGaps_nonneg cost density old oldProb k).2
      · exact le_rfl
  refine le_trans ?_ hrow
  simp only [LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply,
    Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right (hmoments r hr)
    (rosser_nonnegative_transfer_power binCost _ hstate r i)

end OnePlusThree

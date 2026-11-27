module

public import OnePlusThree
public import OnePlusThree.Insertion
public import OnePlusThree.Product
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

public section

open scoped BigOperators

namespace OnePlusThree

/-- The term of the Richert sift before the square-divisor correction. -/
noncomputable def richertOutcomeScore (P augmented : ℕ) (middle : Finset ℕ)
    (y parameter : ℝ) : ℝ :=
  if P.Coprime augmented then
    1 - (∑ q ∈ middle.filter (fun q => q ∣ augmented),
      (1 - Real.log q / Real.log y)) / parameter else 0

/-- Rearranging the sum over outcomes yields the lower sift minus the weighted
divisible sifts in equation (3.2). -/
theorem richert_score_decomposition {ι : Type*} (outcomes : Finset ι)
    (mass : ι → ℝ) (augmented : ι → ℕ) (P : ℕ) (middle : Finset ℕ)
    (y parameter : ℝ) :
    (∑ b ∈ outcomes, mass b * richertOutcomeScore P (augmented b) middle y parameter) =
      (∑ b ∈ outcomes, if P.Coprime (augmented b) then mass b else 0) -
      (∑ q ∈ middle, (1 - Real.log q / Real.log y) *
        ∑ b ∈ outcomes, if P.Coprime (augmented b) ∧ q ∣ augmented b then mass b else 0) /
        parameter := by
  classical
  have hterm (b : ι) : mass b * richertOutcomeScore P (augmented b) middle y parameter =
      (if P.Coprime (augmented b) then mass b else 0) -
        (∑ q ∈ middle, (1 - Real.log q / Real.log y) *
          (if P.Coprime (augmented b) ∧ q ∣ augmented b then mass b else 0)) * parameter⁻¹ := by
    by_cases hcop : P.Coprime (augmented b)
    · rw [richertOutcomeScore, ite_eq_left hcop, ite_eq_left hcop]
      simp only [and_iff_right hcop, div_eq_mul_inv, mul_sub, mul_one, ← mul_assoc]
      congr 2
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : q ∣ augmented b <;> simp [h, mul_comm]
    · simp [richertOutcomeScore, hcop]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_comm (s := outcomes) (t := middle)]
  simp only [Finset.mul_sum, div_eq_mul_inv]

/-- Taking the finite expectation of the individual Richert score. -/
theorem richert_expected_score {ι : Type*} {m N P : ℕ} {y parameter : ℝ}
    (middle : Finset ℕ) (outcomes : Finset ι) (augmented : ι → ℕ) (probability : ι → ℝ)
    (hm : 0 < m) (hmN : m < N) (hy : 1 < y) (hparameter : 0 < parameter)
    (hbound : parameter ≤ 4 - Real.log N / Real.log y)
    (hdiv : ∀ b ∈ outcomes, m ∣ augmented b)
    (hmiddle : ∀ q ∈ middle, 0 < q ∧ (q : ℝ) ≤ y)
    (hcover : ∀ q ∈ m.primeFactors, q ∉ middle → q ∣ P ∨ y ≤ (q : ℝ))
    (hnonneg : ∀ b ∈ outcomes, 0 ≤ probability b)
    (htotal : ∑ b ∈ outcomes, probability b = 1) :
    (∑ b ∈ outcomes, probability b * richertOutcomeScore P (augmented b) middle y parameter) ≤
      (if ArithmeticFunction.cardFactors m ≤ 3 then (1 : ℝ) else 0) +
        ((middle.filter (fun q => q ^ 2 ∣ m)).card : ℝ) := by
  calc
    _ ≤ ∑ b ∈ outcomes, probability b *
        ((if ArithmeticFunction.cardFactors m ≤ 3 then (1 : ℝ) else 0) +
          ((middle.filter (fun q => q ^ 2 ∣ m)).card : ℝ)) := by
      apply Finset.sum_le_sum
      intro b hb
      apply mul_le_mul_of_nonneg_left _ (hnonneg b hb)
      exact sub_le_iff_le_add.mp (richert_pointwise middle hm hmN hy hparameter hbound
        (hdiv b hb) hmiddle hcover)
    _ = _ := by rw [← Finset.sum_mul, htotal, one_mul]

/-- The weighted square-divisor correction counts each progression modulo q² once. -/
theorem richert_square_double_sum (N : ℕ) (support middle : Finset ℕ) (weight : ℕ → ℝ) :
    (∑ t ∈ support, weight t * ((middle.filter (fun q => q ^ 2 ∣ N - t)).card : ℝ)) =
      ∑ q ∈ middle, ∑ t ∈ support.filter (fun t => q ^ 2 ∣ N - t), weight t := by
  classical
  calc
    _ = ∑ t ∈ support, ∑ q ∈ middle, if q ^ 2 ∣ N - t then weight t else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul, mul_comm]
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_filter]

/-- Sum over the original t and the augmented outcomes and recover the q² progressions. -/
theorem richert_sum_expectations {ι : Type*} {N P : ℕ} {y parameter : ℝ}
    (support middle : Finset ℕ) (outcomes : ℕ → Finset ι) (augmented : ℕ → ι → ℕ)
    (weight : ℕ → ℝ) (probability : ℕ → ι → ℝ)
    (hrange : ∀ t ∈ support, 0 < t ∧ t < N)
    (hweight : ∀ t ∈ support, 0 ≤ weight t)
    (hy : 1 < y) (hparameter : 0 < parameter)
    (hbound : parameter ≤ 4 - Real.log N / Real.log y)
    (hdiv : ∀ t ∈ support, ∀ b ∈ outcomes t, N - t ∣ augmented t b)
    (hmiddle : ∀ q ∈ middle, 0 < q ∧ (q : ℝ) ≤ y)
    (hcover : ∀ t ∈ support, ∀ q ∈ (N - t).primeFactors,
      q ∉ middle → q ∣ P ∨ y ≤ (q : ℝ))
    (hprob : ∀ t ∈ support, ∀ b ∈ outcomes t, 0 ≤ probability t b)
    (htotal : ∀ t ∈ support, ∑ b ∈ outcomes t, probability t b = 1) :
    (∑ t ∈ support, weight t * ∑ b ∈ outcomes t,
      probability t b * richertOutcomeScore P (augmented t b) middle y parameter) ≤
      (∑ t ∈ support.filter (fun t => ArithmeticFunction.cardFactors (N - t) ≤ 3), weight t) +
        ∑ q ∈ middle, ∑ t ∈ support.filter (fun t => q ^ 2 ∣ N - t), weight t := by
  classical
  rw [← richert_square_double_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t ht
  obtain ⟨ht0, htN⟩ := hrange t ht
  have h := mul_le_mul_of_nonneg_left
    (richert_expected_score middle (outcomes t) (augmented t) (probability t) (by omega : 0 < N - t)
      (by omega : N - t < N) hy hparameter hbound (hdiv t ht) hmiddle (hcover t ht)
      (hprob t ht) (htotal t ht)) (hweight t ht)
  by_cases hadm : ArithmeticFunction.cardFactors (N - t) ≤ 3 <;> simpa [hadm, mul_add] using h

/-- Removing composite summands and the single endpoint from the admissible mass. -/
theorem admissible_mass_le_prime_representations {N : ℕ} {L : ℝ}
    (support : Finset ℕ) (weight : ℕ → ℝ) (hL : 0 ≤ L)
    (hrange : ∀ t ∈ support, t < N)
    (hweight : ∀ t ∈ support, 0 ≤ weight t)
    (hprime : ∀ t ∈ support, t.Prime → weight t ≤ L) :
    (∑ t ∈ support.filter (fun t => ArithmeticFunction.cardFactors (N - t) ≤ 3), weight t) ≤
      (((Finset.range N).filter (fun t => t.Prime ∧ 2 ≤ N - t ∧
        ArithmeticFunction.cardFactors (N - t) ≤ 3)).card : ℝ) * L +
      (∑ t ∈ support.filter (fun t => ¬ t.Prime), weight t) + L := by
  classical
  have hsplit : (∑ t ∈ support.filter (fun t => ArithmeticFunction.cardFactors (N - t) ≤ 3),
      weight t) ≤
      ∑ t ∈ support, ((if t.Prime ∧ 2 ≤ N - t ∧ ArithmeticFunction.cardFactors (N - t) ≤ 3
        then L else 0) + (if ¬ t.Prime then weight t else 0) +
        (if t = N - 1 then L else 0)) := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro t ht
    have htN := hrange t ht
    have hw := hweight t ht
    by_cases hp : t.Prime
    · have hwL := hprime t ht hp
      by_cases htwo : 2 ≤ N - t
      · have hne : t ≠ N - 1 := by omega
        by_cases hadm : ArithmeticFunction.cardFactors (N - t) ≤ 3 <;>
          simp [hp, htwo, hne, hadm, hwL]
      · have heq : t = N - 1 := by omega
        rw [ite_eq_left heq]
        by_cases hadm : ArithmeticFunction.cardFactors (N - t) ≤ 3 <;>
          simp [hp, htwo, hadm, hwL, hL]
    · have hlast : 0 ≤ (if t = N - 1 then L else 0) := by
        split
        · exact hL
        · exact le_rfl
      by_cases hadm : ArithmeticFunction.cardFactors (N - t) ≤ 3 <;>
        simp [hp, hadm] <;> linarith
  have hsubset : support.filter (fun t => t.Prime ∧ 2 ≤ N - t ∧
      ArithmeticFunction.cardFactors (N - t) ≤ 3) ⊆ (Finset.range N).filter
      (fun t => t.Prime ∧ 2 ≤ N - t ∧ ArithmeticFunction.cardFactors (N - t) ≤ 3) := by
    intro t ht
    obtain ⟨hs, ha⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hrange t hs), ha⟩
  have hcount : (∑ t ∈ support, if t.Prime ∧ 2 ≤ N - t ∧
      ArithmeticFunction.cardFactors (N - t) ≤ 3 then L else 0) ≤
      (((Finset.range N).filter (fun t => t.Prime ∧ 2 ≤ N - t ∧
        ArithmeticFunction.cardFactors (N - t) ≤ 3)).card : ℝ) * L := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsubset) hL
  have hend : (∑ t ∈ support, if t = N - 1 then L else 0) ≤ L := by
    by_cases h : N - 1 ∈ support <;> simp [h, hL]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsplit
  simpa only [Finset.sum_filter] using hsplit.trans (add_le_add (add_le_add hcount le_rfl) hend)

/-- In a fixed prime-base fiber there are at most log_p(N) possible prime powers. -/
theorem prime_power_fiber_log_bound {N p : ℕ} (hp : p.Prime) (hN : 0 < N)
    (fiber : Finset ℕ) (weight : ℕ → ℝ)
    (hrange : ∀ t ∈ fiber, t ≤ N) (hshape : ∀ t ∈ fiber, IsPrimePow t)
    (hbase : ∀ t ∈ fiber, t.minFac = p)
    (hweight : ∀ t ∈ fiber, weight t ≤ Real.log p) :
    ∑ t ∈ fiber, weight t ≤ Real.log N := by
  classical
  have hsubset : fiber ⊆ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k) := by
    intro t ht
    have hpow := (hshape t ht).minFac_pow_factorization_eq
    rw [hbase t ht] at hpow
    apply Finset.mem_image.mpr
    refine ⟨t.factorization p, Finset.mem_Icc.mpr ⟨?_, ?_⟩, hpow⟩
    · by_contra! h
      have hz : t.factorization p = 0 := by omega
      exact (hshape t ht).ne_one (by simpa [hz] using hpow.symm)
    · exact (Nat.le_log_iff_pow_le hp.one_lt hN.ne').mpr (hpow.le.trans (hrange t ht))
  have hcard : fiber.card ≤ Nat.log p N := by
    calc
      _ ≤ ((Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k)).card := Finset.card_le_card hsubset
      _ ≤ (Finset.Icc 1 (Nat.log p N)).card := Finset.card_image_le
      _ = _ := by simp
  have hlog := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos : (0 : ℝ) < p) _)
    (by exact_mod_cast Nat.pow_log_le_self p hN.ne' : (p : ℝ) ^ Nat.log p N ≤ N)
  rw [Real.log_pow] at hlog
  calc
    _ ≤ ∑ _t ∈ fiber, Real.log p := Finset.sum_le_sum hweight
    _ = (fiber.card : ℝ) * Real.log p := by simp [nsmul_eq_mul]
    _ ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_natCast_nonneg _)
    _ ≤ _ := hlog

/-- Proper prime powers have total triangular mass at most log(N) sqrt(N).
Only the elementary pointwise upper bound by the logarithm of the base is used. -/
theorem proper_prime_power_mass {N : ℕ} (hN : 0 < N)
    (support : Finset ℕ) (weight : ℕ → ℝ)
    (hrange : ∀ t ∈ support, t < N) (hshape : ∀ t ∈ support, IsPrimePow t)
    (hweight : ∀ t ∈ support, weight t ≤ Real.log t.minFac) :
    ∑ t ∈ support.filter (fun t => ¬ t.Prime), weight t ≤ Real.log N * Real.sqrt N := by
  classical
  have hbase : ∀ t ∈ support.filter (fun t => ¬ t.Prime),
      t.minFac ∈ Finset.Icc 1 (Nat.sqrt N) := by
    intro t ht
    obtain ⟨hs, hp⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_Icc.mpr ⟨Nat.minFac_pos _,
      Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by have := (hshape t hs).one_lt; omega) hp).trans
        (hrange t hs).le)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hbase weight]
  calc
    _ ≤ ∑ _p ∈ Finset.Icc 1 (Nat.sqrt N), Real.log N := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hp : p.Prime
      · apply prime_power_fiber_log_bound hp hN
        · exact fun t ht => (hrange t (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).le
        · exact fun t ht => hshape t (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
        · exact fun _ ht => (Finset.mem_filter.mp ht).2
        · intro t ht
          simpa only [← (Finset.mem_filter.mp ht).2] using
            hweight t (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
      · have hempty : ((support.filter (fun t => ¬ t.Prime)).filter
            (fun t => t.minFac = p)) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro t ht
          have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
          have he : t.minFac = p := (Finset.mem_filter.mp ht).2
          exact hp (he ▸ Nat.minFac_prime (hshape t hs).ne_one)
        simp [hempty, Real.log_natCast_nonneg]
    _ = Real.log N * (Nat.sqrt N : ℝ) := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' N)) (Real.log_natCast_nonneg _)

/-- The triangular von Mangoldt weight with the coprimality restriction of Section 2. -/
@[expose] noncomputable def triangularPrimeWeight (N t : ℕ) : ℝ :=
  if t.Coprime N then (1 - (t : ℝ) / N) * ArithmeticFunction.vonMangoldt t else 0

theorem triangularPrimeWeight_nonneg {N t : ℕ} (ht : t < N) :
    0 ≤ triangularPrimeWeight N t := by
  unfold triangularPrimeWeight
  split
  · apply mul_nonneg _ ArithmeticFunction.vonMangoldt_nonneg
    exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast (by omega : 0 < N))).mpr
      (by exact_mod_cast ht.le))
  · exact le_rfl

theorem triangularPrimeWeight_le_base_log (N t : ℕ) :
    triangularPrimeWeight N t ≤ Real.log t.minFac := by
  unfold triangularPrimeWeight
  split
  · calc
      _ ≤ ArithmeticFunction.vonMangoldt t :=
        mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
          (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      _ ≤ _ := by
        rw [ArithmeticFunction.vonMangoldt_apply]
        split <;> simp [Real.log_natCast_nonneg]
  · exact Real.log_natCast_nonneg _

/-- For the paper's actual weights, the support of a positive contribution consists
of prime powers. -/
theorem triangularPrimeWeight_primePower {N t : ℕ} (h : 0 < triangularPrimeWeight N t) :
    IsPrimePow t := by
  by_contra hn
  have hz := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn
  simp [triangularPrimeWeight, hz] at h

/-- The mass allowed by Ω(m)≤3, expressed in terms of the paper's R₃ and its
explicit endpoint and proper-prime-power errors. -/
theorem triangular_admissible_mass {N : ℕ} (hN : 0 < N) (support : Finset ℕ)
    (hrange : ∀ t ∈ support, t < N)
    (hpos : ∀ t ∈ support, 0 < triangularPrimeWeight N t) :
    (∑ t ∈ support.filter (fun t => ArithmeticFunction.cardFactors (N - t) ≤ 3),
      triangularPrimeWeight N t) ≤
      (((Finset.range N).filter (fun t => t.Prime ∧ 2 ≤ N - t ∧
        ArithmeticFunction.cardFactors (N - t) ≤ 3)).card : ℝ) * Real.log N +
      2 * Real.log N * Real.sqrt N := by
  have hpw := proper_prime_power_mass hN support (triangularPrimeWeight N) hrange
    (fun t ht => triangularPrimeWeight_primePower (hpos t ht))
    (fun t _ => triangularPrimeWeight_le_base_log N t)
  have hlog := Real.log_natCast_nonneg N
  have hend : Real.log N ≤ Real.log N * Real.sqrt N := by
    have hsqrt : 1 ≤ Real.sqrt (N : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      simpa using (by exact_mod_cast hN : (1 : ℝ) ≤ N)
    simpa using mul_le_mul_of_nonneg_left hsqrt hlog
  have hadm := admissible_mass_le_prime_representations support (triangularPrimeWeight N)
    hlog hrange (fun t ht => (hpos t ht).le) (fun t ht hp => by
      have hb := triangularPrimeWeight_le_base_log N t
      rw [hp.minFac_eq] at hb
      exact hb.trans (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (hrange t ht).le)))
  linarith

/-- The expected Richert score for the actual triangular weights is bounded by R₃,
the square-divisor progressions, and the explicit proper-power and endpoint error. -/
theorem richert_triangular_reduction {ι : Type*} {N P : ℕ} {y parameter : ℝ}
    (support middle : Finset ℕ) (outcomes : ℕ → Finset ι) (augmented : ℕ → ι → ℕ)
    (probability : ℕ → ι → ℝ) (hN : 0 < N)
    (hrange : ∀ t ∈ support, 0 < t ∧ t < N)
    (hpos : ∀ t ∈ support, 0 < triangularPrimeWeight N t)
    (hy : 1 < y) (hparameter : 0 < parameter)
    (hbound : parameter ≤ 4 - Real.log N / Real.log y)
    (hdiv : ∀ t ∈ support, ∀ b ∈ outcomes t, N - t ∣ augmented t b)
    (hmiddle : ∀ q ∈ middle, 0 < q ∧ (q : ℝ) ≤ y)
    (hcover : ∀ t ∈ support, ∀ q ∈ (N - t).primeFactors,
      q ∉ middle → q ∣ P ∨ y ≤ (q : ℝ))
    (hprob : ∀ t ∈ support, ∀ b ∈ outcomes t, 0 ≤ probability t b)
    (htotal : ∀ t ∈ support, ∑ b ∈ outcomes t, probability t b = 1) :
    (∑ t ∈ support, triangularPrimeWeight N t * ∑ b ∈ outcomes t,
      probability t b * richertOutcomeScore P (augmented t b) middle y parameter) -
      (∑ q ∈ middle, ∑ t ∈ support.filter (fun t => q ^ 2 ∣ N - t), triangularPrimeWeight N t) -
      2 * Real.log N * Real.sqrt N ≤
      Real.log N * (((Finset.range N).filter (fun t => t.Prime ∧ 2 ≤ N - t ∧
        ArithmeticFunction.cardFactors (N - t) ≤ 3)).card : ℝ) := by
  have hscore := richert_sum_expectations support middle outcomes augmented (triangularPrimeWeight N)
    probability hrange (fun t ht => (hpos t ht).le) hy hparameter hbound
    hdiv hmiddle hcover hprob htotal
  have hadm := triangular_admissible_mass hN support (fun t ht => (hrange t ht).2) hpos
  linarith

/-- The outcome obtained by inserting precisely the selected prime factors. -/
@[expose] def insertedComplement (N t : ℕ) (chosen : Finset ℕ) : ℕ :=
  (N - t) * ∏ p ∈ chosen, p

/-- The sifted mass S(A_d,P) of the artificially completed sequence. -/
@[expose] noncomputable def completedSiftMass (N P d : ℕ) (support eligible : Finset ℕ)
    (g : ℕ → ℝ) : ℝ :=
  ∑ pair ∈ support ×ˢ eligible.powerset,
    if P.Coprime (insertedComplement N pair.1 pair.2) ∧
      d ∣ insertedComplement N pair.1 pair.2 then
      triangularPrimeWeight N pair.1 * insertionWeight eligible pair.2 g else 0

/-- Enlarging the sifting product can only lower the mass of a divisible sift. -/
theorem completedSiftMass_antitone_dvd {N P₁ P₂ d : ℕ} (hP : P₁ ∣ P₂)
    (support eligible : Finset ℕ) (g : ℕ → ℝ)
    (hsupport : ∀ t ∈ support, 0 ≤ triangularPrimeWeight N t)
    (hzero : ∀ p ∈ eligible, 0 ≤ g p) (hone : ∀ p ∈ eligible, g p ≤ 1) :
    completedSiftMass N P₂ d support eligible g ≤ completedSiftMass N P₁ d support eligible g := by
  classical
  unfold completedSiftMass
  apply Finset.sum_le_sum
  intro pair hpair
  have hm := Finset.mem_product.mp hpair
  have hmass := mul_nonneg (hsupport pair.1 hm.1)
    (insertionWeight_nonneg (Finset.mem_powerset.mp hm.2) g hzero hone)
  split
  · rename_i h
    rw [ite_eq_left ⟨h.1.of_dvd_left hP, h.2⟩]
  · split
    · exact hmass
    · exact le_rfl

/-- Odd primes below the cutoffs of Section 5. -/
noncomputable abbrev oddSievePrimesBelow (x : ℝ) : Finset ℕ := oddPrimesBefore x

theorem mem_oddSievePrimesBelow {p : ℕ} {x : ℝ} :
    p ∈ oddSievePrimesBelow x ↔ (p : ℝ) < x ∧ p.Prime ∧ Odd p := by
  rw [oddSievePrimesBelow, mem_oddPrimesBefore]
  constructor
  · rintro ⟨hlt, hp, hthree⟩
    exact ⟨hlt, hp, hp.odd_of_ne_two (by omega)⟩
  · rintro ⟨hlt, hp, ⟨k, hk⟩⟩
    exact ⟨hlt, hp, by have := hp.two_le; omega⟩

/-- Odd primes up to and including the cutoffs of Section 4. -/
@[expose] noncomputable def oddSievePrimesAtMost (x : ℝ) : Finset ℕ :=
  (Finset.range (⌈x⌉₊ + 1)).filter fun p => (p : ℝ) ≤ x ∧ p.Prime ∧ Odd p

theorem mem_oddSievePrimesAtMost {p : ℕ} {x : ℝ} :
    p ∈ oddSievePrimesAtMost x ↔ (p : ℝ) ≤ x ∧ p.Prime ∧ Odd p := by
  rw [oddSievePrimesAtMost, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨Finset.mem_range.mpr ?_, h⟩⟩
  have hle : p ≤ ⌈x⌉₊ := by exact_mod_cast h.1.trans (Nat.le_ceil x)
  omega

theorem oddSieveProduct_dvd_of_le {x y : ℝ} (h : x ≤ y) :
    (∏ p ∈ oddSievePrimesBelow x, p) ∣ ∏ p ∈ oddSievePrimesBelow y, p := by
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  rcases mem_oddSievePrimesBelow.mp hp with ⟨hlt, hprime, hodd⟩
  exact mem_oddSievePrimesBelow.mpr ⟨hlt.trans_le h, hprime, hodd⟩

/-- The finite-range cutoffs use q≤z in the sifting product and z<q≤y in the penalty. -/
theorem finite_weight_prime_cutoffs (z y : ℝ) :
    (∀ q ∈ oddSievePrimesAtMost y \ oddSievePrimesAtMost z, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ y) ∧
    (∀ q : ℕ, q.Prime → Odd q → q ∉ oddSievePrimesAtMost y \ oddSievePrimesAtMost z →
      q ∣ (∏ p ∈ oddSievePrimesAtMost z, p) ∨ y ≤ (q : ℝ)) := by
  constructor
  · intro q h
    obtain ⟨hle, hp, ho⟩ := mem_oddSievePrimesAtMost.mp (Finset.mem_sdiff.mp h).1
    exact ⟨hp, ho, hle⟩
  · intro q hp ho hn
    by_cases hz : q ∈ oddSievePrimesAtMost z
    · exact Or.inl (Finset.dvd_prod_of_mem id hz)
    · exact Or.inr (le_of_not_gt (fun hy => hn (Finset.mem_sdiff.mpr
        ⟨mem_oddSievePrimesAtMost.mpr ⟨hy.le, hp, ho⟩, hz⟩)))

/-- The unbounded-range cutoffs use q<z in the sifting product and z≤q<y in the penalty. -/
theorem tail_weight_prime_cutoffs (z y : ℝ) :
    (∀ q ∈ oddSievePrimesBelow y \ oddSievePrimesBelow z, q.Prime ∧ Odd q ∧ (q : ℝ) ≤ y) ∧
    (∀ q : ℕ, q.Prime → Odd q → q ∉ oddSievePrimesBelow y \ oddSievePrimesBelow z →
      q ∣ (∏ p ∈ oddSievePrimesBelow z, p) ∨ y ≤ (q : ℝ)) := by
  constructor
  · intro q h
    obtain ⟨hlt, hp, ho⟩ := mem_oddSievePrimesBelow.mp (Finset.mem_sdiff.mp h).1
    exact ⟨hp, ho, hlt.le⟩
  · intro q hp ho hn
    by_cases hz : q ∈ oddSievePrimesBelow z
    · exact Or.inl (Finset.dvd_prod_of_mem id hz)
    · exact Or.inr (le_of_not_gt (fun hy => hn (Finset.mem_sdiff.mpr
        ⟨mem_oddSievePrimesBelow.mpr ⟨hy, hp, ho⟩, hz⟩)))

/-- Equation (3.2) for the actual insertion distribution followed by the Richert
reduction, before bounding the q² progressions. -/
theorem richert_inserted_reduction {N P : ℕ} {y parameter : ℝ}
    (support middle eligible : Finset ℕ) (g : ℕ → ℝ) (hN : 0 < N)
    (hrange : ∀ t ∈ support, 0 < t ∧ t < N)
    (hpos : ∀ t ∈ support, 0 < triangularPrimeWeight N t)
    (hy : 1 < y) (hparameter : 0 < parameter)
    (hbound : parameter ≤ 4 - Real.log N / Real.log y)
    (hmiddle : ∀ q ∈ middle, 0 < q ∧ (q : ℝ) ≤ y)
    (hcover : ∀ t ∈ support, ∀ q ∈ (N - t).primeFactors,
      q ∉ middle → q ∣ P ∨ y ≤ (q : ℝ))
    (hzero : ∀ p ∈ eligible, 0 ≤ g p) (hone : ∀ p ∈ eligible, g p ≤ 1) :
    completedSiftMass N P 1 support eligible g -
      (∑ q ∈ middle, (1 - Real.log q / Real.log y) *
        completedSiftMass N P q support eligible g) / parameter -
      (∑ q ∈ middle, ∑ t ∈ support.filter (fun t => q ^ 2 ∣ N - t),
        triangularPrimeWeight N t) - 2 * Real.log N * Real.sqrt N ≤
      Real.log N * (((Finset.range N).filter (fun t => t.Prime ∧ 2 ≤ N - t ∧
        ArithmeticFunction.cardFactors (N - t) ≤ 3)).card : ℝ) := by
  classical
  have hscore := richert_triangular_reduction support middle (fun _ => eligible.powerset)
    (insertedComplement N) (fun _ chosen => insertionWeight eligible chosen g)
    hN hrange hpos hy hparameter hbound
    (fun t _ chosen _ => dvd_mul_right (N - t) (∏ p ∈ chosen, p)) hmiddle hcover
    (fun _ _ chosen hc => insertionWeight_nonneg (Finset.mem_powerset.mp hc) g hzero hone)
    (fun _ _ => insertion_total_mass eligible g)
  have heq := richert_score_decomposition (support ×ˢ eligible.powerset)
    (fun pair => triangularPrimeWeight N pair.1 * insertionWeight eligible pair.2 g)
    (fun pair => insertedComplement N pair.1 pair.2) P middle y parameter
  unfold completedSiftMass
  simp only [one_dvd, and_true]
  rw [← heq]
  simpa only [Finset.sum_product, Finset.mul_sum, mul_assoc] using hscore

end OnePlusThree

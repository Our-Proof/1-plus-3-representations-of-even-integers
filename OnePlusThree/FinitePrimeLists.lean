import OnePlusThree.Recursion
import OnePlusThree.Expectation
import OnePlusThree.FiniteParameters
import OnePlusThree.PrimeBins
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace OnePlusThree

/-- Section 4 visits the small odd primes in decreasing order. -/
noncomputable def FiniteGridParameters.smallPrimes (p : FiniteGridParameters) : List ℕ :=
  (oddSievePrimesAtMost p.z).sort (· ≥ ·)

theorem FiniteGridParameters.smallPrimes_toFinset (p : FiniteGridParameters) :
    p.smallPrimes.toFinset = oddSievePrimesAtMost p.z := Finset.sort_toFinset _ _

theorem FiniteGridParameters.smallPrimes_nodup (p : FiniteGridParameters) :
    p.smallPrimes.Nodup := Finset.sort_nodup _ _

theorem FiniteGridParameters.smallPrimes_prod (p : FiniteGridParameters) :
    p.smallPrimes.prod = ∏ q ∈ oddSievePrimesAtMost p.z, q := by
  rw [← p.smallPrimes_toFinset]
  simpa using (List.prod_toFinset id p.smallPrimes_nodup).symm

theorem FiniteGridParameters.mem_smallPrimes {p : FiniteGridParameters} {q : ℕ} :
    q ∈ p.smallPrimes ↔ (q : ℝ) ≤ p.z ∧ q.Prime ∧ Odd q := by
  rw [← List.mem_toFinset, p.smallPrimes_toFinset, mem_oddSievePrimesAtMost]

theorem FiniteGridParameters.monotone_cost (p : FiniteGridParameters) (hh : 0 < p.h) :
    Monotone p.cost := by
  intro a b hab
  unfold FiniteGridParameters.cost
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_right _ hh.le
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hab)

theorem FiniteGridParameters.smallPrimes_cost_order (p : FiniteGridParameters) (hh : 0 < p.h) :
    p.smallPrimes.Pairwise (fun a b => p.cost b ≤ p.cost a) := by
  exact (Finset.pairwise_sort (oddSievePrimesAtMost p.z) (· ≥ ·)).imp
    (fun hab => p.monotone_cost hh hab)

theorem FiniteGridParameters.cost_le_of_le_exp (p : FiniteGridParameters) {q k : ℕ}
    (hh : 0 < p.h) (hq : 0 < q) (hbound : (q : ℝ) ≤ Real.exp ((k : ℝ) * p.h)) :
    p.cost q ≤ k :=
  Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr
    ((Real.log_le_iff_le_exp (by exact_mod_cast hq)).mpr hbound))

/-- A middle prime is coprime to every member of the sorted list of small primes. -/
theorem FiniteGridParameters.middle_coprime_small {p : FiniteGridParameters} {q r : ℕ}
    (hq : q ∈ oddSievePrimesAtMost p.y \ oddSievePrimesAtMost p.z) (hr : r ∈ p.smallPrimes) :
    q.Coprime r := by
  have hp := (mem_oddSievePrimesAtMost.mp (Finset.mem_sdiff.mp hq).1).2.1
  have hs := FiniteGridParameters.mem_smallPrimes.mp hr
  have hne : q ≠ r := fun he => (Finset.mem_sdiff.mp hq).2
    (he ▸ mem_oddSievePrimesAtMost.mpr hs)
  exact (Nat.coprime_primes hp hs.2.1).mpr hne

theorem rosser_product_mem_support_of_retained {p : FiniteGridParameters} {upper : Bool}
    {k : ℕ} {s : List ℕ} (hs : s ∈ rosserSubsets p.smallPrimes)
    (hc : rosserCoefficient p.cost upper k s ≠ 0) :
    s.prod ∈ rosserModulusSupport p.cost upper k p.smallPrimes := by
  unfold rosserModulusSupport
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨s, List.mem_filter.mpr ⟨hs, decide_eq_true hc⟩, rfl⟩)

theorem FiniteGridParameters.lower_support_le_D (p : FiniteGridParameters) (hh : 0 < p.h)
    (hZK : p.Z ≤ p.K) {d : ℕ} (hd : d ∈ rosserModulusSupport p.cost false p.K p.smallPrimes) :
    (d : ℝ) ≤ p.D := by
  apply rosserModulusSupport_le_exp hh.le (fun q _ => p.log_le_cost hh q)
    (p.smallPrimes_cost_order hh) _ hd
  intro _ q hq
  obtain ⟨hz, hp, _⟩ := FiniteGridParameters.mem_smallPrimes.mp hq
  exact (p.cost_le_of_le_exp hh hp.pos (show (q : ℝ) ≤ Real.exp (p.Z * p.h) from hz)).trans hZK

theorem FiniteGridParameters.upper_support_le_D (p : FiniteGridParameters) (hh : 0 < p.h)
    (hYK : p.Y ≤ p.K) {q d : ℕ} (hq : q ∈ oddSievePrimesAtMost p.y \ oddSievePrimesAtMost p.z)
    (hd : d ∈ rosserModulusSupport p.cost true (p.K - p.cost q) p.smallPrimes) :
    ((q * d : ℕ) : ℝ) ≤ p.D := by
  obtain ⟨hy, hp, _⟩ := mem_oddSievePrimesAtMost.mp (Finset.mem_sdiff.mp hq).1
  have hcost : p.cost q ≤ p.K :=
    (p.cost_le_of_le_exp hh hp.pos (show (q : ℝ) ≤ Real.exp (p.Y * p.h) from hy)).trans hYK
  have hsmall := rosserModulusSupport_le_exp hh.le (fun r _ => p.log_le_cost hh r)
    (p.smallPrimes_cost_order hh) (by intro he; cases he) hd
  rw [Nat.cast_mul]
  calc
    _ ≤ Real.exp ((p.cost q : ℝ) * p.h) * Real.exp (((p.K - p.cost q : ℕ) : ℝ) * p.h) :=
      mul_le_mul (Real.le_exp_of_log_le (p.log_le_cost hh q)) hsmall
        (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hcost]; rfl

theorem FiniteGridParameters.lower_retained_le_D (p : FiniteGridParameters) (hh : 0 < p.h)
    (hZK : p.Z ≤ p.K) {s : List ℕ} (hs : s ∈ rosserSubsets p.smallPrimes)
    (hc : rosserCoefficient p.cost false p.K s ≠ 0) : (s.prod : ℝ) ≤ p.D :=
  p.lower_support_le_D hh hZK (rosser_product_mem_support_of_retained hs hc)

theorem FiniteGridParameters.upper_retained_le_D (p : FiniteGridParameters) (hh : 0 < p.h)
    (hYK : p.Y ≤ p.K) {q : ℕ} (hq : q ∈ oddSievePrimesAtMost p.y \ oddSievePrimesAtMost p.z)
    {s : List ℕ} (hs : s ∈ rosserSubsets p.smallPrimes)
    (hc : rosserCoefficient p.cost true (p.K - p.cost q) s ≠ 0) :
    ((q * s.prod : ℕ) : ℝ) ≤ p.D :=
  p.upper_support_le_D hh hYK hq (rosser_product_mem_support_of_retained hs hc)

/-- In descending cost order the whole new bin precedes the previous bins. -/
theorem filter_cost_succ_of_descending {α : Type*} (cost : α → ℕ) (primes : List α)
    (ordered : primes.Pairwise (fun a b => cost b ≤ cost a)) (j : ℕ) :
    primes.filter (fun p => decide (cost p ≤ j + 1)) =
      primes.filter (fun p => decide (cost p = j + 1)) ++
        primes.filter (fun p => decide (cost p ≤ j)) := by
  induction primes with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp ordered
    by_cases hp : cost p ≤ j
    · have hall : ∀ q ∈ p :: ps, cost q ≤ j := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp
        · exact (hhead q hq).trans hp
      have hnone : (p :: ps).filter (fun q => decide (cost q = j + 1)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hq
        have := hall q hq
        simp [show cost q ≠ j + 1 by omega]
      have hsmall : (p :: ps).filter (fun q => decide (cost q ≤ j)) = p :: ps :=
        List.filter_eq_self.mpr (fun q hq => by simp [hall q hq])
      rw [hnone, hsmall, List.nil_append]
      exact List.filter_eq_self.mpr (fun q hq => by simp [(hall q hq).trans (Nat.le_succ j)])
    · by_cases he : cost p = j + 1
      · simp [he, ih htail]
      · have hbig : ¬ cost p ≤ j + 1 := by omega
        simp [hbig, he, hp, ih htail]

theorem FiniteGridParameters.smallPrimes_cost_succ (p : FiniteGridParameters) (hh : 0 < p.h)
    (j : ℕ) : p.smallPrimes.filter (fun q => decide (p.cost q ≤ j+1)) =
    p.smallPrimes.filter (fun q => decide (p.cost q = j+1)) ++
    p.smallPrimes.filter (fun q => decide (p.cost q ≤ j)) :=
  filter_cost_succ_of_descending p.cost p.smallPrimes (p.smallPrimes_cost_order hh) j

theorem FiniteGridParameters.smallPrimes_cost_zero (p : FiniteGridParameters) (hh : 0 < p.h) :
    p.smallPrimes.filter (fun q => decide (p.cost q ≤ 0)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro q hq
  have hp := (FiniteGridParameters.mem_smallPrimes.mp hq).2.1
  have hj : 0 < p.cost q := Nat.ceil_pos.mpr (div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) hh)
  simp [show ¬ p.cost q ≤ 0 by omega]

theorem FiniteGridParameters.smallPrimes_cost_last (p : FiniteGridParameters) (hh : 0 < p.h) :
    p.smallPrimes.filter (fun q => decide (p.cost q ≤ p.Z)) = p.smallPrimes := by
  apply List.filter_eq_self.mpr
  intro q hq
  have hs := FiniteGridParameters.mem_smallPrimes.mp hq
  have hj : p.cost q ≤ p.Z := p.cost_le_of_le_exp hh hs.2.1.pos hs.1
  simp [hj]

/-- The actual odd primes in the half-open logarithmic interval numbered j. -/
noncomputable def FiniteGridParameters.oddPrimeBin (p : FiniteGridParameters) (j : ℕ) :
    Finset ℕ := (primeBinIoc (((j : ℝ) - 1) * p.h) (j * p.h)).filter Odd

theorem FiniteGridParameters.smallPrimes_cost_bin (p : FiniteGridParameters) (hh : 0 < p.h)
    {j : ℕ} (hj : 0 < j) (hjZ : j ≤ p.Z) :
    (p.smallPrimes.filter (fun q => decide (p.cost q = j))).toFinset = p.oddPrimeBin j := by
  ext q
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, FiniteGridParameters.mem_smallPrimes,
    FiniteGridParameters.oddPrimeBin, Finset.mem_filter, mem_primeBinIoc]
  constructor
  · rintro ⟨⟨_, hp, hodd⟩, heq⟩
    exact ⟨⟨hp, (p.cost_eq_iff hh hp.pos hj).mp heq⟩, hodd⟩
  · rintro ⟨⟨hp, hlo, hhi⟩, hodd⟩
    refine ⟨⟨?_, hp, hodd⟩, (p.cost_eq_iff hh hp.pos hj).mpr ⟨hlo, hhi⟩⟩
    exact hhi.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hjZ : (j : ℝ) ≤ p.Z) hh.le))

/-- The integer used by a count-table transition is the number of odd primes in
its cost interval, even when the interval contains 2. -/
theorem FiniteGridParameters.smallPrimes_bin_length (p : FiniteGridParameters) (hh : 0 < p.h)
    {j : ℕ} (hj : 0 < j) (hjZ : j ≤ p.Z) :
    (p.smallPrimes.filter (fun q => decide (p.cost q = j))).length = (p.oddPrimeBin j).card := by
  rw [← p.smallPrimes_cost_bin hh hj hjZ]
  exact (List.toFinset_card_of_nodup (p.smallPrimes_nodup.filter _)).symm

/-- The intermediate-prime cost bins are the same prime intervals (4.8) bounds. -/
theorem FiniteGridParameters.middle_cost_bin (p : FiniteGridParameters) (hh : 0 < p.h)
    {j : ℕ} (hj : j ∈ p.bins) :
    ((oddSievePrimesAtMost p.y \ oddSievePrimesAtMost p.z).filter
      (fun q => p.cost q = j)) = p.oddPrimeBin j := by
  rcases Finset.mem_Icc.mp hj with ⟨hr, hl⟩
  have hpos : 0 < j := by omega
  ext q
  simp only [FiniteGridParameters.oddPrimeBin, Finset.mem_filter, Finset.mem_sdiff,
    mem_oddSievePrimesAtMost, mem_primeBinIoc]
  constructor
  · rintro ⟨⟨⟨_, hp, hodd⟩, _⟩, heq⟩
    exact ⟨⟨hp, (p.cost_eq_iff hh hp.pos hpos).mp heq⟩, hodd⟩
  · rintro ⟨⟨hp, hlo, hhi⟩, hodd⟩
    have hzj : (p.Z : ℝ) ≤ (j : ℝ) - 1 := by
      have h := (by exact_mod_cast hr : (p.Z : ℝ) + 1 ≤ j)
      linarith
    have hz : p.z < (q : ℝ) :=
      lt_of_le_of_lt (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hzj hh.le)) hlo
    have hy : (q : ℝ) ≤ p.y := hhi.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hl : (j : ℝ) ≤ p.Y) hh.le))
    exact ⟨⟨⟨hy, hp, hodd⟩, fun h => hz.not_ge h.1⟩,
      (p.cost_eq_iff hh hp.pos hpos).mpr ⟨hlo, hhi⟩⟩

theorem FiniteGridParameters.oddPrimeBin_card_le (p : FiniteGridParameters) (j : ℕ) :
    (p.oddPrimeBin j).card ≤ (primeBinIoc (((j : ℝ) - 1) * p.h) (j * p.h)).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem FiniteGridParameters.D_le_sqrt {p : FiniteGridParameters} {N : ℕ}
    (hN : 0 < N) (hlevel : (p.K : ℝ) * p.h ≤ Real.log N / 2) :
    p.D ≤ Real.sqrt N := by
  apply Real.le_sqrt_of_sq_le
  rw [FiniteGridParameters.D, sq, ← Real.exp_add]
  exact (Real.le_log_iff_exp_le (by exact_mod_cast hN)).mp (by linarith)

end OnePlusThree

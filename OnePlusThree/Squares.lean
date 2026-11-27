module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace OnePlusThree

/-- Lemma 2 at a prime-square modulus gives the local small-square bound. -/
theorem square_mass_small_prime (q : ℕ) (hq : Nat.Prime q) (mass mainTerm error : ℝ)
    (hAP : |mass - mainTerm / (Nat.totient (q ^ 2) : ℝ)| ≤ error) :
    mass ≤ mainTerm * (1 / ((q : ℝ) * ((q : ℝ) - 1))) + error := by
  have ht : Nat.totient (q ^ 2) = q * (q - 1) := by
    simpa using Nat.totient_prime_pow_succ hq 1
  rw [ht, Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one] at hAP
  have hupper := (abs_le.mp hAP).2
  calc
    mass ≤ mainTerm / ((q : ℝ) * ((q : ℝ) - 1)) + error := by linarith
    _ = _ := by ring

/-- A prime dividing `N` contributes no square-modulus mass on the coprime
support. Only `q ≥ 2` is needed. -/
theorem square_mass_zero_of_dvd (N q : ℕ) (hq : 2 ≤ q) (hqN : q ∣ N)
    (s : Finset ℕ) (weight : ℕ → ℝ) (hs : ∀ t ∈ s, t ≤ N)
    (hcop : ∀ t ∈ s, ¬ Nat.Coprime t N → weight t = 0) :
    (∑ t ∈ s.filter (fun t => q ^ 2 ∣ N - t), weight t) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro t ht
  obtain ⟨ht, hd⟩ := Finset.mem_filter.mp ht
  apply hcop t ht
  intro h
  have hdiv : q ∣ N - t := dvd_trans (show q ∣ q ^ 2 from ⟨q, by ring⟩) hd
  have hqt : q ∣ t := by
    have ht' := Nat.dvd_sub hqN hdiv
    rwa [Nat.sub_sub_self (hs t ht)] at ht'
  have hone := Nat.eq_one_of_dvd_coprimes h hqt hqN
  omega

/-- Each positive complement divisible by `q^2` is determined by its quotient,
which ranges from one to `N / q^2`. This proves the large-modulus estimate
directly for the original weighted progression. -/
theorem square_mass_of_multiples (N q : ℕ) (hq : 0 < q) (s : Finset ℕ)
    (weight : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L) (hs : ∀ t ∈ s, t < N)
    (hw : ∀ t ∈ s, weight t ≤ L) :
    (∑ t ∈ s.filter (fun t => q ^ 2 ∣ N - t), weight t) ≤
      (N : ℝ) * L * (1 / (q : ℝ) ^ 2) := by
  classical
  have hq2 : 0 < q ^ 2 := pow_pos hq _
  have hcard : (s.filter (fun t => q ^ 2 ∣ N - t)).card ≤ N / q ^ 2 := by
    have hbound :
        (s.filter (fun t => q ^ 2 ∣ N - t)).card ≤ (Finset.Icc 1 (N / q ^ 2)).card := by
      apply Finset.card_le_card_of_injOn (fun t => (N - t) / q ^ 2)
      · intro t ht
        obtain ⟨ht, hd⟩ := Finset.mem_filter.mp ht
        apply Finset.mem_Icc.mpr
        constructor
        · apply (Nat.le_div_iff_mul_le hq2).mpr
          simpa using Nat.le_of_dvd (Nat.sub_pos_of_lt (hs t ht)) hd
        · exact Nat.div_le_div_right (Nat.sub_le _ _)
      · intro t ht u hu heq
        obtain ⟨ht, htd⟩ := Finset.mem_filter.mp ht
        obtain ⟨hu, hud⟩ := Finset.mem_filter.mp hu
        have heq' : (N - t) / q ^ 2 = (N - u) / q ^ 2 := heq
        have hequal := congrArg (fun n : ℕ => n * q ^ 2) heq'
        change (N - t) / q ^ 2 * q ^ 2 = (N - u) / q ^ 2 * q ^ 2 at hequal
        rw [Nat.div_mul_cancel htd, Nat.div_mul_cancel hud] at hequal
        have := hs t ht
        have := hs u hu
        omega
    simpa using hbound
  have hreal : ((s.filter (fun t => q ^ 2 ∣ N - t)).card : ℝ) ≤ (N : ℝ) / (q : ℝ) ^ 2 := by
    refine (show ((s.filter (fun t => q ^ 2 ∣ N - t)).card : ℝ) ≤ (N / q ^ 2 : ℕ) by
      exact_mod_cast hcard).trans ?_
    apply (le_div_iff₀ (pow_pos (by exact_mod_cast hq : 0 < (q : ℝ)) 2)).mpr
    exact_mod_cast Nat.div_mul_le_self N (q ^ 2)
  calc
    _ ≤ ∑ t ∈ s.filter (fun t => q ^ 2 ∣ N - t), L :=
      Finset.sum_le_sum (fun t ht => hw t (Finset.mem_filter.mp ht).1)
    _ = ((s.filter (fun t => q ^ 2 ∣ N - t)).card : ℝ) * L := by simp
    _ ≤ (N : ℝ) / (q : ℝ) ^ 2 * L := mul_le_mul_of_nonneg_right hreal hL
    _ = _ := by ring

/-- The integer tail comparison in the large-square part of Lemma 3.
The statement applies to every finite set of integers above the real cutoff. -/
theorem reciprocal_square_tail (s : Finset ℕ) (cutoff : ℝ)
    (hc : 1 < cutoff) (hs : ∀ q ∈ s, cutoff ≤ (q : ℝ)) :
    (∑ q ∈ s, 1 / (q : ℝ) ^ 2) ≤ 1 / (cutoff - 1) := by
  classical
  induction s using Finset.induction_on_min generalizing cutoff with
  | empty => simpa using (show 0 ≤ 1 / (cutoff - 1) by positivity)
  | insert q s hmin ih =>
    have hq := hs q (Finset.mem_insert_self q s)
    have hqone : 1 < (q : ℝ) := lt_of_lt_of_le hc hq
    have hqpos : 0 < (q : ℝ) := by linarith
    have htail := ih ((q : ℝ) + 1) (by linarith) (by
      intro k hk
      exact_mod_cast (Nat.succ_le_of_lt (hmin k hk)))
    rw [add_sub_cancel_right] at htail
    have hstep : 1 / (q : ℝ) ^ 2 + 1 / (q : ℝ) ≤ 1 / ((q : ℝ) - 1) := by
      have hqm : 0 < (q : ℝ) - 1 := by linarith
      field_simp
      nlinarith
    rw [Finset.sum_insert (fun h => (lt_irrefl q) (hmin q h))]
    exact (add_le_add le_rfl htail).trans <| hstep.trans
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))

/-- The telescoping integer majorant used for M₂ in both sieve ranges. -/
theorem reciprocal_consecutive_tail (s : Finset ℕ) (cutoff : ℝ)
    (hc : 1 < cutoff) (hs : ∀ q ∈ s, cutoff ≤ (q : ℝ)) :
    (∑ q ∈ s, 1 / ((q : ℝ) * ((q : ℝ) - 1))) ≤ 1 / (cutoff - 1) := by
  classical
  induction s using Finset.induction_on_min generalizing cutoff with
  | empty => simpa using (show 0 ≤ 1 / (cutoff - 1) by positivity)
  | insert q s hmin ih =>
    have hq := hs q (Finset.mem_insert_self q s)
    have hqpos : 0 < (q : ℝ) := by linarith
    have hqm : 0 < (q : ℝ) - 1 := by linarith
    have htail := ih ((q : ℝ) + 1) (by linarith) (by
      intro k hk
      exact_mod_cast (Nat.succ_le_of_lt (hmin k hk)))
    rw [add_sub_cancel_right] at htail
    have hstep : 1 / ((q : ℝ) * ((q : ℝ) - 1)) + 1 / (q : ℝ) =
        1 / ((q : ℝ) - 1) := by
      field_simp
      ring
    rw [Finset.sum_insert (fun h => (lt_irrefl q) (hmin q h))]
    calc
      _ ≤ 1 / ((q : ℝ) * ((q : ℝ) - 1)) + 1 / (q : ℝ) :=
        add_le_add le_rfl htail
      _ = _ := hstep
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

/-- At an integer cutoff T, the omitted M₂ tail costs at most 1/T;
the certificate uses T=10000. -/
theorem reciprocal_consecutive_truncation (s : Finset ℕ) (T : ℕ) (hT : 0 < T) :
    (∑ q ∈ s, 1 / ((q : ℝ) * ((q : ℝ) - 1))) ≤
      (∑ q ∈ s.filter (fun q => q ≤ T), 1 / ((q : ℝ) * ((q : ℝ) - 1))) + 1 / (T : ℝ) := by
  classical
  have htail := reciprocal_consecutive_tail (s.filter (fun q => ¬ q ≤ T)) ((T : ℝ) + 1)
    (by have : 0 < (T : ℝ) := by exact_mod_cast hT
        linarith)
    (fun q hq => by
      have hlt : T < q := lt_of_not_ge (Finset.mem_filter.mp hq).2
      exact_mod_cast (Nat.succ_le_of_lt hlt))
  rw [add_sub_cancel_right] at htail
  rw [← Finset.sum_filter_add_sum_filter_not s (fun q => q ≤ T)]
  exact add_le_add le_rfl htail

/-- The number of positive integers in the small-square part is at most the cutoff. -/
theorem small_square_count (s : Finset ℕ) (cutoff : ℝ) (hc : 0 ≤ cutoff)
    (hs : ∀ q ∈ s, 0 < q) :
    ((s.filter (fun q : ℕ => (q : ℝ) ≤ cutoff)).card : ℝ) ≤ cutoff := by
  classical
  have hsub : s.filter (fun q : ℕ => (q : ℝ) ≤ cutoff) ⊆ Finset.Icc 1 ⌊cutoff⌋₊ := by
    intro q hq
    obtain ⟨hq, hle⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨hs q hq, (Nat.le_floor_iff hc).mpr hle⟩
  have hcard := Finset.card_le_card hsub
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact (show ((s.filter (fun q : ℕ => (q : ℝ) ≤ cutoff)).card : ℝ)
      ≤ (⌊cutoff⌋₊ : ℝ) by exact_mod_cast hcard).trans (Nat.floor_le hc)

/-- Aggregation of the local small-modulus and elementary large-modulus estimates.
`squareMass q` is the original progression mass at modulus `q²`. -/
theorem square_mass_bound (middle : Finset ℕ) (squareMass : ℕ → ℝ)
    (cutoff mainTerm error largeCost : ℝ) (hc : 1 < cutoff) (hX : 0 ≤ mainTerm)
    (hE : 0 ≤ error) (hC : 0 ≤ largeCost) (hm : ∀ q ∈ middle, 2 ≤ q)
    (hsmall : ∀ q ∈ middle, (q : ℝ) ≤ cutoff →
      squareMass q ≤ mainTerm * (1 / ((q : ℝ) * ((q : ℝ) - 1))) + error)
    (hlarge : ∀ q ∈ middle, cutoff < (q : ℝ) →
      squareMass q ≤ largeCost * (1 / (q : ℝ) ^ 2)) :
    (∑ q ∈ middle, squareMass q) ≤
      mainTerm * (∑ q ∈ middle, 1 / ((q : ℝ) * ((q : ℝ) - 1))) +
      cutoff * error + largeCost * (1 / (cutoff - 1)) := by
  classical
  have hsmallSum := Finset.sum_le_sum (s := middle.filter (fun q : ℕ => (q : ℝ) ≤ cutoff))
    (fun q hq => hsmall q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsmallSum
  have hlargeSum := Finset.sum_le_sum (s := middle.filter (fun q : ℕ => ¬ (q : ℝ) ≤ cutoff))
    (fun q hq => hlarge q (Finset.mem_filter.mp hq).1 (lt_of_not_ge (Finset.mem_filter.mp hq).2))
  rw [← Finset.mul_sum] at hlargeSum
  have hmain :
      (∑ q ∈ middle.filter (fun q : ℕ => (q : ℝ) ≤ cutoff), 1 / ((q : ℝ) * ((q : ℝ) - 1))) ≤
      ∑ q ∈ middle, 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro q hq _
    have htwo : (2 : ℝ) ≤ q := by exact_mod_cast hm q hq
    have hsub : 0 ≤ (q : ℝ) - 1 := by linarith
    positivity
  have hcount := small_square_count middle cutoff (by linarith) (fun q hq => by
    have := hm q hq
    omega)
  have htail := reciprocal_square_tail
    (middle.filter (fun q : ℕ => ¬ (q : ℝ) ≤ cutoff)) cutoff hc (fun q hq =>
      le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hq).2))
  rw [← Finset.sum_filter_add_sum_filter_not middle (fun q : ℕ => (q : ℝ) ≤ cutoff)]
  exact add_le_add
    (hsmallSum.trans (add_le_add (mul_le_mul_of_nonneg_left hmain hX)
      (mul_le_mul_of_nonneg_right hcount hE)))
    (hlargeSum.trans (mul_le_mul_of_nonneg_left htail hC))

/-- The correction `J(L)` in equation (3.4). -/
@[expose] noncomputable def weightedReductionError (L : ℝ) : ℝ :=
  0.54 * L * Real.exp (-(L / 4)) + 2 * L / (Real.exp (L / 4) - 1) +
    4 * L * Real.exp (-(L / 2))

theorem weightedReductionError_eq (L : ℝ) :
    weightedReductionError L =
      0.54 * L * Real.exp (-(L / 4)) + 2 * L / (Real.exp (L / 4) - 1) +
        4 * L * Real.exp (-(L / 2)) := rfl

/-- Equation (3.3) from the expectation estimate and the two pointwise
square-modulus estimates. Here `N = exp L` and `X = N/2`. -/
theorem weighted_reduction_from_square_estimates
    (middle : Finset ℕ) (squareMass : ℕ → ℝ) (L representations weightedScore : ℝ)
    (hL : 0 < L) (hm : ∀ q ∈ middle, 2 ≤ q)
    (hsmall : ∀ q ∈ middle, (q : ℝ) ≤ Real.exp (L / 4) →
      squareMass q ≤ Real.exp L / 2 * (1 / ((q : ℝ) * ((q : ℝ) - 1))) +
        0.27 * L * Real.exp (L / 2))
    (hlarge : ∀ q ∈ middle, Real.exp (L / 4) < (q : ℝ) →
      squareMass q ≤ Real.exp L * L * (1 / (q : ℝ) ^ 2))
    (hweighted : weightedScore - (∑ q ∈ middle, squareMass q) -
      2 * L * Real.exp (L / 2) ≤ L * representations) :
    weightedScore - Real.exp L / 2 *
      ((∑ q ∈ middle, 1 / ((q : ℝ) * ((q : ℝ) - 1))) + weightedReductionError L) ≤
      L * representations := by
  have hcut : 1 < Real.exp (L / 4) := Real.one_lt_exp_iff.mpr (by linarith)
  have htotal := square_mass_bound middle squareMass (Real.exp (L / 4)) (Real.exp L / 2)
    (0.27 * L * Real.exp (L / 2)) (Real.exp L * L) hcut (by positivity)
    (by positivity) (by positivity) hm hsmall hlarge
  have hhalf : Real.exp (L / 2) = Real.exp (L / 4) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hfull : Real.exp L = Real.exp (L / 4) ^ 4 := by
    calc
      Real.exp L = Real.exp (L / 2 + L / 2) := by congr 1; ring
      _ = Real.exp (L / 4) ^ 4 := by rw [Real.exp_add, hhalf]; ring
  have hnormalize : Real.exp L / 2 * weightedReductionError L =
      Real.exp (L / 4) * (0.27 * L * Real.exp (L / 2)) +
      Real.exp L * L * (1 / (Real.exp (L / 4) - 1)) + 2 * L * Real.exp (L / 2) := by
    unfold weightedReductionError
    rw [Real.exp_neg, Real.exp_neg, hhalf, hfull]
    have hne : Real.exp (L / 4) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hden : Real.exp (L / 4) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [mul_add, hnormalize]
  linarith

/-- Paper-scale form of (3.3). The two analytic inputs are Lemma 2 on the
original weighted progressions and the inequality from taking the expected
Richert score. The finite square costs are estimated within the proof. -/
theorem weighted_reduction_from_progressions
    {N : ℕ} (hN : 1 < N) (support middle : Finset ℕ) (weight : ℕ → ℝ)
    (representations weightedScore : ℝ)
    (hs : ∀ t ∈ support, t < N) (hw : ∀ t ∈ support, weight t ≤ Real.log N)
    (hcop : ∀ t ∈ support, ¬ Nat.Coprime t N → weight t = 0)
    (hm : ∀ q ∈ middle, q.Prime ∧ Odd q)
    (hAP : ∀ d : ℕ, Odd d → (d : ℝ) ≤ Real.sqrt N → d.Coprime N →
      |(∑ t ∈ support.filter (fun t => d ∣ N - t), weight t) -
        ((N : ℝ) / 2) / (Nat.totient d : ℝ)| ≤ 0.27 * Real.log N * Real.sqrt N)
    (hweighted : weightedScore -
      (∑ q ∈ middle, ∑ t ∈ support.filter (fun t => q ^ 2 ∣ N - t), weight t) -
      2 * Real.log N * Real.sqrt N ≤ Real.log N * representations) :
    weightedScore - (N : ℝ) / 2 *
      ((∑ q ∈ middle, 1 / ((q : ℝ) * ((q : ℝ) - 1))) + weightedReductionError (Real.log N)) ≤
      Real.log N * representations := by
  have hnpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hexp : Real.exp (Real.log N / 2) = Real.sqrt N := by
    rw [Real.exp_half, Real.exp_log hnpos]
  have hcut : Real.exp (Real.log N / 4) ^ 2 = Real.sqrt N := by
    rw [sq, ← Real.exp_add, ← hexp]
    congr 1; ring
  have hnt := Real.exp_log hnpos
  have h := weighted_reduction_from_square_estimates middle
    (fun q => ∑ t ∈ support.filter (fun t => q ^ 2 ∣ N - t), weight t)
    (Real.log N) representations weightedScore hlog (fun q hq => (hm q hq).1.two_le)
  rw [hnt, hexp] at h
  apply h
  · intro q hq hle
    obtain ⟨hp, hodd⟩ := hm q hq
    by_cases hd : q ∣ N
    · rw [square_mass_zero_of_dvd N q hp.two_le hd support weight (fun t ht => (hs t ht).le) hcop]
      have hqpos : (1 : ℝ) < q := by exact_mod_cast hp.one_lt
      have hqm : 0 ≤ (q : ℝ) - 1 := by linarith
      positivity
    · apply square_mass_small_prime q hp
      apply hAP _ hodd.pow _ (Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr hd))
      rw [Nat.cast_pow, ← hcut]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
  · intro q hq _
    exact square_mass_of_multiples N q (hm q hq).1.pos support weight (Real.log N)
      hlog.le hs hw
  · exact hweighted

/-- The comparison underlying all three decreasing summands of `J`. -/
private theorem mul_exp_scale_comparison {x y scale : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hscale : 1 ≤ scale * x) :
    y * Real.exp (scale * x) ≤ x * Real.exp (scale * y) := by
  have hlinear : y ≤ x * (scale * (y - x) + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hscale) (sub_nonneg.mpr hxy)]
  have hexp := hlinear.trans (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (scale * (y - x))) hx)
  calc
    y * Real.exp (scale * x) ≤
        (x * Real.exp (scale * (y - x))) * Real.exp (scale * x) :=
      mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = x * Real.exp (scale * y) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- In particular the error term is antitone throughout the range of Lemma 3. -/
theorem weightedReductionError_antitone {x y : ℝ} (hx : 4 ≤ x) (hxy : x ≤ y) :
    weightedReductionError y ≤ weightedReductionError x := by
  have h4 := mul_exp_scale_comparison (scale := 1 / 4) (by linarith : 0 ≤ x)
    hxy (by linarith)
  have h2 := mul_exp_scale_comparison (scale := 1 / 2) (by linarith : 0 ≤ x)
    hxy (by linarith)
  rw [show 1 / 4 * x = x / 4 by ring, show 1 / 4 * y = y / 4 by ring] at h4
  rw [show 1 / 2 * x = x / 2 by ring, show 1 / 2 * y = y / 2 by ring] at h2
  have hfirst : y / Real.exp (y / 4) ≤ x / Real.exp (x / 4) :=
    (div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).mpr h4
  have hlast : y / Real.exp (y / 2) ≤ x / Real.exp (x / 2) :=
    (div_le_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)).mpr h2
  have hmiddle : y / (Real.exp (y / 4) - 1) ≤ x / (Real.exp (x / 4) - 1) := by
    apply (div_le_div_iff₀
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))).mpr
    linarith
  unfold weightedReductionError
  simp only [Real.exp_neg, div_eq_mul_inv] at *
  linarith

end OnePlusThree

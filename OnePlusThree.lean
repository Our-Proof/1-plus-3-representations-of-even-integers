module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace OnePlusThree

/-- The logarithmic identity in the proof of Lemma 3. Multiplicities are retained. -/
theorem richert_factor_sum (m : ℕ) (y : ℝ) :
    (∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * (1 - Real.log q / Real.log y)) =
      (ArithmeticFunction.cardFactors m : ℝ) - Real.log m / Real.log y := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Real.log_nat_eq_sum_factorization m]
  simp only [Finsupp.sum, Nat.support_factorization, Nat.cast_sum]
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- The nonpositive-score step of Lemma 3, after the small-prime sift succeeds.
The hypotheses on the middle primes allow either convention at the sieve endpoints. -/
theorem richert_score_nonpos {m N augmented : ℕ} {y parameter : ℝ}
    (middle : Finset ℕ) (hm : 0 < m) (hmN : m < N) (hy : 1 < y)
    (hparameter : 0 < parameter)
    (hbound : parameter ≤ 4 - Real.log N / Real.log y)
    (hmany : 4 ≤ ArithmeticFunction.cardFactors m)
    (hdiv : m ∣ augmented)
    (hmiddle : ∀ q ∈ middle, 0 < q ∧ (q : ℝ) ≤ y)
    (hsift : ∀ q ∈ m.primeFactors, q ∉ middle → y ≤ (q : ℝ))
    (hsquare : ∀ q ∈ middle, ¬ q ^ 2 ∣ m) :
    1 - (∑ q ∈ middle.filter (fun q => q ∣ augmented),
      (1 - Real.log q / Real.log y)) / parameter ≤ 0 := by
  classical
  have hlog := Real.log_pos hy
  have hpenalty :
      (∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * (1 - Real.log q / Real.log y)) ≤
        ∑ q ∈ middle.filter (fun q => q ∣ augmented), (1 - Real.log q / Real.log y) := by
    calc
      _ ≤ ∑ q ∈ m.primeFactors.filter (fun q => q ∈ middle),
          (1 - Real.log q / Real.log y) := by
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
        by_cases h : q ∈ middle
        · have hone : m.factorization q = 1 := by
            have hpos := hp.factorization_pos_of_dvd hm.ne' hd
            have hlt := hsquare q h
            rw [hp.pow_dvd_iff_le_factorization hm.ne'] at hlt
            omega
          simp [h, hone]
        · simp only [ite_eq_right h]
          apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
          have hle := Real.log_le_log (lt_trans zero_lt_one hy) (hsift q hq h)
          exact sub_nonpos.mpr ((le_div_iff₀ hlog).mpr (by simpa using hle))
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          obtain ⟨hf, hw⟩ := Finset.mem_filter.mp hq
          exact Finset.mem_filter.mpr ⟨hw, dvd_trans (Nat.mem_primeFactors.mp hf).2.1 hdiv⟩
        · intro q hq _
          obtain ⟨hp, hle⟩ := hmiddle q (Finset.mem_filter.mp hq).1
          have hle' := Real.log_le_log (by exact_mod_cast hp) hle
          exact sub_nonneg.mpr ((div_le_iff₀ hlog).mpr (by simpa using hle'))
  rw [richert_factor_sum] at hpenalty
  have hlogs : Real.log (m : ℝ) / Real.log y < Real.log (N : ℝ) / Real.log y :=
    div_lt_div_of_pos_right (Real.log_lt_log (by exact_mod_cast hm) (by exact_mod_cast hmN)) hlog
  have hcount : (4 : ℝ) ≤ (ArithmeticFunction.cardFactors m : ℝ) := by exact_mod_cast hmany
  apply sub_nonpos.mpr
  apply (le_div_iff₀ hparameter).mpr
  linarith

/-- The individual score of Lemma 3, including failure of the first sift and
the correction for every middle prime whose square divides the original complement. -/
theorem richert_pointwise {m N augmented P : ℕ} {y parameter : ℝ}
    (middle : Finset ℕ) (hm : 0 < m) (hmN : m < N) (hy : 1 < y)
    (hparameter : 0 < parameter)
    (hbound : parameter ≤ 4 - Real.log N / Real.log y)
    (hdiv : m ∣ augmented)
    (hmiddle : ∀ q ∈ middle, 0 < q ∧ (q : ℝ) ≤ y)
    (hcover : ∀ q ∈ m.primeFactors, q ∉ middle → q ∣ P ∨ y ≤ (q : ℝ)) :
    (if P.Coprime augmented then
      1 - (∑ q ∈ middle.filter (fun q => q ∣ augmented),
        (1 - Real.log q / Real.log y)) / parameter else 0) -
        ((middle.filter (fun q => q ^ 2 ∣ m)).card : ℝ) ≤
      if ArithmeticFunction.cardFactors m ≤ 3 then 1 else 0 := by
  classical
  have hcost : 0 ≤ (∑ q ∈ middle.filter (fun q => q ∣ augmented),
      (1 - Real.log q / Real.log y)) / parameter := by
    apply div_nonneg _ hparameter.le
    apply Finset.sum_nonneg
    intro q hq
    obtain ⟨hp, hle⟩ := hmiddle q (Finset.mem_filter.mp hq).1
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (Real.log_pos hy)).mpr
    simpa using Real.log_le_log (by exact_mod_cast hp) hle
  have hcard := Nat.cast_nonneg (α := ℝ) (middle.filter (fun q => q ^ 2 ∣ m)).card
  by_cases hadm : ArithmeticFunction.cardFactors m ≤ 3
  · rw [ite_eq_left hadm]
    split <;> linarith
  rw [ite_eq_right hadm]
  by_cases hcop : P.Coprime augmented
  · rw [ite_eq_left hcop]
    by_cases hsquare : ∃ q ∈ middle, q ^ 2 ∣ m
    · obtain ⟨q, hw, hd⟩ := hsquare
      have hcount : 1 ≤ (middle.filter (fun p => p ^ 2 ∣ m)).card :=
        Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hw, hd⟩⟩
      have hcount' : (1 : ℝ) ≤ ((middle.filter (fun p => p ^ 2 ∣ m)).card : ℝ) := by
        exact_mod_cast hcount
      linarith
    · have hsift : ∀ q ∈ m.primeFactors, q ∉ middle → y ≤ (q : ℝ) := by
        intro q hq hnot
        rcases hcover q hq hnot with hd | hle
        · obtain ⟨hp, hqm, _⟩ := Nat.mem_primeFactors.mp hq
          exact (hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hd (dvd_trans hqm hdiv))).elim
        · exact hle
      have hscore := richert_score_nonpos middle hm hmN hy hparameter hbound
        (by omega) hdiv hmiddle hsift (fun q hw hd => hsquare ⟨q, hw, hd⟩)
      linarith
  · rw [ite_eq_right hcop]
    linarith

end OnePlusThree

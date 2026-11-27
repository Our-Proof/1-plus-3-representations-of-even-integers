import OnePlusThree.PaperCore
import OnePlusThree.LeeNosalSource
import OnePlusThree.ElementaryEndpoints

namespace OnePlusThree

/-- The representation counted in the introduction, with multiplicity in the complement. -/
theorem r3_representation_iff (N : ℕ) :
    1 ≤ representationCount N ↔
      ∃ p m : ℕ, p.Prime ∧ 2 ≤ m ∧ ArithmeticFunction.cardFactors m ≤ 3 ∧ p + m = N := by
  rw [representationCount_eq]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Finset.card_pos.mp h
    obtain ⟨hpN, hprime, htwo, homega⟩ := Finset.mem_filter.mp hp
    have := Finset.mem_range.mp hpN
    exact ⟨p, N - p, hprime, htwo, homega, by omega⟩
  · rintro ⟨p, m, hprime, htwo, homega, rfl⟩
    apply Finset.card_pos.mpr
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime, ?_, ?_⟩⟩
    · simpa using htwo
    · simpa using homega

/-- Combine the three estimates in Section 4, respecting their common endpoints. -/
theorem r3_from_three_ranges (N : ℕ) (hL : 42.83 ≤ Real.log N)
    (low : 42.83 ≤ Real.log N → Real.log N ≤ 70 → 0.485 * N / (Real.log N)^2 < representationCount N)
    (mid : 70 ≤ Real.log N → Real.log N ≤ 200 →
      0.431 * N / (Real.log N)^2 < representationCount N)
    (high : 200 ≤ Real.log N → 0.410 * N / (Real.log N)^2 < representationCount N) :
    0.410 * N / (Real.log N)^2 < representationCount N := by
  have weaken (c : ℝ) (hc : 0.410 ≤ c) :
      0.410 * N / (Real.log N)^2 ≤ c * N / (Real.log N)^2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N)) (sq_nonneg _)
  by_cases h₇₀ : Real.log N ≤ 70
  · exact (weaken _ (by norm_num : (0.410:ℝ) ≤ 0.485)).trans_lt (low hL h₇₀)
  by_cases h₂₀₀ : Real.log N ≤ 200
  · exact (weaken _ (by norm_num : (0.410:ℝ) ≤ 0.431)).trans_lt
      (mid (le_of_lt (lt_of_not_ge h₇₀)) h₂₀₀)
  exact high (le_of_lt (lt_of_not_ge h₂₀₀))

/-- Use the published finite Goldbach theorem below the analytic threshold. -/
theorem r3_existence_of_quantitative (low : OliveiraHerzogPardiCitation)
    (N : ℕ) (heven : Even N) (hfour : 4 ≤ N)
    (quantitative : 42.83 ≤ Real.log N →
      0.410 * N / (Real.log N)^2 < representationCount N) :
    ∃ p m : ℕ, p.Prime ∧ 2 ≤ m ∧ ArithmeticFunction.cardFactors m ≤ 3 ∧ p + m = N := by
  apply (r3_representation_iff N).mp
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  by_cases h : 42.83 ≤ Real.log N
  · have hpos : 0 < Real.log N := by linarith
    have hc : (0:ℝ) < representationCount N :=
      lt_trans (by positivity : (0:ℝ) < 0.410 * N / (Real.log N)^2) (quantitative h)
    exact_mod_cast hc
  · have hsmall := (Real.log_lt_iff_lt_exp hN).mp (lt_of_not_ge h)
    have hNmax : N ≤ 4 * 10^18 := by exact_mod_cast (hsmall.trans goldbach_endpoint_overlap).le
    obtain ⟨p, q, hp, hq, hsum⟩ := low.project_low N heven hfour hNmax
    exact representationCount_of_prime_pair hp hq hsum

end OnePlusThree

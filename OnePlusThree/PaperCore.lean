module

public import OnePlusThree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

public section
namespace OnePlusThree

/-- The representation count in Theorem 1; complementary factors are counted
with multiplicity, and the complement 1 is excluded. -/
@[expose] def representationCount (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun p => p.Prime ∧ 2 ≤ N - p ∧
    ArithmeticFunction.cardFactors (N - p) ≤ 3).card

theorem representationCount_eq (N : ℕ) : representationCount N =
    ((Finset.range N).filter fun p => p.Prime ∧ 2 ≤ N - p ∧
      ArithmeticFunction.cardFactors (N - p) ≤ 3).card := rfl

theorem representationCount_of_prime_pair {N p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (h : p + q = N) : 1 ≤ representationCount N := by
  have hq₂ := hq.two_le
  have hsub : N - p = q := by omega
  apply Finset.card_pos.mpr
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, ?_, ?_⟩⟩
  · omega
  · rw [hsub, ArithmeticFunction.cardFactors_apply_prime hq]
    decide

/-- Section 6. The two analytic branches are explicit hypotheses of this
assembly lemma. The low-range input is the published prime-pair computation. -/
theorem assemble_representation_ranges
    (low : ∀ N : ℕ, Even N → 4 ≤ N → N ≤ 4 * 10 ^ 18 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N)
    (overlap : Real.exp (42.83 : ℝ) < (4 * 10 ^ 18 : ℕ))
    (finite : ∀ N : ℕ, Even N → 4 ≤ N → 42.83 ≤ Real.log N → Real.log N ≤ 12000 →
      0.423363 * N / (Real.log N) ^ 2 ≤ representationCount N)
    (tail : ∀ N : ℕ, Even N → 4 ≤ N → 12000 ≤ Real.log N →
      0.27 * N / (Real.log N) ^ 2 < representationCount N)
    (N : ℕ) (heven : Even N) (hfour : 4 ≤ N) :
    1 ≤ representationCount N ∧
      (42.83 ≤ Real.log N → 0.27 * N / (Real.log N) ^ 2 < representationCount N) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlarge (h : 42.83 ≤ Real.log N) :
      0.27 * N / (Real.log N) ^ 2 < representationCount N := by
    by_cases h₁ : Real.log N ≤ 12000
    · have hlog : 0 < Real.log N := by linarith
      exact lt_of_lt_of_le (div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right (by norm_num : (0.27 : ℝ) < 0.423363) hN)
        (sq_pos_of_pos hlog)) (finite N heven hfour h h₁)
    · exact tail N heven hfour (le_of_lt (lt_of_not_ge h₁))
  refine ⟨?_, hlarge⟩
  by_cases h : 42.83 ≤ Real.log N
  · have hlog : 0 < Real.log N := by linarith
    have hcount : (0 : ℝ) < representationCount N :=
      lt_trans (by positivity : (0 : ℝ) < 0.27 * N / (Real.log N) ^ 2) (hlarge h)
    exact_mod_cast hcount
  · have hsmall : (N : ℝ) < Real.exp 42.83 := (Real.log_lt_iff_lt_exp hN).mp (lt_of_not_ge h)
    have hc : N ≤ 4 * 10 ^ 18 := by exact_mod_cast (le_of_lt (lt_trans hsmall overlap))
    obtain ⟨p, q, hp, hq, hadd⟩ := low N heven hfour hc
    exact representationCount_of_prime_pair hp hq hadd

end OnePlusThree

import OnePlusThree.R3LowDefs
import OnePlusThree.R3LowSieve

open scoped BigOperators

namespace OnePlusThree

noncomputable def r3LowCutoff (L t : ℝ) : ℝ :=
  if t ≤ L/2-14 then 38 else if t ≤ L/2-9 then 14 else 4

theorem r3LowCutoff_admissible (L t z : ℝ) (hz : 58 ≤ z) :
    2 ≤ r3LowCutoff L t ∧ r3LowCutoff L t ≤ z := by
  unfold r3LowCutoff
  split <;> first | split <;> constructor <;> linarith | constructor <;> linarith

theorem r3Low_weighted_trials (S : Finset ℕ) (L : ℝ) (weight : ℕ → ℝ)
    (total : (∑ q ∈ S, weight q) ≤ 0.213+0.01423*L)
    (tail₁ : (∑ q ∈ S.filter (fun q : ℕ => L/2-14 < Real.log q), weight q) ≤
      r3PrimeW (L/2-14) (0.43*L))
    (tail₂ : (∑ q ∈ S.filter (fun q : ℕ => L/2-9 < Real.log q), weight q) ≤
      r3PrimeW (L/2-9) (0.43*L)) :
    (∑ q ∈ S, weight q * tailSieveVolume (r3LowCutoff L (Real.log q)))/(72/43) ≤ r3LowMain L := by
  classical
  have he : (∑ q ∈ S, weight q * tailSieveVolume (r3LowCutoff L (Real.log q))) =
      (51765/262144)*(∑ q ∈ S, weight q) +
      (33/128-51765/262144)*(∑ q ∈ S.filter (fun q : ℕ => L/2-14 < Real.log q), weight q) +
      (1/2-33/128)*(∑ q ∈ S.filter (fun q : ℕ => L/2-9 < Real.log q), weight q) := by
    simp only [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    by_cases h₁ : Real.log q ≤ L/2-14
    · have h₂ : Real.log q ≤ L/2-9 := by linarith
      simp [r3LowCutoff,h₁,h₂,not_lt.mpr h₁,not_lt.mpr h₂,r3Low_exact_volumes.1] <;> ring
    · by_cases h₂ : Real.log q ≤ L/2-9
      · simp [r3LowCutoff,h₁,h₂,lt_of_not_ge h₁,not_lt.mpr h₂,r3Low_exact_volumes.2.1] <;> ring
      · simp [r3LowCutoff,h₁,h₂,lt_of_not_ge h₁,lt_of_not_ge h₂,r3Low_exact_volumes.2.2.1] <;> ring
  rw [he]
  unfold r3LowMain
  apply div_le_div_of_nonneg_right _ (by norm_num)
  linarith

theorem r3Low_support_trials (S : Finset ℕ) (L : ℝ) (weight : ℕ → ℝ)
    (first : (∑ q ∈ S.filter (fun q : ℕ => Real.log q ≤ L/2-14), weight q) ≤
      r3LowPrimeCount (L/2-14) (0.43*L))
    (second : (∑ q ∈ S.filter (fun q : ℕ => Real.log q ≤ L/2-9), weight q) ≤
      r3LowPrimeCount (L/2-9) (0.43*L))
    (all : (∑ q ∈ S, weight q) ≤ r3LowPrimeCount (0.43*L) (0.43*L)) :
    (∑ q ∈ S, weight q * (2:ℝ)^(oddPrimesBefore (r3LowCutoff L (Real.log q))).card) ≤
      2016*r3LowPrimeCount (L/2-14) (0.43*L) +
      30*r3LowPrimeCount (L/2-9) (0.43*L) + 2*r3LowPrimeCount (0.43*L) (0.43*L) := by
  classical
  have h38 : (2:ℝ)^(oddPrimesBefore 38).card = 2048 := by exact_mod_cast r3Low_exact_supports.1
  have h14 : (2:ℝ)^(oddPrimesBefore 14).card = 32 := by exact_mod_cast r3Low_exact_supports.2.1
  have h4 : (2:ℝ)^(oddPrimesBefore 4).card = 2 := by exact_mod_cast r3Low_exact_supports.2.2.1
  calc _ =
        2016*(∑ q ∈ S.filter (fun q : ℕ => Real.log q ≤ L/2-14), weight q) +
        30*(∑ q ∈ S.filter (fun q : ℕ => Real.log q ≤ L/2-9), weight q) + 2*(∑ q ∈ S, weight q) := by
          simp only [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro q hq
          by_cases h₁ : Real.log q ≤ L/2-14
          · have h₂ : Real.log q ≤ L/2-9 := by linarith
            simp [r3LowCutoff,h₁,h₂,h38] <;> ring
          · by_cases h₂ : Real.log q ≤ L/2-9
            · simp [r3LowCutoff,h₁,h₂,h14] <;> ring
            · simp [r3LowCutoff,h₁,h₂,h4] <;> ring
    _ ≤ _ := by linarith

end OnePlusThree

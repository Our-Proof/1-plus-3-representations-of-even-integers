import OnePlusThree.R3MiddleTrials
import OnePlusThree.R3MiddleWeights

open scoped BigOperators
namespace OnePlusThree

noncomputable def r3MiddleSelect (L : ℝ) (q : ℕ) (g : R3Five ℝ) : ℝ :=
  
  if Real.log q < (r3MiddleEnds L).first then g.first else if Real.log q < (r3MiddleEnds L).second then g.second else
    if Real.log q < (r3MiddleEnds L).third then g.third else if Real.log q < (r3MiddleEnds L).fourth then g.fourth else g.fifth

noncomputable def r3MiddleTrialAt (L : ℝ) (q : ℕ) : ℝ :=
  r3MiddleSelect L q (r3MiddleTrials L)

theorem r3Middle_select_mono {L : ℝ} {q : ℕ} {x y : R3Five ℝ}
    (h₁ : x.first ≤ y.first) (h₂ : x.second ≤ y.second) (h₃ : x.third ≤ y.third)
    (h₄ : x.fourth ≤ y.fourth) (h₅ : x.fifth ≤ y.fifth) :
    r3MiddleSelect L q x ≤ r3MiddleSelect L q y := by
  unfold r3MiddleSelect
  repeat' split
  all_goals assumption

theorem r3Middle_trial_range {L : ℝ} (hL : 70 ≤ L) (hU : L ≤ 200) (q : ℕ) :
    0 ≤ r3MiddleTrialAt L q ∧ r3MiddleTrialAt L q ≤ 0.06*L := by
  obtain ⟨_,h₁,_,h₁a,h₂,_,h₂a,h₅,h₅₄,h₄₃,h₃a⟩ := r3Middle_trials_admissible hL hU
  have ht := r3Middle_log_constants.1.le
  have hzero : 0 ≤ (r3MiddleTrials L).fifth := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans h₅
  change (r3MiddleTrials L).third ≤ 0.06*L at h₃a
  have hthird : (r3MiddleTrials L).third = Real.log 41 := rfl
  unfold r3MiddleTrialAt r3MiddleSelect
  repeat' split
  all_goals constructor <;> first | assumption | linarith

/-- Exact expansion of the five selected coefficients into four tail sums. -/
theorem r3MiddlePartition_sum {L : ℝ} (hL : 70 ≤ L) (hU : L ≤ 200)
    (S : Finset ℕ) (weight : ℕ → ℝ) (g : R3Five ℝ) :
    (∑ q ∈ S, weight q * r3MiddleSelect L q g) =
    g.first * (∑ q ∈ S, weight q) +
    (g.second - g.first) * (∑ q ∈ S.filter (fun q : ℕ => (r3MiddleEnds L).first ≤ Real.log q), weight q) +
    (g.third - g.second) * (∑ q ∈ S.filter (fun q : ℕ => (r3MiddleEnds L).second ≤ Real.log q), weight q) +
    (g.fourth - g.third) * (∑ q ∈ S.filter (fun q : ℕ => (r3MiddleEnds L).third ≤ Real.log q), weight q) +
    (g.fifth - g.fourth) * (∑ q ∈ S.filter (fun q : ℕ => (r3MiddleEnds L).fourth ≤ Real.log q), weight q) := by
  classical
  obtain ⟨_,_,h₁,h₂,h₃,_⟩ := r3Middle_outer_ordered hL hU
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  unfold r3MiddleSelect
  by_cases h : Real.log q < (r3MiddleEnds L).first
  · simp [h,not_le.mpr h, not_le.mpr (h.trans_le h₁),not_le.mpr (h.trans_le (h₁.trans h₂)),
      not_le.mpr (h.trans_le (h₁.trans (h₂.trans h₃))),mul_comm]
  by_cases h' : Real.log q < (r3MiddleEnds L).second
  · simp [h,h',le_of_not_gt h,not_le.mpr h',not_le.mpr (h'.trans_le h₂),
      not_le.mpr (h'.trans_le (h₂.trans h₃))] ; ring
  by_cases h'' : Real.log q < (r3MiddleEnds L).third
  · simp [h,h',h'',le_of_not_gt h,le_of_not_gt h',not_le.mpr h'',not_le.mpr (h''.trans_le h₃)] ; ring
  by_cases h''' : Real.log q < (r3MiddleEnds L).fourth
  · simp [h,h',h'',h''',le_of_not_gt h,le_of_not_gt h',le_of_not_gt h'',not_le.mpr h'''] ; ring
  · simp [h,h',h'',h''',le_of_not_gt h,le_of_not_gt h',le_of_not_gt h'',le_of_not_gt h''',
      ] ; ring

end OnePlusThree

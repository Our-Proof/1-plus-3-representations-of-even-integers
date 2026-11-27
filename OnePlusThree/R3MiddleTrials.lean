import OnePlusThree.R3MiddleDefs
import OnePlusThree.Product
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators
namespace OnePlusThree

theorem r3Middle_row_cover {L : ℝ} (hl : 70 ≤ L) (hu : L ≤ 200) :
    ∃ i : Fin 6, (r3MiddleRow i).left ≤ L ∧ L ≤ (r3MiddleRow i).right := by
  by_cases h1 : L ≤ 78
  · exact ⟨0,hl,h1⟩
  by_cases h2 : L ≤ 90
  · exact ⟨1,(le_of_not_ge h1),h2⟩
  by_cases h3 : L ≤ 110
  · exact ⟨2,(le_of_not_ge h2),h3⟩
  by_cases h4 : L ≤ 145
  · exact ⟨3,(le_of_not_ge h3),h4⟩
  by_cases h5 : L ≤ 178
  · exact ⟨4,(le_of_not_ge h4),h5⟩
  exact ⟨5,(le_of_not_ge h5),hu⟩

theorem r3Middle_outer_ordered {L : ℝ} (hl : 70 ≤ L) (hu : L ≤ 200) :
    let s := r3MiddleEnds L
    0 < 0.06*L ∧ 0.06*L ≤ s.first ∧ s.first ≤ s.second ∧ s.second ≤ s.third ∧
    s.third ≤ s.fourth ∧ s.fourth ≤ s.fifth := by
  dsimp [r3MiddleEnds]
  refine ⟨by linarith,by linarith,by linarith,by linarith,le_min (by linarith) (by linarith),
    min_le_left _ _⟩

theorem r3Middle_log_constants :
    3 < Real.log 41 ∧ Real.log 41 < 4 ∧ Real.log 58 < 4.2 := by
  refine ⟨(Real.lt_log_iff_exp_lt (by norm_num)).mpr ?_,
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr ?_,(Real.log_lt_iff_lt_exp (by norm_num)).mpr ?_⟩
  · have hh := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : 3 ≠ 0)
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    linarith
  · exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ,Nat.factorial_succ])
      (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4) 7)
  · exact lt_of_lt_of_le (by norm_num [Finset.sum_range_succ,Nat.factorial_succ])
      (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 4.2) 10)

theorem r3Middle_trials_admissible {L : ℝ} (hl : 70 ≤ L) (hu : L ≤ 200) :
    let a := 0.06*L
    let t := Real.log 41
    let u := r3MiddleTrials L
    58 < Real.exp a ∧ t ≤ u.first ∧ u.first ≤ 3*t ∧ u.first ≤ a ∧
      t ≤ u.second ∧ u.second ≤ 3*t ∧ u.second ≤ a ∧
      Real.log 2 ≤ u.fifth ∧ u.fifth ≤ u.fourth ∧ u.fourth ≤ t ∧ t ≤ a := by
  dsimp [r3MiddleTrials]
  obtain ⟨ht, ht', h58⟩ := r3Middle_log_constants
  have hta : Real.log 41 ≤ 0.06*L := by linarith
  exact ⟨(Real.log_lt_iff_lt_exp (by norm_num)).mp (by linarith), le_min hta (by linarith),
    min_le_right _ _,min_le_left _ _,by linarith,by linarith,by linarith,
    Real.log_le_log (by norm_num) (by norm_num),Real.log_le_log (by norm_num) (by norm_num),
    Real.log_le_log (by norm_num) (by norm_num),hta⟩

/-- Raising L at two ordered endpoints raises (mL−c)/L for c≥0. -/
theorem r3Middle_affine_ratio {A L : ℝ} (hA : 0 < A) (hAL : A ≤ L)
    (m c : ℝ) (hc : 0 ≤ c) : (m*A-c)/A ≤ (m*L-c)/L := by
  apply (div_le_div_iff₀ hA (hA.trans_le hAL)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hAL hc]

theorem r3Middle_end_ratios {A L : ℝ} (hA : 70 ≤ A) (hAL : A ≤ L) :
    let s := r3MiddleEnds A
    let u := r3MiddleEnds L
    s.first/A ≤ u.first/L ∧ s.second/A ≤ u.second/L ∧ s.third/A ≤ u.third/L ∧
      s.fourth/A ≤ u.fourth/L ∧ s.fifth/A ≤ u.fifth/L := by
  dsimp [r3MiddleEnds]
  have hp : 0 < A := by linarith
  have hL := hp.trans_le hAL
  have eq (x : ℝ) : x/4 = (1/4:ℝ)*x := by ring
  have eq' (x : ℝ) : x/2 = (1/2:ℝ)*x := by ring
  rw [eq A,eq L,eq' A,eq' L]
  have same : 0.43*A/A = 0.43*L/L := by field_simp
  refine ⟨r3Middle_affine_ratio hp hAL _ _ (by norm_num), r3Middle_affine_ratio hp hAL _ _ (by norm_num),
    r3Middle_affine_ratio hp hAL _ _ (by norm_num), ?_, same.le⟩
  have md (x y d : ℝ) (hd : 0 < d) : min x y / d = min (x/d) (y/d) := by
    rcases le_total x y with h|h
    · rw [min_eq_left h,min_eq_left ((div_le_div_iff_of_pos_right hd).mpr h)]
    · rw [min_eq_right h,min_eq_right ((div_le_div_iff_of_pos_right hd).mpr h)]
  rw [md _ _ A hp,md _ _ L hL]
  exact min_le_min same.le (r3Middle_affine_ratio hp hAL _ _ (by norm_num))

/-- The rational final margin on every row suffices after the original
score is divided by XV(z). -/
theorem r3Middle_row_normalization (i : Fin 6) {L N V representations : ℝ}
    (hN : 0 < N) (hV : 0 < V) (hL : 0 < L)
    (volume : (r3MiddleRow i).volumeLower ≤ L*V)
    (score : 0.981 - (r3MiddleRow i).mainUpper - (r3MiddleRow i).progressionUpper -
      (r3MiddleRow i).squareUpper ≤ L*representations/((N/2)*V)) :
    (r3MiddleRow i).resultLower < representations*L^2/N := by
  have positive : 0 ≤ 0.981 - (r3MiddleRow i).mainUpper -
      (r3MiddleRow i).progressionUpper - (r3MiddleRow i).squareUpper := by
    fin_cases i <;> norm_num [r3MiddleRow]
  have hs := (le_div_iff₀ (mul_pos (half_pos hN) hV)).mp score
  have hscale := mul_le_mul_of_nonneg_left volume positive
  have hmult := mul_le_mul_of_nonneg_right hs hL.le
  have hv := mul_le_mul_of_nonneg_right hscale (half_pos hN).le
  apply (lt_div_iff₀ hN).mpr
  have hresult := (r3Middle_printed i).1
  have hfinal := mul_lt_mul_of_pos_right hresult hN
  unfold R3MiddleRow.printedResult at hfinal
  nlinarith only [hmult,hv,hfinal]

theorem r3Middle_normalization (i : Fin 6) {L N V representations : ℝ}
    (hN : 0 < N) (hV : 0 < V) (hL : 0 < L)
    (volume : (r3MiddleRow i).volumeLower ≤ L*V)
    (score : 0.981 - (r3MiddleRow i).mainUpper - (r3MiddleRow i).progressionUpper -
      (r3MiddleRow i).squareUpper ≤ L*representations/((N/2)*V)) :
    0.431 < representations*L^2/N :=
  (r3Middle_printed i).2.trans_lt (r3Middle_row_normalization i hN hV hL volume score)

end OnePlusThree

import OnePlusThree.R3MiddleModel
import OnePlusThree.R3PrimeMass
import OnePlusThree.R3MiddlePartition

open scoped BigOperators
namespace OnePlusThree

private theorem r3Middle_member {q : ℕ} {a b : ℝ}
    (hq : q ∈ oddSievePrimesBelow (Real.exp b) \ oddSievePrimesBelow (Real.exp a)) :
    q.Prime ∧ a ≤ Real.log q ∧ Real.log q < b := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hb,hp,ho⟩ := mem_oddSievePrimesBelow.mp h₁
  have hpos : 0 < (q:ℝ) := Nat.cast_pos.mpr hp.pos
  refine ⟨hp, (Real.le_log_iff_exp_le hpos).mpr ?_, (Real.log_lt_iff_lt_exp hpos).mpr hb⟩
  by_contra! ht
  exact h₂ (mem_oddSievePrimesBelow.mpr ⟨ht,hp,ho⟩)

/-- The closed weighted-prime estimate also gives the endpoint b, where the actual sum vanishes. -/
private theorem r3Middle_tail_mass (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {s b : ℝ} (hs : Real.log 40 ≤ s) (hsb : s ≤ b) (F : Finset ℕ)
    (mem : ∀ q ∈ F, q.Prime ∧ s ≤ Real.log q ∧ Real.log q < b) :
    (∑ q ∈ F, (1-Real.log q/b)/((q:ℝ)-1)) ≤ r3PrimeW s b := by
  rcases eq_or_lt_of_le hsb with rfl | hh
  · have hempty : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq =>
      (mem q hq).2.2.not_ge (mem q hq).2.1
    have hp := (Real.log_pos (by norm_num : (1:ℝ) < 40)).trans_le hs
    rw [hempty, Finset.sum_empty]
    simp [r3PrimeW, div_self hp.ne']
    positivity
  · apply r3PrimeWeighted src grh hs hh F
    intro q hq
    obtain ⟨hp,hl,hu⟩ := mem q hq
    have hpos : 0 < (q:ℝ) := Nat.cast_pos.mpr hp.pos
    exact mem_r3PrimeBin.mpr ⟨hp,(Real.le_log_iff_exp_le hpos).mp hl,
      ((Real.log_lt_iff_lt_exp hpos).mp hu).le⟩

/-- Sum the five model coefficients against the original prime measure. -/
theorem r3Middle_main_actual (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {A L B : ℝ} (hA : 70 ≤ A) (hAL : A ≤ L) (hLB : L ≤ B) (hB : B ≤ 200) :
    (∑ q ∈ oddSievePrimesBelow (Real.exp (0.43*L)) \ oddSievePrimesBelow (Real.exp (0.06*L)),
       (1-Real.log q/(0.43*L))/((q:ℝ)-1) *
        (tailSieveVolume (Real.exp (r3MiddleTrialAt L q))*r3UpperCoefficient (r3MiddleTrialAt L q))) /
      ((72/43)*tailSieveVolume (Real.exp (0.06*L))) ≤ r3MiddleMain A B := by
  classical
  let S := oddSievePrimesBelow (Real.exp (0.43*L)) \ oddSievePrimesBelow (Real.exp (0.06*L))
  let weight (q : ℕ) : ℝ := (1-Real.log q/(0.43*L))/((q:ℝ)-1)
  let g := (r3MiddleCoefficients A B).prefixMax
  let V := tailSieveVolume (Real.exp (0.06*L))
  have hV : 0 < V := tailSieveVolume_pos _
  have hL := hA.trans hAL
  have hU := hLB.trans hB
  have hAp : 0 < A := by linarith
  have hLp : 0 < L := hAp.trans_le hAL
  have hbA : 0 < 0.43*A := by positivity
  have hbL : 0 < 0.43*L := by positivity
  obtain ⟨ha,ha₁,a₁₂,a₂₃,a₃₄,a₄₅⟩ := r3Middle_outer_ordered hA ((hAL.trans hLB).trans hB)
  obtain ⟨hl,hl₁,l₁₂,l₂₃,l₃₄,l₄₅⟩ := r3Middle_outer_ordered hL hU
  obtain ⟨r₁,r₂,r₃,r₄,_⟩ := r3Middle_end_ratios hA hAL
  have h40 : Real.log 40 ≤ 0.06*L :=
    (Real.log_le_log (by norm_num : (0:ℝ)<40) (by norm_num : (40:ℝ) ≤ 41)).trans
      (r3Middle_trials_admissible hL hU).2.2.2.2.2.2.2.2.2.2
  have nonneg (q : ℕ) (hq : q ∈ S) : 0 ≤ weight q := by
    obtain ⟨hp,_,hu⟩ := r3Middle_member hq
    have hq' : 1 < (q:ℝ) := by exact_mod_cast hp.one_lt
    exact div_nonneg (sub_nonneg.mpr ((div_le_one hbL).mpr hu.le)) (sub_pos.mpr hq').le
  have hu := Finset.sum_le_sum (s := S) (fun q hq =>
    mul_le_mul_of_nonneg_left (r3Middle_trial_coefficient src grh hA hAL hLB hB q) (nonneg q hq))
  have hbase : (∑ q ∈ S, weight q) ≤ r3PrimeW (0.06*A) (0.43*A) := by
    apply (r3Middle_tail_mass src grh h40 (by linarith) S (fun _ hq => r3Middle_member hq)).trans
    apply r3Middle_W_decreases ha (by linarith) hbA hbL (by linarith) (by linarith)
    apply (div_le_div_iff₀ hbA hbL).mpr
    ring_nf
    exact le_rfl
  have tail {x X : ℝ} (hax : 0.06*A ≤ x) (hab : x ≤ 0.43*A)
      (hlx : 0.06*L ≤ X) (hlb : X ≤ 0.43*L) (hmono : x ≤ X) (hr : x/A ≤ X/L) :
      (∑ q ∈ S.filter (fun q : ℕ => X ≤ Real.log q), weight q) ≤ r3PrimeW x (0.43*A) := by
    apply (r3Middle_tail_mass src grh (h40.trans hlx) hlb _ ?_).trans
    · apply r3Middle_W_decreases (ha.trans_le hax) hmono hbA hbL hab hlb
      apply (div_le_div_iff₀ hbA hbL).mpr
      have h := (div_le_div_iff₀ hAp hLp).mp hr
      linarith only [h]
    · intro q hq
      obtain ⟨hm,hx⟩ := Finset.mem_filter.mp hq
      exact ⟨(r3Middle_member hm).1,hx,(r3Middle_member hm).2.2⟩
  have hmono : (r3MiddleEnds A).first ≤ (r3MiddleEnds L).first ∧
      (r3MiddleEnds A).second ≤ (r3MiddleEnds L).second ∧
      (r3MiddleEnds A).third ≤ (r3MiddleEnds L).third ∧
      (r3MiddleEnds A).fourth ≤ (r3MiddleEnds L).fourth := by
    dsimp [r3MiddleEnds]
    exact ⟨by linarith,by linarith,by linarith,min_le_min (by linarith) (by linarith)⟩
  have h₁ := tail ha₁ (a₁₂.trans (a₂₃.trans (a₃₄.trans a₄₅))) hl₁
    (l₁₂.trans (l₂₃.trans (l₃₄.trans l₄₅))) hmono.1 r₁
  have h₂ := tail (ha₁.trans a₁₂) (a₂₃.trans (a₃₄.trans a₄₅)) (hl₁.trans l₁₂)
    (l₂₃.trans (l₃₄.trans l₄₅)) hmono.2.1 r₂
  have h₃ := tail ((ha₁.trans a₁₂).trans a₂₃) (a₃₄.trans a₄₅) ((hl₁.trans l₁₂).trans l₂₃)
    (l₃₄.trans l₄₅) hmono.2.2.1 r₃
  have h₄ := tail (((ha₁.trans a₁₂).trans a₂₃).trans a₃₄) a₄₅
    (((hl₁.trans l₁₂).trans l₂₃).trans l₃₄) l₄₅ hmono.2.2.2 r₄
  have ⟨o₁,o₂,o₃,o₄⟩ := r3Middle_prefix_ordered (r3MiddleCoefficients A B)
  rw [r3MiddlePartition_sum hL hU] at hu
  have hw := hu.trans (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hbase (r3Middle_first_nonneg hA hAL hLB hB))
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr o₁)))
    (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr o₂)))
    (mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr o₃)))
    (mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr o₄)))
  unfold r3MiddleMain
  rw [mul_comm (72/43 : ℝ), ← div_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  convert hw using 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  dsimp only [weight,V]
  ring

end OnePlusThree

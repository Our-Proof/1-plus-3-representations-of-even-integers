import OnePlusThree.R3MiddleFeesCount
import OnePlusThree.R3MiddleFeesSquare
import OnePlusThree.R3MiddleSupport
import OnePlusThree.R3MiddlePartition
import OnePlusThree.R3Weighted

open scoped BigOperators
namespace OnePlusThree

private theorem middle_bin_cover (L : ℝ) (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ q ∈ P, 0 ≤ w q) (hp : ∀ q ∈ P, Real.log q ≤ (r3MiddleEnds L).fifth) :
    let u := r3MiddleTrials L
    let s := r3MiddleEnds L
    let charge := fun (e t : ℝ) =>
      (∑ q ∈ P.filter (fun q : ℕ => Real.log q ≤ e), w q) * (r3UpperCount t : ℝ)
    (∑ q ∈ P, w q*(r3UpperCount (r3MiddleTrialAt L q):ℝ)) ≤
      charge s.first u.first + charge s.second u.second + charge s.third u.third +
      charge s.fourth u.fourth + charge s.fifth u.fifth := by
  classical
  dsimp only
  simp_rw [Finset.sum_mul,Finset.sum_filter]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro q hq
  have nc (t e : ℝ) : 0 ≤ (if Real.log q ≤ e then w q*(r3UpperCount t:ℝ) else 0) := by
    split <;> first | exact mul_nonneg (hw q hq) (Nat.cast_nonneg _) | rfl
  have n₁ := nc (r3MiddleTrials L).first (r3MiddleEnds L).first
  have n₂ := nc (r3MiddleTrials L).second (r3MiddleEnds L).second
  have n₃ := nc (r3MiddleTrials L).third (r3MiddleEnds L).third
  have n₄ := nc (r3MiddleTrials L).fourth (r3MiddleEnds L).fourth
  have n₅ := nc (r3MiddleTrials L).fifth (r3MiddleEnds L).fifth
  unfold r3MiddleTrialAt r3MiddleSelect
  by_cases h₁ : Real.log q < (r3MiddleEnds L).first
  · rw [ite_eq_left h₁,ite_eq_left h₁.le]
    linarith only [n₂,n₃,n₄,n₅]
  rw [ite_eq_right h₁]
  by_cases h₂ : Real.log q < (r3MiddleEnds L).second
  · rw [ite_eq_left h₂,ite_eq_left h₂.le]
    linarith only [n₁,n₃,n₄,n₅]
  rw [ite_eq_right h₂]
  by_cases h₃ : Real.log q < (r3MiddleEnds L).third
  · rw [ite_eq_left h₃,ite_eq_left h₃.le]
    linarith only [n₁,n₂,n₄,n₅]
  rw [ite_eq_right h₃]
  by_cases h₄ : Real.log q < (r3MiddleEnds L).fourth
  · rw [ite_eq_left h₄,ite_eq_left h₄.le]
    linarith only [n₁,n₂,n₃,n₅]
  · rw [ite_eq_right h₄,ite_eq_left (hp q hq)]
    linarith only [n₁,n₂,n₃,n₄]

theorem r3Middle_progression_fees
    (theta : ∀ x : ℝ, 40 ≤ x → Chebyshev.theta x ≤ 1.2*x)
    {A B L V : ℝ} (hA : 70 ≤ A) (hAL : A ≤ L) (hLB : L ≤ B) (hB : B ≤ 200)
    (hV : 0 < V) (volume : r3MiddleVolume A ≤ L*V)
    (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime ∧ 58 < q ∧ Real.log q ≤ 0.43*L) :
    0.54*L*Real.exp (-L/2)/V *
      ((r3LowerCount (0.06*L):ℝ) +
      (∑q ∈ P, (1-Real.log q/(0.43*L))*(r3UpperCount (r3MiddleTrialAt L q):ℝ))/(72/43)) ≤
      r3MiddleProgression A B := by
  classical
  have hL := hA.trans hAL
  have hU := hLB.trans hB
  have hL₀ : 0 < L := by linarith
  let w (q : ℕ) := 1-Real.log q/(0.43*L)
  let mass (s : ℝ) := ∑q ∈ P.filter (fun q : ℕ => Real.log q ≤ s), w q
  let f := L^2*Real.exp (-L/2)
  have wf : ∀ q ∈ P, 0 ≤ w q := by
    intro q hq
    exact sub_nonneg.mpr ((div_le_one (by positivity : 0<0.43*L)).mpr (hP q hq).2.2)
  have fpos : 0 ≤ f := by dsimp [f]; positivity
  have one (s S Q : ℝ) (c : ℕ) (hs : 0<s) (hsS : s≤S) (hSb : S≤0.43*L)
      (hr : s/A ≤ S/L) (hc : L^2*Real.exp (S-L/2)*(c:ℝ)≤Q) :
      f*(mass S*(c:ℝ)) ≤ r3MiddleC s (0.43*A)*Q := by
    rw [←mul_assoc]
    apply r3Middle_one_trial_fee theta hA hAL hs hsS hSb hr _ _ c hc
    intro p hp
    obtain ⟨hp',hl⟩ := Finset.mem_filter.mp hp
    exact ⟨(hP p hp').1,(hP p hp').2.1,hl⟩
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := r3Middle_trial_support_cost (fun _ h => r3_pi_exp_bound theta h) hA hAL hLB hB
  obtain ⟨j₁,j₂,j₃,j₄,j₅⟩ := r3Middle_end_ratios hA hAL
  obtain ⟨ha₀,ha₁,ha₂,ha₃,ha₄,ha₅⟩ := r3Middle_outer_ordered hA (hAL.trans hU)
  obtain ⟨_,_,hl₂,hl₃,hl₄,hl₅⟩ := r3Middle_outer_ordered hL hU
  have a₁ := ha₀.trans_le ha₁
  have a₂ := a₁.trans_le ha₂
  have a₃ := a₂.trans_le ha₃
  have a₄ := a₃.trans_le ha₄
  have a₅ := a₄.trans_le ha₅
  have hv₅ : (r3MiddleEnds L).fifth ≤ 0.43*L := le_rfl
  have hv₄ := hl₅.trans hv₅
  have hv₃ := hl₄.trans hv₄
  have hv₂ := hl₃.trans hv₃
  have hv₁ := hl₂.trans hv₂
  have d₁ := one _ _ _ _ a₁ (by dsimp [r3MiddleEnds]; linarith) hv₁ j₁ h₁
  have d₂ := one _ _ _ _ a₂ (by dsimp [r3MiddleEnds]; linarith) hv₂ j₂ h₂
  have d₃ := one _ _ _ _ a₃ (by dsimp [r3MiddleEnds]; linarith) hv₃ j₃ h₃
  have d₄ := one _ _ _ _ a₄ (by dsimp [r3MiddleEnds]; apply min_le_min <;> linarith) hv₄ j₄ h₄
  have d₅ := one _ _ _ _ a₅ (by dsimp [r3MiddleEnds]; linarith) hv₅ j₅ h₅
  let upper := ∑q ∈ P, w q*(r3UpperCount (r3MiddleTrialAt L q):ℝ)
  let qCost := r3MiddleQ A B
  let s := r3MiddleEnds A
  let row := r3MiddleC s.first (0.43*A)*qCost.first + r3MiddleC s.second (0.43*A)*qCost.second +
    r3MiddleC s.third (0.43*A)*qCost.third + r3MiddleC s.fourth (0.43*A)*qCost.fourth +
    r3MiddleC s.fifth (0.43*A)*qCost.fifth
  have hu : f*upper ≤ row := by
    apply (mul_le_mul_of_nonneg_left (middle_bin_cover L P w wf (fun q hq => (hP q hq).2.2)) fpos).trans
    dsimp only
    simp only [mul_add]
    exact add_le_add (add_le_add (add_le_add (add_le_add d₁ d₂) d₃) d₄) d₅
  have hu₀ : 0 ≤ upper := Finset.sum_nonneg (fun q hq => mul_nonneg (wf q hq) (Nat.cast_nonneg _))
  let total := (r3LowerCount (0.06*L):ℝ) + upper/(72/43)
  have ht₀ : 0 ≤ total := by dsimp only [total]; positivity
  have lower := r3Middle_lower_support_cost hA hAL hU
  let low := A^2*2^11*16*Real.exp (-0.2*A)/(3^5*120)
  have tot : f*total ≤ low+row/(72/43) := by
    dsimp only [total]
    rw [mul_add, mul_div_assoc']
    exact add_le_add lower (div_le_div_of_nonneg_right hu (by norm_num))
  have vp := r3Middle_volume_positive A
  have vchange : (1:ℝ)/V ≤ L/r3MiddleVolume A :=
    (div_le_div_iff₀ hV vp).mpr (by linarith)
  calc
    _ = (1/V)*(0.54*L*Real.exp (-L/2)*total) := by dsimp only [total,upper,w]; ring
    _ ≤ (L/r3MiddleVolume A)*(0.54*L*Real.exp (-L/2)*total) :=
      mul_le_mul_of_nonneg_right vchange (by positivity)
    _ = (0.54/r3MiddleVolume A)*(f*total) := by dsimp only [f]; ring
    _ ≤ (0.54/r3MiddleVolume A)*(low+row/(72/43)) :=
      mul_le_mul_of_nonneg_left tot (by positivity)
    _ = _ := by dsimp only [low,row,s,qCost,r3MiddleProgression]; ring

/-- The actual open interval of odd primes used by the paper. -/
theorem r3Middle_prime_membership {L : ℝ} (hL : 70 ≤ L) (hU : L ≤ 200) {p : ℕ}
    (hp : p ∈ oddSievePrimesBelow (r3LargeCutoff L) \ oddSievePrimesBelow (r3SmallCutoff L)) :
    p.Prime ∧ 58 < p ∧ Real.exp (0.06*L) ≤ (p:ℝ) ∧ Real.log p ≤ 0.43*L := by
  obtain ⟨hy,hz⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hy,hprime,hodd⟩ := mem_oddSievePrimesBelow.mp hy
  have hl : r3SmallCutoff L ≤ p := le_of_not_gt (fun h => hz (mem_oddSievePrimesBelow.mpr ⟨h,hprime,hodd⟩))
  rw [r3_cutoff_from_seventy hL] at hl
  exact ⟨hprime, by exact_mod_cast (r3Middle_trials_admissible hL hU).1.trans_le hl, hl,
    (Real.log_le_iff_le_exp (by exact_mod_cast hprime.pos)).mpr hy.le⟩

end OnePlusThree


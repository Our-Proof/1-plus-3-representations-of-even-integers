import OnePlusThree.R3MiddleVolume
import OnePlusThree.R3BlockMiddle
import OnePlusThree.R3BlockSource
import OnePlusThree.R3MiddlePartition

namespace OnePlusThree

private theorem middle_G_nonneg {u : ℝ} (hu : Real.log 41 ≤ u) (hup : u ≤ 3*Real.log 41) :
    0 ≤ r3MiddleG u := by
  obtain ⟨hl,hh⟩ := r3Middle_H_bounds hu hup
  have ht := r3Middle_log_constants.1
  have hr : 0 ≤ r3PrimeVolumeBound (Real.log 41) u := by
    unfold r3PrimeVolumeBound
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.exp_pos _).le
  change 0 ≤ 1 + min 0.0614
    (r3PrimeVolumeBound (Real.log 41) u * (r3MiddleH u)^5/120 *
     (1-r3MiddleH u/6+(r3MiddleH u)^2/42+1/16))
  have hp : 0 ≤ 1-r3MiddleH u/6+(r3MiddleH u)^2/42+1/16 := by nlinarith [sq_nonneg (r3MiddleH u)]
  exact add_nonneg zero_le_one (le_min (by norm_num) (mul_nonneg (by positivity) hp))

private theorem middle_R_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ r3PrimeVolumeBound u v :=
  mul_nonneg (div_nonneg hv hu) (Real.exp_pos _).le

private theorem middle_upper_small {u : ℝ} (hu : 0 ≤ u) (hut : u ≤ Real.log 41) :
    r3UpperCoefficient u = 1 := by
  have hU := r3_block_single_upper hu (show u ≤ 10 by linarith [r3Middle_log_constants.2.1])
  have he := r3_block_data_empty (s:=u) (j:=0) (by simpa [r3BlockRight] using hut)
  calc
    r3UpperCoefficient u = 1+(r3BlockDeficits u 0).1 := hU
    _ = 1 := by rw [he]; norm_num

private theorem middle_first_ratio (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {a b : ℝ} (hab : a ≤ b) :
    tailSieveVolume (Real.exp (min a (3*Real.log 41)))/tailSieveVolume (Real.exp a) ≤
      (if b ≤ 3*Real.log 41 then 1 else r3PrimeVolumeBound (min b (3*Real.log 41)) b) := by
  have ht := r3Middle_log_constants.1
  by_cases hb : b ≤ 3*Real.log 41
  · rw [ite_eq_left hb,min_eq_left (hab.trans hb),div_self (tailSieveVolume_pos _).ne']
  rw [ite_eq_right hb,min_eq_right (le_of_not_ge hb)]
  by_cases ha : a ≤ 3*Real.log 41
  · rw [min_eq_left ha,div_self (tailSieveVolume_pos _).ne']
    exact (r3Middle_volume_at_equal (by linarith : (3:ℝ) ≤ 3*Real.log 41)).trans
      (r3Middle_volume_right (by linarith) le_rfl (le_of_not_ge hb))
  rw [min_eq_right (le_of_not_ge ha)]
  have ht40 : Real.log (40:ℝ) ≤ Real.log 41 := Real.log_le_log (by norm_num) (by norm_num)
  exact (r3PrimeVolumeRatio src grh (by linarith) (lt_of_not_ge ha)).trans
    (r3Middle_volume_right (by linarith) (le_of_not_ge ha) hab)

private theorem middle_second_ratio (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {a₀ a b : ℝ} (htA : Real.log 41 ≤ a₀) (ha : a₀ ≤ a) (hab : a ≤ b) :
    tailSieveVolume (Real.exp ((a+Real.log 41)/2))/tailSieveVolume (Real.exp a) ≤
      b/((b+Real.log 41)/2) *
      Real.exp (r3PrimeEta ((a₀+Real.log 41)/2) a₀ + 2/(Real.exp ((a₀+Real.log 41)/2)-2)) := by
  let t := Real.log (41:ℝ)
  have ht : 3 < t := r3Middle_log_constants.1
  have ht40 : Real.log (40:ℝ) ≤ t := Real.log_le_log (by norm_num) (by norm_num)
  change t ≤ a₀ at htA
  have hu : 0 < (a+t)/2 := by linarith
  have hU : 0 < (b+t)/2 := by linarith
  have h := r3Middle_volume_ratio_weak (fun h₁ h₂ => r3PrimeVolumeRatio src grh h₁ h₂)
    (show Real.log 40 ≤ (a+t)/2 by linarith) (show (a+t)/2 ≤ a by linarith)
  apply h.trans
  unfold r3PrimeVolumeBound
  apply mul_le_mul _ _ (Real.exp_pos _).le (div_nonneg (by linarith) hU.le)
  · apply (div_le_div_iff₀ hu hU).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hab (show 0 ≤ t by linarith)]
  · apply Real.exp_le_exp.mpr
    apply add_le_add (r3_block_eta_antitone (by linarith) (by linarith) (by linarith) ha)
    apply div_le_div_of_nonneg_left (by norm_num)
      (by linarith [Real.add_one_le_exp ((a₀+t)/2)])
    exact sub_le_sub_right (Real.exp_le_exp.mpr (by linarith)) 2

private theorem middle_score_mono {u a G R : ℝ} (hu : r3UpperCoefficient u ≤ G)
    (hG : 0 ≤ G)
    (hR : tailSieveVolume (Real.exp u)/tailSieveVolume (Real.exp a) ≤ R) :
    tailSieveVolume (Real.exp u)*r3UpperCoefficient u/tailSieveVolume (Real.exp a) ≤ G*R := by
  rw [mul_comm, mul_div_assoc]
  exact mul_le_mul hu hR (div_nonneg (tailSieveVolume_pos _).le (tailSieveVolume_pos _).le) hG

theorem r3Middle_first_nonneg {A L B : ℝ} (hA : 70 ≤ A) (hAL : A ≤ L)
    (hLB : L ≤ B) (hB : B ≤ 200) : 0 ≤ (r3MiddleCoefficients A B).first := by
  obtain ⟨_,hv,hv',_,_⟩ := r3Middle_trials_admissible (hA.trans (hAL.trans hLB)) hB
  dsimp only [r3MiddleCoefficients]
  apply mul_nonneg (middle_G_nonneg hv hv')
  split
  · norm_num
  · apply middle_R_nonneg _ (by linarith)
    exact (show 0 ≤ Real.log (41:ℝ) by positivity).trans hv

/-- The five actual sift coefficients at a point are bounded by the five endpoint expressions. -/
theorem r3Middle_five_coefficients (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {A L B : ℝ} (hA : 70 ≤ A) (hAL : A ≤ L) (hLB : L ≤ B) (hB : B ≤ 200) :
    let score := fun u : ℝ => tailSieveVolume (Real.exp u)*r3UpperCoefficient u/tailSieveVolume (Real.exp (0.06*L))
    let u := r3MiddleTrials L
    let c := r3MiddleCoefficients A B
    score u.first ≤ c.first ∧ score u.second ≤ c.second ∧ score u.third ≤ c.third ∧
      score u.fourth ≤ c.fourth ∧ score u.fifth ≤ c.fifth := by
  let t := Real.log (41:ℝ)
  let a₀ := 0.06*A
  let a := 0.06*L
  let b := 0.06*B
  have ht : 3 < t := r3Middle_log_constants.1
  have ht4 : t < 4 := r3Middle_log_constants.2.1
  have ht0 : 0 ≤ t := by linarith
  have htA : t ≤ a₀ := by dsimp [a₀]; linarith
  have ha : a₀ ≤ a := by dsimp [a₀,a]; linarith
  have hb : a ≤ b := by dsimp [a,b]; linarith
  have h12 : b ≤ 12 := by dsimp [b]; linarith
  have h40 : Real.log (40:ℝ) ≤ t := Real.log_le_log (by norm_num) (by norm_num)
  have hmin (x : ℝ) (hx : t ≤ x) : t ≤ min x (3*t) := le_min hx (by linarith)
  have input := r3_block_prime_input_of_source src grh
  have hv := r3Middle_volume_ratio_weak (fun h₁ h₂ => r3PrimeVolumeRatio src grh h₁ h₂) h40 (htA.trans ha)
  have hr := hv.trans (r3Middle_volume_right ht.le (htA.trans ha) hb)
  have small (x : ℝ) (hx : 1 ≤ x) (hx41 : x ≤ 41) :
      r3UpperCoefficient (Real.log x) = 1 := middle_upper_small (Real.log_nonneg hx)
    (Real.log_le_log (by linarith) hx41)
  have h₄₁ := small 41 (by norm_num) le_rfl
  have factor (x c : ℝ) (hx : 1 ≤ x) (hx41 : x ≤ 41) (hxV : tailSieveVolume x = c) :
      tailSieveVolume (Real.exp (Real.log x))*r3UpperCoefficient (Real.log x)/tailSieveVolume (Real.exp a) ≤
        (c/0.19746)*r3PrimeVolumeBound t b := by
    rw [small x hx hx41,Real.exp_log (by linarith),mul_one]
    have h41 := r3_small_volume_anchors.1
    have hden := tailSieveVolume_pos (Real.exp a)
    have hr' := hr
    change tailSieveVolume (Real.exp (Real.log 41)) / _ ≤ _ at hr'
    rw [Real.exp_log (by norm_num)] at hr'
    have hbase := (div_le_div_of_nonneg_right h41.le hden.le).trans hr'
    have hc : 0 ≤ c := hxV ▸ (tailSieveVolume_pos x).le
    have hprod := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ c/0.19746)
    rw [hxV]
    convert hprod using 1
    ring
  refine ⟨?_,?_,?_,factor 14 0.2578125 (by norm_num) (by norm_num) r3_small_volume_anchors.2.2.1,
      factor 6 0.375 (by norm_num) (by norm_num) r3_small_volume_anchors.2.2.2⟩
  · have hl := hmin a (htA.trans ha)
    have hB' := hmin b (htA.trans (ha.trans hb))
    exact middle_score_mono ((r3_middle_block_upper input hl (min_le_right _ _)).trans
      (r3MiddleG_increases hl (min_le_min_right _ hb) (min_le_right _ _)))
      (middle_G_nonneg hB' (min_le_right _ _)) (middle_first_ratio src grh hb)
  · have hl : t ≤ (a+t)/2 := by linarith
    have hup : (b+t)/2 ≤ 3*t := by linarith
    have hcompare : (a+t)/2 ≤ (b+t)/2 := by linarith
    have h := middle_score_mono ((r3_middle_block_upper input hl (hcompare.trans hup)).trans
      (r3MiddleG_increases hl hcompare hup)) (middle_G_nonneg (hl.trans hcompare) hup)
      (middle_second_ratio src grh htA ha hb)
    simpa only [r3MiddleTrials,r3MiddleCoefficients,mul_assoc] using h
  · change tailSieveVolume (Real.exp t)*r3UpperCoefficient t/tailSieveVolume (Real.exp a) ≤ _
    rw [h₄₁,mul_one]
    exact hr

theorem r3Middle_trial_coefficient (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {A L B : ℝ} (hA : 70 ≤ A) (hAL : A ≤ L) (hLB : L ≤ B) (hB : B ≤ 200) (q : ℕ) :
    tailSieveVolume (Real.exp (r3MiddleTrialAt L q))*r3UpperCoefficient (r3MiddleTrialAt L q)/
      tailSieveVolume (Real.exp (0.06*L)) ≤ r3MiddleSelect L q (r3MiddleCoefficients A B).prefixMax := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := r3Middle_five_coefficients src grh hA hAL hLB hB
  unfold r3MiddleTrialAt r3MiddleSelect
  repeat' split
  all_goals first | exact h₁ | exact h₂.trans (le_max_right _ _) |
    exact h₃.trans (le_max_right _ _) | exact h₄.trans (le_max_right _ _) | exact h₅.trans (le_max_right _ _)

end OnePlusThree

import OnePlusThree.R3MiddleSupportCount
import OnePlusThree.R3MiddleTrials
import OnePlusThree.R3MiddleCosts

namespace OnePlusThree

private theorem middle_support_weight {L s u p count : ℝ}
    (h : count ≤ (2^11/24)*Real.exp (4*u)*p^4) :
    L^2*Real.exp (s-L/2)*count ≤ (2^11/24)*p^4*(L^2*Real.exp (s-L/2+4*u)) := by
  apply (mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg L) (Real.exp_pos _).le)).trans_eq
  rw [Real.exp_add]
  ring

private theorem middle_const_decay {A L : ℝ} (hA : 70 ≤ A) (hAL : A ≤ L)
    (c k : ℝ) (hc : 0 ≤ c) (hcrit : 2 ≤ c*A) :
    L^2*Real.exp (-c*L-k) ≤ A^2*Real.exp (-c*A-k) := by
  have h := mul_le_mul_of_nonneg_right (r3Middle_exp_square_anti (by linarith) hAL hc hcrit)
    (Real.exp_pos (-k)).le
  simpa only [sub_eq_add_neg,Real.exp_add,mul_assoc] using h

/-- The costs of all five trial supports on the entire closed row [A,B]. -/
theorem r3Middle_trial_support_cost
    (piBound : ∀ x : ℝ, 8 ≤ x → ((primesThroughReal (Real.exp x)).card:ℝ) ≤ 2*Real.exp x/x)
    {A B L : ℝ} (hA : 70 ≤ A) (hAL : A ≤ L) (hLB : L ≤ B) (hB : B ≤ 200) :
    let s := r3MiddleEnds L
    let u := r3MiddleTrials L
    let q := r3MiddleQ A B
    L^2*Real.exp (s.first-L/2)*r3UpperCount u.first ≤ q.first ∧
    L^2*Real.exp (s.second-L/2)*r3UpperCount u.second ≤ q.second ∧
    L^2*Real.exp (s.third-L/2)*r3UpperCount u.third ≤ q.third ∧
    L^2*Real.exp (s.fourth-L/2)*r3UpperCount u.fourth ≤ q.fourth ∧
    L^2*Real.exp (s.fifth-L/2)*r3UpperCount u.fifth ≤ q.fifth := by
  let t := Real.log 41
  let p := r3MiddleP (min (0.06*A) (3*t)) (min (0.06*B) (3*t))
  let p' := r3MiddleP ((0.06*A+t)/2) ((0.06*B+t)/2)
  have hL0 : 0 ≤ L := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hab := r3Middle_trials_admissible (hA.trans hAL) (hLB.trans hB)
  rcases hab with ⟨_, hu1,hu2,hu3, hv1,hv2,_,_,_,_,_⟩
  have hpa : min (0.06*A) (3*t) ≤ min (0.06*L) (3*t) := min_le_min_right _ (by linarith)
  have hpb : min (0.06*L) (3*t) ≤ min (0.06*B) (3*t) := min_le_min_right _ (by linarith)
  have hn1 := r3_middle_upper_support piBound hpa hpb hu1 hu2
  have hn2 := r3_middle_upper_support piBound
    (show (0.06*A+t)/2 ≤ (0.06*L+t)/2 by linarith) (show (0.06*L+t)/2 ≤ (0.06*B+t)/2 by linarith) hv1 hv2
  obtain ⟨hc3,hc4,hc5⟩ := r3_middle_exact_counts
  have hsq := pow_le_pow_left₀ hL0 hLB 2
  dsimp only [r3MiddleEnds,r3MiddleTrials,r3MiddleQ]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have ht' : L/4-6-L/2+4*min (0.06*L) (3*t) ≤ -0.01*L-6 := by
      linarith [min_le_left (0.06*L) (3*t)]
    have h₁ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht') (sq_nonneg L)
    have h₂ := mul_le_mul_of_nonneg_right
      (r3Middle_exp_square_mono hL0 hLB (by norm_num : (0:ℝ)≤0.01) (by linarith)) (Real.exp_pos (-6)).le
    have h₃ : L^2*Real.exp (-0.01*L-6) ≤ B^2*Real.exp (-0.01*B-6) := by
      simpa only [sub_eq_add_neg, Real.exp_add,mul_assoc] using h₂
    calc _ ≤ (2^11/24)*p^4*(L^2*Real.exp (L/4-6-L/2+4*min (0.06*L) (3*t))) :=
              middle_support_weight hn1
         _ ≤ (2^11/24)*p^4*(B^2*Real.exp (-0.01*B-6)) :=
              mul_le_mul_of_nonneg_left (h₁.trans h₃) (by positivity)
         _ = _ := by dsimp [p,t]; ring
  · have hdec := middle_const_decay hA hAL 0.03 11.5 (by norm_num) (by linarith)
    have e : Real.exp (0.35*L-11.5-L/2+4*((0.06*L+t)/2)) = 41^2*Real.exp (-0.03*L-11.5) := by
      rw [show 0.35*L-11.5-L/2+4*((0.06*L+t)/2)=t+t+(-0.03*L-11.5) by ring,
        Real.exp_add,Real.exp_add,show Real.exp t=(41:ℝ) from Real.exp_log (by norm_num)]
      ring
    calc _ ≤ (2^11/24)*p'^4*(L^2*Real.exp (0.35*L-11.5-L/2+4*((0.06*L+t)/2))) :=
              middle_support_weight hn2
         _ = ((2^11/24)*41^2*p'^4)*(L^2*Real.exp (-0.03*L-11.5)) := by rw [e]; ring
         _ ≤ ((2^11/24)*41^2*p'^4)*(A^2*Real.exp (-0.03*A-11.5)) :=
              mul_le_mul_of_nonneg_left hdec (by positivity)
         _ = _ := by dsimp [p',t]; ring
  · rw [hc3,show L/2-15-L/2=(-15:ℝ) by ring]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-15)).le]
  · rw [hc4]
    push_cast
    have he : Real.exp (min (0.43*L) (L/2-9)-L/2) ≤ min (Real.exp (-9)) (Real.exp (-0.07*A)) :=
      le_min (Real.exp_le_exp.mpr (by linarith [min_le_right (0.43*L) (L/2-9)]))
             (Real.exp_le_exp.mpr (by linarith [min_le_left (0.43*L) (L/2-9)]))
    nlinarith only [mul_le_mul hsq he (Real.exp_pos _).le (sq_nonneg B)]
  · rw [hc5, show 0.43*L-L/2 = -0.07*L by ring]
    push_cast
    nlinarith only [r3Middle_exp_square_anti hA0 hAL (by norm_num : (0:ℝ)≤0.07) (by linarith)]

theorem r3Middle_lower_support_cost {A L : ℝ} (hA : 70 ≤ A) (hAL : A ≤ L) (hL : L ≤ 200) :
    L^2*Real.exp (-L/2)*r3LowerCount (0.06*L) ≤
      A^2*2^11*16*Real.exp (-0.2*A)/(3^5*120) := by
  have ht := r3Middle_log_constants.2.1
  have hn := r3_middle_lower_support (s:=0.06*L) (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hn (show 0 ≤ L^2*Real.exp (-L/2) by positivity)
  have e : Real.exp (-L/2)*Real.exp (5*(0.06*L)) = Real.exp (-0.2*L) := by
    rw [←Real.exp_add]; congr 1; ring
  have h := r3Middle_exp_square_anti (by linarith : 0 ≤ A) hAL (by norm_num : (0:ℝ)≤0.2) (by linarith)
  calc _ ≤ _ := hmul
       _ = (2^11*16/(3^5*120))*(L^2*Real.exp (-0.2*L)) := by rw [←e]; ring
       _ ≤ (2^11*16/(3^5*120))*(A^2*Real.exp (-0.2*A)) := mul_le_mul_of_nonneg_left h (by norm_num)
       _ = _ := by ring

end OnePlusThree

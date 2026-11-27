import OnePlusThree.R3SieveTrials
import OnePlusThree.Finite

namespace OnePlusThree

/-- The model objective in the manuscript, parametrized by the trial cutoff v. -/
noncomputable def r3TrialCost (L : ℝ) (q : ℕ) (v : ℝ) : ℝ :=
  finiteBinDensity q * r3Value finiteBinDensity (r3UpperFamily (r3ExactSmall (Real.log v))
    (r3ChosenBlocks (Real.log v))) + 0.54*L*Real.exp (-L/2)*r3UpperCount (Real.log v)

theorem r3TrialCost_model {v : ℝ} (hv : 1 ≤ v) (L : ℝ) (q : ℕ) :
    r3TrialCost L q v = finiteBinDensity q * (tailSieveVolume v*r3UpperCoefficient (Real.log v)) +
      0.54*L*Real.exp (-L/2)*r3UpperCount (Real.log v) := by
  simp only [r3TrialCost,(r3Chosen_models (Real.log_nonneg hv)).1,Real.exp_log (zero_lt_one.trans_le hv)]

theorem r3_paper_upper_normalized {N q : ℕ} {v z y : ℝ} (hN : 0 < (N:ℝ)) (heven : Even N)
    (hL : 42.83 ≤ Real.log N) (hAP : PaperProgressionEstimate N) (hv : 1 ≤ v) (hz : v ≤ z)
    (hq : q ∈ oddSievePrimesBelow y \ oddSievePrimesBelow z) :
    paperSiftMass N (∏ p ∈ oddSievePrimesBelow z, p) q y /(N/2) ≤ r3TrialCost (Real.log N) q v := by
  have hqprime := (mem_oddSievePrimesBelow.mp (Finset.mem_sdiff.mp hq).1).2.1
  have he := finite_normalized_progression_error hN
  have hx : 0 < (N:ℝ)/2 := by positivity
  have hv' := Real.exp_log (zero_lt_one.trans_le hv)
  have h := r3_paper_upper_trial heven hL hAP (Real.log_nonneg hv) (by rwa [hv']) hq
  rw [hv',Nat.totient_prime hqprime] at h
  rw [r3TrialCost_model hv, ← he]
  apply (div_le_iff₀ hx).mpr
  refine h.trans_eq ?_
  unfold finiteBinDensity
  field_simp [hx.ne']

/-- A lower estimate for the completed Richert score using any pointwise choice
of admissible trial cutoffs, with the progression error in normalized units. -/
theorem r3_weighted_trial_score {N : ℕ} {z y parameter : ℝ} (hN : 0 < (N:ℝ)) (heven : Even N)
    (hL : 42.83 ≤ Real.log N) (hAP : PaperProgressionEstimate N)
    (hz : 1 ≤ z) (hzy : z ≤ y) (hy : 1 < y) (hparameter : 0 < parameter)
    (trial : ℕ → ℝ) (htrial : ∀ q ∈ oddSievePrimesBelow y \ oddSievePrimesBelow z,
      1 ≤ trial q ∧ trial q ≤ z) :
    tailSieveVolume z*r3LowerCoefficient (Real.log z) -
        0.54*Real.log N*Real.exp (-Real.log N/2)*r3LowerCount (Real.log z) -
      (∑ q ∈ oddSievePrimesBelow y \ oddSievePrimesBelow z,
        (1-Real.log q/Real.log y)*r3TrialCost (Real.log N) q (trial q))/parameter ≤
    paperRichertWeight N (∏ p ∈ oddSievePrimesBelow z, p)
      (oddSievePrimesBelow y \ oddSievePrimesBelow z) y parameter / (N/2) := by
  have hx : 0 < (N:ℝ)/2 := by positivity
  have hexp := Real.exp_log (zero_lt_one.trans_le hz)
  have hl := r3_paper_lower heven hL hAP (Real.log_nonneg hz) (by rwa [hexp] : Real.exp (Real.log z) ≤ y)
  rw [hexp] at hl
  have hmain : tailSieveVolume z*r3LowerCoefficient (Real.log z) -
      0.54*Real.log N*Real.exp (-Real.log N/2)*r3LowerCount (Real.log z) ≤
      paperSiftMass N (∏ p ∈ oddSievePrimesBelow z, p) 1 y/(N/2) := by
    rw [← finite_normalized_progression_error hN,le_div_iff₀ hx]
    convert hl using 1 <;> field_simp [hx.ne'] <;> ring
  have weighted := Finset.sum_le_sum (s := oddSievePrimesBelow y \ oddSievePrimesBelow z)
    (fun q hq => mul_le_mul_of_nonneg_left
      (r3_paper_upper_normalized hN heven hL hAP (htrial q hq).1 (htrial q hq).2 hq)
      (show 0 ≤ 1-Real.log (q:ℝ)/Real.log y from by
        obtain ⟨hqp,hp,_⟩ := mem_oddSievePrimesBelow.mp (Finset.mem_sdiff.mp hq).1
        exact sub_nonneg.mpr ((div_le_one (Real.log_pos hy)).mpr
          (Real.log_le_log (Nat.cast_pos.mpr hp.pos) hqp.le))))
  apply (sub_le_sub hmain (div_le_div_of_nonneg_right weighted hparameter.le)).trans_eq
  unfold paperRichertWeight
  rw [sub_div, div_right_comm _ parameter ((N:ℝ)/2)]
  congr 1
  apply congrArg (fun x : ℝ => x / parameter)
  simp only [div_eq_mul_inv,Finset.sum_mul,mul_assoc]

end OnePlusThree

import OnePlusThree.R3SieveReduction
import OnePlusThree.R3MiddlePartition

open scoped BigOperators

namespace OnePlusThree

private theorem middle_trial_interval {L : ℝ} (hL : 70 ≤ L) (q : ℕ) :
    0 ≤ r3MiddleTrialAt L q ∧ r3MiddleTrialAt L q ≤ 0.06*L := by
  have h58 := (r3_cutoffs_order (show 42.83 ≤ L by linarith)).1
  rw [r3_cutoff_from_seventy hL] at h58
  have h41 : Real.log 41 ≤ 0.06*L :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith)
  have hp := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 6)
  have h₁ := Real.log_le_log (by norm_num : (0:ℝ) < 6) (by norm_num : (6:ℝ) ≤ 14)
  have h₂ := Real.log_le_log (by norm_num : (0:ℝ) < 14) (by norm_num : (14:ℝ) ≤ 41)
  simp only [r3MiddleTrialAt,r3MiddleSelect,r3MiddleTrials]
  split_ifs
  all_goals constructor <;> first | apply le_min <;> linarith | exact min_le_left _ _ | linarith

/-- Normalize the actual Richert score by X times the full sieve density. -/
theorem r3_middle_normalized_score {N : ℕ} (heven : Even N) (hN : 1 < N)
    (h70 : 70 ≤ Real.log N) (hAP : PaperProgressionEstimate N) :
    let L := Real.log (N:ℝ)
    let z := Real.exp (0.06*L)
    let y := Real.exp (0.43*L)
    let middle := oddSievePrimesBelow y \ oddSievePrimesBelow z
    let u := r3MiddleTrialAt L
    r3LowerCoefficient (0.06*L) -
      (∑ q ∈ middle, (1-Real.log q/(0.43*L))/((q:ℝ)-1) *
        (tailSieveVolume (Real.exp (u q))*r3UpperCoefficient (u q))) /
        ((72/43)*tailSieveVolume z) -
      (0.54*L*Real.exp (-L/2))/tailSieveVolume z *
        (r3LowerCount (0.06*L) +
          (∑ q ∈ middle, (1-Real.log q/(0.43*L))*(r3UpperCount (u q):ℝ))/(72/43)) -
      ((∑ q ∈ middle, 1/((q:ℝ)*(q-1)))+weightedReductionError L)/tailSieveVolume z ≤
      L*(representationCount N:ℝ)/(((N:ℝ)/2)*tailSieveVolume z) := by
  classical
  dsimp only
  let L := Real.log (N:ℝ)
  let a := 0.06*L
  let b := 0.43*L
  let z := Real.exp a
  let y := Real.exp b
  let S := oddSievePrimesBelow y \ oddSievePrimesBelow z
  let w := fun q : ℕ => 1-Real.log q/b
  let u := r3MiddleTrialAt L
  let E := 0.54*L*Real.exp (-L/2)
  let X := (N:ℝ)/2
  let V := tailSieveVolume z
  have hV : 0 < V := tailSieveVolume_pos _
  have hNR : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hX : 0 < X := by dsimp [X]; positivity
  have hsmall : r3SmallCutoff L = z := r3_cutoff_from_seventy h70
  have hadm (q : ℕ) : 0 ≤ u q ∧ u q ≤ a := middle_trial_interval h70 q
  have reduced := r3_trial_reduction N heven hN (by linarith) hAP
    (fun q => Real.exp (u q)) (fun q _ =>
      ⟨Real.one_le_exp (hadm q).1, by rw [hsmall]; exact Real.exp_le_exp.mpr (hadm q).2⟩)
  dsimp only at reduced
  change X*(tailSieveVolume (r3SmallCutoff L)*r3LowerCoefficient (Real.log (r3SmallCutoff L)) -
    E*r3LowerCount (Real.log (r3SmallCutoff L)) -
    (∑ q ∈ oddSievePrimesBelow y \ oddSievePrimesBelow (r3SmallCutoff L),
      (1-Real.log q/Real.log y)*r3TrialCost L q (Real.exp (u q)))/(72/43) -
    ((∑ q ∈ oddSievePrimesBelow y \ oddSievePrimesBelow (r3SmallCutoff L),
      1/((q:ℝ)*(q-1)))+weightedReductionError L)) ≤ L*(representationCount N:ℝ) at reduced
  rw [hsmall,show Real.log y=b from Real.log_exp _,show Real.log z=a from Real.log_exp _] at reduced
  have he : (∑ q ∈ S, w q*r3TrialCost L q (Real.exp (u q))) =
      (∑ q ∈ S, w q/((q:ℝ)-1)*(tailSieveVolume (Real.exp (u q))*r3UpperCoefficient (u q))) +
        E*(∑ q ∈ S, w q*(r3UpperCount (u q):ℝ)) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have hp := (mem_oddSievePrimesBelow.mp (Finset.mem_sdiff.mp hq).1).2.1
    rw [r3TrialCost_model (Real.one_le_exp (hadm q).1),Real.log_exp,finiteBinDensity_eq hp]
    dsimp only [E]
    ring
  change X*(V*r3LowerCoefficient a-E*r3LowerCount a-
    (∑ q ∈ S, w q*r3TrialCost L q (Real.exp (u q)))/(72/43)-
      ((∑ q ∈ S, 1/((q:ℝ)*(q-1)))+weightedReductionError L)) ≤ _ at reduced
  rw [he] at reduced
  apply (le_div_iff₀ (mul_pos hX hV)).mpr
  apply le_trans _ reduced
  change (r3LowerCoefficient a -
    (∑ q ∈ S, w q/((q:ℝ)-1) * (tailSieveVolume (Real.exp (u q))*r3UpperCoefficient (u q))) /
      ((72/43)*V) - E/V*(r3LowerCount a+(∑ q ∈ S, w q*(r3UpperCount (u q):ℝ))/(72/43)) -
    ((∑ q ∈ S, 1/((q:ℝ)*(q-1)))+weightedReductionError L)/V)*(X*V) ≤ _
  field_simp [hV.ne'] <;> ring_nf <;> linarith

end OnePlusThree

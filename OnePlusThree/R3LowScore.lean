import OnePlusThree.R3LowModels
import OnePlusThree.R3LowPrimeSums
import OnePlusThree.R3LowSquare
import OnePlusThree.R3SquareFees
import OnePlusThree.R3SieveOptimizer
import OnePlusThree.R3Weighted

open scoped BigOperators

namespace OnePlusThree

theorem r3Low_score {N : ℕ} (heven : Even N) (hN : 1 < N)
    (hL : Real.log N ∈ Set.Icc 42.83 70)
    (hcut : r3SmallCutoff (Real.log N) ≤ 67)
    (htangent : r3PrimeW (Real.log 58) (0.43*Real.log N) ≤ 0.213+0.01423*Real.log N)
    (hAP : PaperProgressionEstimate N)
    (hprime : ∀ a, Real.log 40 ≤ a → a < 0.43*Real.log N → ∀ T : Finset ℕ,
      T ⊆ r3PrimeBin a (0.43*Real.log N) →
      (∑ q ∈ T, (1-Real.log q/(0.43*Real.log N))/((q:ℝ)-1)) ≤ r3PrimeW a (0.43*Real.log N)) :
    r3LowExcess (Real.log N) + 0.8/Real.log N ≤
      Real.log N*(representationCount N : ℝ)/((N:ℝ)/2) := by
  classical
  let L := Real.log (N:ℝ)
  let z := r3SmallCutoff L
  let y := r3LargeCutoff L
  let S := oddSievePrimesBelow y \ oddSievePrimesBelow z
  let v := fun q : ℕ => r3LowCutoff L (Real.log q)
  let w := fun q : ℕ => 1-Real.log q/(0.43*L)
  let P := ∏ q ∈ oddSievePrimesBelow z, q
  let X := (N:ℝ)/2
  let E := 0.54*L*Real.exp (-L/2)
  have hNR : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hX : 0 < X := by dsimp [X]; positivity
  have hpL : 0 < L := by linarith [hL.1]
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨hz,hzy⟩ := r3_cutoffs_order hL.1
  have hz' : 58 ≤ z := hz
  have hzy' : z < y := hzy
  have hS : ∀ q ∈ S, q.Prime ∧ 58 ≤ (q:ℝ) ∧ (q:ℝ) ≤ Real.exp (0.43*L) := by
    intro q hq
    obtain ⟨hyq,hzq⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hlt,hp,ho⟩ := mem_oddSievePrimesBelow.mp hyq
    exact ⟨hp,hz'.trans (le_of_not_gt fun h => hzq (mem_oddSievePrimesBelow.mpr ⟨h,hp,ho⟩)),hlt.le⟩
  have hadm (q : ℕ) : 2 ≤ v q ∧ v q ≤ z := r3LowCutoff_admissible _ _ _ hz'
  have hsmall (q : ℕ) : v q ≤ 41 := by
    dsimp only [v,r3LowCutoff]
    split <;> first | split <;> norm_num | norm_num
  have main := r3Low_middle_main hL S hS hprime htangent
  have support := r3Low_middle_count hL S hS
  have hz₂ : 2 ≤ z := by linarith
  have optimum := r3_optimal_weighted_score (z := z) (y := y) (parameter := 72/43) hNR heven hL.1 hAP
    hz₂ hzy'.le (by linarith) (by norm_num)
  have hlogy : Real.log y = 0.43*L := Real.log_exp _
  have hmin :
      (∑ q ∈ S, w q*r3TrialCost L q (r3BestCutoff L q hz₂)) ≤
      ∑ q ∈ S, w q*r3TrialCost L q (v q) := by
    apply Finset.sum_le_sum
    intro q hq
    have hqlog := (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (hS q hq).1.pos)).mpr (hS q hq).2.2
    have hw : 0 ≤ w q := sub_nonneg.mpr ((div_le_one (by positivity : 0 < 0.43*L)).mpr hqlog)
    exact mul_le_mul_of_nonneg_left ((r3BestCutoff_spec L q hz₂).2.1 _ (hadm q)) hw
  rw [hlogy] at optimum
  have hr := (sub_le_sub_left (div_le_div_of_nonneg_right hmin (by norm_num : 0 ≤ (72/43:ℝ))) _).trans optimum
  have hl := r3Low_lower_model hz' hcut
  have hc : (r3LowerCount (Real.log z) : ℝ) ≤ 131072 := by exact_mod_cast hl.2
  have sumform :
      (∑ q ∈ S, w q*r3TrialCost L q (v q)) =
      (∑ q ∈ S, (w q/((q:ℝ)-1))*tailSieveVolume (v q)) +
      E*(∑ q ∈ S, w q*(2:ℝ)^(oddPrimesBefore (v q)).card) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨hvol,hnum⟩ := r3Low_upper_exact (hadm q).1 (hsmall q)
    rw [r3TrialCost_model (by linarith [(hadm q).1]),hvol,hnum,
      finiteBinDensity_eq (hS q hq).1]
    push_cast
    dsimp [E]
    ring
  change tailSieveVolume z*r3LowerCoefficient (Real.log z) - E*r3LowerCount (Real.log z) -
    (∑ q ∈ S, w q*r3TrialCost L q (v q))/(72/43) ≤ paperRichertWeight N P S y (72/43)/X at hr
  rw [sumform] at hr
  have hR : 0.174262-r3LowMain L-r3LowProgression L ≤ paperRichertWeight N P S y (72/43)/X := by
    change (∑ q ∈ S, (w q/((q:ℝ)-1))*tailSieveVolume (v q))/(72/43) ≤ r3LowMain L at main
    change (∑ q ∈ S, w q*(2:ℝ)^(oddPrimesBefore (v q)).card) ≤ _ at support
    change _ - _ - E*(131072+_/(72/43)) ≤ _
    nlinarith only [hr, main, hl.1, mul_le_mul_of_nonneg_left hc hE, mul_le_mul_of_nonneg_left support hE]
  have square := (r3Low_square_loss S (fun q hq =>
    ⟨(hS q hq).1,by exact_mod_cast (hS q hq).2.1⟩)).le
  have endpoint := r3_endpoint_fee hL.1
  have score := r3_weighted_score N heven hN hL.1 hAP
  change paperRichertWeight N P S y (72/43) - X*((∑ q ∈ S, 1/((q:ℝ)*(q-1))) +
      weightedReductionError L) ≤ L*(representationCount N:ℝ) at score
  have scdiv := div_le_div_of_nonneg_right score hX.le
  rw [sub_div,mul_div_cancel_left₀ _ hX.ne'] at scdiv
  change r3LowExcess L+0.8/L ≤ L*(representationCount N:ℝ)/X
  unfold r3LowExcess
  linarith only [hR,square,endpoint,scdiv]

end OnePlusThree

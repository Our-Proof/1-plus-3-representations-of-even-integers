import OnePlusThree.R3MiddleScore
import OnePlusThree.R3MiddleFees
import OnePlusThree.R3MiddleModel
import OnePlusThree.R3MiddleMain
import OnePlusThree.R3MiddleNumeric
import OnePlusThree.R3BlockMiddle
import OnePlusThree.R3BlockSource
import OnePlusThree.R3PrimeCountFromPsi

namespace OnePlusThree

/-- The printed coefficient in each of the six rows bounds the actual representation count. -/
theorem r3_middle_row (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {N : ℕ} (heven : Even N) (hN : 1 < N) (hAP : PaperProgressionEstimate N)
    (i : Fin 6) (hAL : (r3MiddleRow i).left ≤ Real.log N) (hLB : Real.log N ≤ (r3MiddleRow i).right) :
    (r3MiddleRow i).resultLower*(N:ℝ)/(Real.log N)^2 < (representationCount N:ℝ) := by
  let L := Real.log N
  let primes := oddSievePrimesBelow (Real.exp (0.43*L)) \ oddSievePrimesBelow (Real.exp (0.06*L))
  have hA : 70 ≤ (r3MiddleRow i).left := by fin_cases i <;> norm_num [r3MiddleRow]
  have hB : (r3MiddleRow i).right ≤ 200 := by fin_cases i <;> norm_num [r3MiddleRow]
  have h70 := hA.trans hAL
  have h200 := hLB.trans hB
  have hL : 0 < L := by dsimp [L]; linarith
  have hNR : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hV := tailSieveVolume_pos (Real.exp (0.06*L))
  obtain ⟨volume,main,progression,square,_⟩ := r3Middle_all_comparisons i
  have hv := r3Middle_volume_row (fun ha hab => r3PrimeVolumeRatio src grh ha hab) hA hAL
  have hp (q : ℕ) (hq : q ∈ primes) :
      q.Prime ∧ 58 < q ∧ Real.exp (0.06*L) ≤ (q:ℝ) ∧ Real.log q ≤ 0.43*L := by
    apply r3Middle_prime_membership h70 h200
    simpa only [r3_cutoff_from_seventy h70, r3LargeCutoff] using hq
  have hm := r3Middle_main_actual src grh hA hAL hLB hB
  have he := r3Middle_progression_fees (r3_theta_upper_from_grh src grh) hA hAL hLB hB hV hv
    primes (fun q h => ⟨(hp q h).1,(hp q h).2.1,(hp q h).2.2.2⟩)
  have hs := r3Middle_square_fees hA hAL hV hv primes (fun q h => ⟨(hp q h).1,(hp q h).2.2.1⟩)
  have hl := r3_middle_block_lower_gt (r3_block_prime_input_of_source src grh)
    (show 0 ≤ 0.06*L by positivity) (show 0.06*L ≤ 12 by dsimp [L]; linarith)
  have total := r3_middle_normalized_score heven hN h70 hAP
  dsimp only at total
  dsimp only [primes,L] at hl he hs
  have normalized := r3Middle_row_normalization i hNR hV hL (volume.le.trans hv)
    (representations := (representationCount N:ℝ)) (by
      dsimp only [L]
      linarith only [total,hl,hm,main,he,progression,hs,square])
  exact (div_lt_iff₀ (sq_pos_of_pos hL)).mpr ((lt_div_iff₀ hNR).mp normalized)

/-- The six paper intervals cover the middle range with strict coefficient 0.431. -/
theorem r3_middle_range (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {N : ℕ} (heven : Even N) (hN : 1 < N) (hAP : PaperProgressionEstimate N)
    (h70 : 70 ≤ Real.log N) (h200 : Real.log N ≤ 200) :
    0.431*(N:ℝ)/(Real.log N)^2 < (representationCount N:ℝ) := by
  obtain ⟨i,hAL,hLB⟩ := r3Middle_row_cover h70 h200
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (r3Middle_printed i).2 (Nat.cast_nonneg N))
    (sq_nonneg (Real.log N))).trans_lt (r3_middle_row src grh heven hN hAP i hAL hLB)

end OnePlusThree

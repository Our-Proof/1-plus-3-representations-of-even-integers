import OnePlusThree.R3BlockMain
import OnePlusThree.R3SieveTrials
import OnePlusThree.R3BlockVolume
import OnePlusThree.R3PrimeMass

namespace OnePlusThree

theorem r3_block_prime_input_of_source (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH) :
    R3BlockPrimeInput :=
  R3BlockPrimeInput.ofMass fun _ _ S ha hab hs => r3PrimeMass src grh ha hab S hs

theorem r3_block_source_volume (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {b : ℝ} (hb : 12 ≤ b) : 0.70 < tailSieveVolume (Real.exp b)*b := by
  have h40 := Real.log_le_log (by norm_num : (0:ℝ)<40) (by norm_num : (40:ℝ)≤240)
  have hl : Real.log (240:ℝ) < 12 := by r3_decimal
  apply r3_tail_volume_gt_070 hb
  simpa only [Real.exp_log (by norm_num : (0:ℝ)<240)] using
    r3PrimeVolumeRatio src grh h40 (hl.trans_le hb)

theorem r3_block_source_lower (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {s : ℝ} (hs : 12 ≤ s) : 0.974 < r3LowerCoefficient s :=
  r3_lower_block_main_gt_0974 (r3_block_prime_input_of_source src grh) hs

theorem r3_block_source_upper (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {s b : ℝ} (hs : Real.log 41 ≤ s) (h12 : 12 ≤ b) (hb : s ≤ b) :
    r3UpperCoefficient s * (tailSieveVolume (Real.exp s) / tailSieveVolume (Real.exp b)) <
      (if s < 6 then 1.13 else 1.105)*(b/s) := by
  apply r3_upper_block_main_with_volume_ratio (r3_block_prime_input_of_source src grh) hs h12 hb
  rcases lt_or_eq_of_le hb with hlt|rfl
  · exact r3PrimeVolumeRatio src grh ((Real.log_le_log (by norm_num) (by norm_num : (40:ℝ)≤41)).trans hs) hlt
  · have hs0 : 0 < s := by linarith
    have he : 0 < Real.exp s-2 := by linarith [Real.add_one_le_exp s]
    rw [div_self (tailSieveVolume_pos _).ne']
    unfold r3PrimeVolumeBound
    rw [div_self hs0.ne',one_mul,Real.one_le_exp_iff]
    unfold r3PrimeEta
    positivity

end OnePlusThree

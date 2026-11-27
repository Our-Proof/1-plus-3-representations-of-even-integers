import OnePlusThree.R3LowSieve
import OnePlusThree.R3SieveTrials
import OnePlusThree.R3SieveSmall

open scoped BigOperators

namespace OnePlusThree

private theorem low_sort_volume (v : ℝ) :
    rosserVolume finiteBinDensity ((oddPrimesBefore v).sort (· ≥ ·)) = tailSieveVolume v := by
  unfold rosserVolume tailSieveVolume
  rw [← List.prod_toFinset _ (Finset.sort_nodup ..)]
  simp only [Finset.sort_toFinset]
  exact Finset.prod_congr rfl fun q hq => by rw [finiteBinDensity_eq (mem_oddPrimesBefore.mp hq).2.1]

theorem r3Low_upper_exact {v : ℝ} (h₁ : 2 ≤ v) (h₂ : v ≤ 41) :
    tailSieveVolume v * r3UpperCoefficient (Real.log v) = tailSieveVolume v ∧
    r3UpperCount (Real.log v) = 2^(oddPrimesBefore v).card := by
  have hv : 0 < v := by linarith
  have hs : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
  have he := (r3_small_exact hs (Real.log_le_log hv h₂)).1
  have hm := (r3Chosen_models hs).1
  rw [he,r3Exact_value,r3ExactSmall,Real.exp_log hv,min_eq_left h₂,low_sort_volume] at hm
  refine ⟨hm.symm,?_⟩
  unfold r3UpperCount
  rw [he,r3ExactSmall,Real.exp_log hv,min_eq_left h₂,rosserSubsets_eq_sublists]
  simp

private theorem low_primes_41 : oddPrimesBefore 41 = oddPrimesBefore 38 := by
  rw [show (41:ℝ) = (41:ℕ) by norm_num,show (38:ℝ) = (38:ℕ) by norm_num,
    r3Low_oddPrimes_nat,r3Low_oddPrimes_nat]
  decide

private theorem low_binomial_bound (m : ℕ) (hm : m ≤ 6) :
    (∑ r ∈ Finset.range 5, m.choose r)*2048 + m.choose 5*2048 ≤ 131072 := by
  interval_cases m <;> decide

/-- The actual lower family at every low-range cutoff has a single degree-five
block and the exact small-prime factor. -/
theorem r3Low_lower_model {z : ℝ} (hz : 58 ≤ z) (hz' : z ≤ 67) :
    0.174262 < tailSieveVolume z * r3LowerCoefficient (Real.log z) ∧
    r3LowerCount (Real.log z) ≤ 131072 := by
  have hpz : 0 < z := by linarith
  have hs : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hl : r3BlockRight (Real.log z) 1 ≤ Real.log 41 := by
    have h := Real.log_le_log hpz (show z ≤ 41^3 by linarith)
    rw [Real.log_pow] at h
    norm_num [r3BlockRight] at h ⊢
    linarith
  have hp := (r3ChosenPrefix_families (n := 1) hs
    (show 1 ≤ r3BlockCount (Real.log z) by unfold r3BlockCount; omega) hl).2
  rw [r3ChosenPrefix_one] at hp
  let B := oddPrimesBefore z \ oddPrimesBefore 41
  have hb : r3GeometricBlock (Real.log z) 0 = B := by
    have hl' : Real.log z/3 ≤ Real.log 41 := by simpa [r3BlockRight] using hl
    simp [B,r3GeometricBlock,r3BlockLeft,r3BlockRight,max_eq_left hl',Real.exp_log hpz,
      Real.exp_log (by norm_num : (0:ℝ)<41)]
  rw [hb] at hp
  have hsmall : r3ExactSmall (Real.log z) = (oddPrimesBefore 41).sort (· ≥ ·) := by
    simp [r3ExactSmall,Real.exp_log hpz,min_eq_right (by linarith : 41 ≤ z)]
  have hcard : B.card ≤ 6 := by
    have sub : B ⊆ oddPrimesBefore 67 \ oddPrimesBefore 41 := fun p hp =>
      Finset.mem_sdiff.mpr ⟨r3Low_primes_subset hz' (Finset.mem_sdiff.mp hp).1,(Finset.mem_sdiff.mp hp).2⟩
    apply (Finset.card_le_card sub).trans
    rw [r3Low_primes_sixtySeven,low_primes_41,r3Low_primes_thirtyEight]
    decide
  have hg (p) (hp : p ∈ B) : 0 ≤ finiteBinDensity p ∧ finiteBinDensity p ≤ 1/40 := by
    obtain ⟨hzp,h41⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨_,hpr,h3⟩ := mem_oddPrimesBefore.mp hzp
    have hlarge : (41:ℝ) ≤ p := le_of_not_gt fun ht => h41 (mem_oddPrimesBefore.mpr ⟨ht,hpr,h3⟩)
    rw [finiteBinDensity_eq hpr]
    exact ⟨div_nonneg (by norm_num) (by linarith),one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
  obtain ⟨_,herr,_⟩ := r3Bonferroni_errors B finiteBinDensity
    (fun q hq => ⟨(hg _ hq).1,(hg _ hq).2.trans (by norm_num)⟩) 2
  have herr' : r3SieveVolume B finiteBinDensity - r3Bonferroni B finiteBinDensity 5 ≤ (1/40:ℝ)^6 :=
    herr.trans (r3Low_sixth_moment B _ hcard hg)
  have hvol : r3SieveVolume B finiteBinDensity * tailSieveVolume 41 = tailSieveVolume z := by
    unfold r3SieveVolume tailSieveVolume
    have he : (∏ p ∈ B, (1-finiteBinDensity p)) = ∏ p ∈ B, (1-1/((p:ℝ)-1)) := by
      exact Finset.prod_congr rfl fun p hp => by
        rw [finiteBinDensity_eq (mem_oddPrimesBefore.mp (Finset.mem_sdiff.mp hp).1).2.1]
    rw [he]
    exact Finset.prod_sdiff (r3Low_primes_subset (show 41 ≤ z by linarith))
  have hm := (r3Chosen_models hs).2
  rw [hp,hsmall,Real.exp_log hpz] at hm
  have hv : tailSieveVolume 41 = 51765/262144 := by simpa [tailSieveVolume,low_primes_41] using r3Low_exact_volumes.1
  have hcount : ((oddPrimesBefore 41).sort (· ≥ ·)).length = 11 := by
    simp [low_primes_41,r3Low_primes_thirtyEight]
  constructor
  · simp only [r3LowerFamily,r3UpperFamily,r3Value_append,r3Value_product,r3CutTerms_value _ _ (Finset.sort_nodup ..),
      r3LayerTerms_value _ _ (Finset.sort_nodup ..),r3Exact_value,low_sort_volume,Finset.sort_toFinset] at hm
    have h5 : r3Bonferroni B finiteBinDensity 5 =
        r3Bonferroni B finiteBinDensity 4-rosserMoment B finiteBinDensity 5 := by
      rw [show 5=4+1 from rfl,r3Bonferroni]; norm_num; ring
    norm_num at hm
    have hf := (r3Low_density_and_support hz').1
    rw [hv] at hvol hm
    nlinarith [herr',h5]
  · unfold r3LowerCount
    rw [hp,hsmall,r3LowerFamily_length_cons]
    simp [r3LowerFamily,r3UpperFamily,rosserSubsets_eq_sublists,r3CutTerms_length,hcount] 
    exact low_binomial_bound _ hcard

end OnePlusThree

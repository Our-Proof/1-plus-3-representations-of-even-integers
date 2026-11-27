module

public import OnePlusThree.TailSieve
public import OnePlusThree.TailError
public import OnePlusThree.Margin
public import OnePlusThree.Product
public import OnePlusThree.PaperCore
public import OnePlusThree.Squares
public import OnePlusThree.WeightedAssembly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open scoped BigOperators

namespace OnePlusThree

noncomputable abbrev tailSmallCutoff (N : ℕ) : ℝ := (N : ℝ) ^ (3 / 50 : ℝ)
noncomputable abbrev tailMiddleCutoff (N : ℕ) : ℝ := (N : ℝ) ^ (17 / 40 : ℝ)
noncomputable abbrev tailSieveLevel (N : ℕ) : ℝ := (N : ℝ) ^ (47 / 100 : ℝ)
noncomputable abbrev tailAuxiliary (N q : ℕ) : ℝ :=
  tailUpperCutoff (tailSmallCutoff N) (tailSieveLevel N / q)
noncomputable abbrev tailSmallProduct (z : ℝ) : ℕ := ∏ p ∈ oddPrimesBefore z, p
noncomputable abbrev tailMiddlePrimes (N : ℕ) : Finset ℕ :=
  oddPrimesBefore (tailMiddleCutoff N) \ oddPrimesBefore (tailSmallCutoff N)
noncomputable abbrev tailScaledWeight (N q : ℕ) : ℝ :=
  (1 - Real.log q / Real.log (tailMiddleCutoff N)) / (4 - 1 / (17 / 40))
noncomputable abbrev tailDensity (d : ℕ) : ℝ := 1 / (Nat.totient d : ℝ)
noncomputable abbrev tailAPError (N : ℕ) : ℝ := 0.27 * Real.log N * Real.sqrt N
noncomputable abbrev tailDivisibleMass (N b : ℕ) : ℝ := paperSiftMass N 1 b (tailMiddleCutoff N)
noncomputable abbrev tailSiftAt (N b : ℕ) (z : ℝ) : ℝ :=
  paperSiftMass N (tailSmallProduct z) b (tailMiddleCutoff N)
noncomputable abbrev tailLiteratureError : ℝ := (1 / 76) * 559 * Real.exp 2
noncomputable abbrev tailLowerConstant (f : ℝ → ℝ) : ℝ := f 4 - tailLiteratureError * tailSieveDecay (47 / 6)
noncomputable abbrev tailUpperConstant (F : ℝ → ℝ) : ℝ := F 4 + tailLiteratureError * tailSieveDecay (23 / 4)
noncomputable abbrev tailCoefficient (N : ℕ) (lower upper : ℝ) (b : ℕ) : ℝ :=
  if b = 1 then lower * tailSieveVolume (tailSmallCutoff N)
  else upper * tailSieveVolume (tailAuxiliary N b)

theorem tail_middle_membership {N q : ℕ} :
    q ∈ tailMiddlePrimes N ↔ q.Prime ∧ 3 ≤ q ∧ tailSmallCutoff N ≤ q ∧ (q : ℝ) < tailMiddleCutoff N := by
  simp only [tailMiddlePrimes, Finset.mem_sdiff, mem_oddPrimesBefore]
  constructor
  · rintro ⟨⟨hy, hp, h₃⟩, hn⟩
    exact ⟨hp, h₃, le_of_not_gt (fun h => hn ⟨h, hp, h₃⟩), hy⟩
  · rintro ⟨hp, h₃, hz, hy⟩
    exact ⟨⟨hy, hp, h₃⟩, fun h => hz.not_gt h.1⟩

theorem tail_scaled_weight_range {N q : ℕ} (hN : 1 < (N : ℝ)) (hq : q ∈ tailMiddlePrimes N) :
    0 ≤ tailScaledWeight N q ∧ tailScaledWeight N q ≤ 1 := by
  have hprops := tail_middle_membership.mp hq
  have hy := Real.one_lt_rpow hN (show (0 : ℝ) < 17 / 40 by norm_num)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hprops.1.pos
  have h₁ := div_nonneg (Real.log_natCast_nonneg q) (Real.log_pos hy).le
  have h₂ := (div_le_one₀ (Real.log_pos hy)).mpr (Real.log_le_log hqpos hprops.2.2.2.le)
  unfold tailScaledWeight
  constructor
  · exact div_nonneg (sub_nonneg.mpr h₂) (by norm_num)
  · apply (div_le_one₀ (by norm_num : (0 : ℝ) < 4 - 1 / (17 / 40))).mpr
    change 1 - Real.log q / Real.log ((N : ℝ) ^ (17 / 40 : ℝ)) ≤ _
    linarith

/-- The exact Richert expression at the half-open tail cutoffs. -/
theorem tail_richert_weight_eq (N : ℕ) :
    paperRichertWeight N (tailSmallProduct (tailSmallCutoff N)) (tailMiddlePrimes N)
        (tailMiddleCutoff N) (4 - 1 / (17 / 40)) =
      tailSiftAt N 1 (tailSmallCutoff N) -
        ∑ q ∈ tailMiddlePrimes N, tailScaledWeight N q * tailSiftAt N q (tailSmallCutoff N) := by
  unfold paperRichertWeight
  simp only [tailScaledWeight, div_eq_mul_inv, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- The exact remainder sum in the cited linear-sieve theorem. -/
noncomputable abbrev tailBjsRemainder (N b : ℕ) (divisors : ℕ → Finset ℕ) : ℝ :=
  ∑ d ∈ divisors b, |tailDivisibleMass N (b*d) - tailDensity d * tailDivisibleMass N b|

/-- The hypotheses on the assembled project pieces are the lower and upper
inequalities of BJS, the monotonicity/positivity of the actual weighted sift,
and the separately bounded total absolute error. -/
theorem tail_raw_of_explicit_sieves {N : ℕ} (hN : 1 < (N : ℝ))
    (f F : ℝ → ℝ) (hf : MonotoneOn f (Set.Ici 2)) (hF : AntitoneOn F (Set.Ici 2))
    (divisors : ℕ → Finset ℕ) (budget : ℝ)
    (hmass : ∀ b ∈ insert 1 (tailMiddlePrimes N), 0 ≤ tailDivisibleMass N b)
    (hsift : ∀ q ∈ tailMiddlePrimes N, Antitone (tailSiftAt N q))
    (bjsLower : (tailSmallCutoff N)^2 ≤ tailSieveLevel N →
      (f (Real.log (tailSieveLevel N) / Real.log (tailSmallCutoff N)) -
        tailLiteratureError * tailSieveDecay (Real.log (tailSieveLevel N) / Real.log (tailSmallCutoff N))) *
        (tailSieveVolume (tailSmallCutoff N) * tailDivisibleMass N 1) -
        tailBjsRemainder N 1 divisors ≤ tailSiftAt N 1 (tailSmallCutoff N))
    (bjsUpper : ∀ q ∈ tailMiddlePrimes N, 1 < tailAuxiliary N q →
      tailAuxiliary N q ≤ tailSieveLevel N / q →
      tailSiftAt N q (tailAuxiliary N q) ≤
        (F (Real.log (tailSieveLevel N / q) / Real.log (tailAuxiliary N q)) +
          tailLiteratureError * tailSieveDecay (Real.log (tailSieveLevel N / q) / Real.log (tailAuxiliary N q))) *
          (tailSieveVolume (tailAuxiliary N q) * tailDivisibleMass N q) + tailBjsRemainder N q divisors)
    (hbudget : tailSieveError (tailDivisibleMass N) tailDensity ((N : ℝ) / 2)
        (tailCoefficient N (tailLowerConstant f) (tailUpperConstant F) 1) 1 (divisors 1) +
      (∑ q ∈ tailMiddlePrimes N, tailScaledWeight N q *
        tailSieveError (tailDivisibleMass N) tailDensity ((N : ℝ) / 2)
          (tailCoefficient N (tailLowerConstant f) (tailUpperConstant F) q) q (divisors q)) ≤ budget) :
    tailLowerConstant f * tailSieveVolume (tailSmallCutoff N) * ((N : ℝ) / 2) -
      (∑ q ∈ tailMiddlePrimes N, tailScaledWeight N q *
        ((tailUpperConstant F * tailSieveVolume (tailAuxiliary N q)) * (((N : ℝ) / 2) * tailDensity q))) -
      budget ≤ paperRichertWeight N (tailSmallProduct (tailSmallCutoff N)) (tailMiddlePrimes N)
        (tailMiddleCutoff N) (4 - 1 / (17 / 40)) := by
  have hlo := tail_apply_lower_sieve f hN hf
    (mul_nonneg (tailSieveVolume_pos _).le (hmass 1 (Finset.mem_insert_self _ _))) bjsLower
  have hcoeff (q : ℕ) (hq : q ∈ tailMiddlePrimes N) :
      tailCoefficient N (tailLowerConstant f) (tailUpperConstant F) q =
        tailUpperConstant F * tailSieveVolume (tailAuxiliary N q) := by
    exact ite_eq_right (by have h := (tail_middle_membership.mp hq).2.1; omega)
  have hu (q : ℕ) (hq : q ∈ tailMiddlePrimes N) :=
    tail_apply_upper_sieve F (tailSiftAt N q) (Real.one_lt_rpow hN (show (0 : ℝ) < 3 / 50 by norm_num))
      (tail_middle_prime_level hN (by exact_mod_cast (tail_middle_membership.mp hq).1.pos)
        (tail_middle_membership.mp hq).2.2.2.le) hF (hsift q hq)
      (show 0 ≤ tailLiteratureError by unfold tailLiteratureError; positivity)
      (mul_nonneg (tailSieveVolume_pos _).le (hmass q (Finset.mem_insert_of_mem hq))) (bjsUpper q hq)
  have hbudget' : tailSieveError (tailDivisibleMass N) tailDensity ((N : ℝ) / 2)
        (tailLowerConstant f * tailSieveVolume (tailSmallCutoff N)) 1 (divisors 1) +
      (∑ q ∈ tailMiddlePrimes N, tailScaledWeight N q *
        tailSieveError (tailDivisibleMass N) tailDensity ((N : ℝ) / 2)
          (tailUpperConstant F * tailSieveVolume (tailAuxiliary N q)) q (divisors q)) ≤ budget := by
    convert hbudget using 2
    · simp [tailCoefficient]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hcoeff q hq]
  have h := tail_weighted_sieve_lower (tailDivisibleMass N) tailDensity ((N : ℝ) / 2)
    (tailLowerConstant f * tailSieveVolume (tailSmallCutoff N)) (tailSiftAt N 1 (tailSmallCutoff N)) budget
    (fun q => tailUpperConstant F * tailSieveVolume (tailAuxiliary N q))
    (fun q => tailSiftAt N q (tailSmallCutoff N)) (tailScaledWeight N) (divisors 1)
    (tailMiddlePrimes N) divisors (fun q hq => (tail_scaled_weight_range hN hq).1)
    (by simpa only [tailLowerConstant, mul_assoc] using hlo)
    (fun q hq => by simpa only [tailUpperConstant, mul_assoc] using hu q hq) hbudget'
  rw [tail_richert_weight_eq]
  simpa only [tailDensity, Nat.totient_one, Nat.cast_one, div_one, mul_one] using h

/-- The genuine Euler volumes at the two cutoffs obey the majorant in (5.4). -/
theorem tail_actual_volume_ratio {N q lower upper : ℝ} (hN : 1 < N)
    (hlarge : 12000 ≤ Real.log N) (hqpos : 0 < q) (hq : q ≤ N ^ (17 / 40 : ℝ))
    (hthreshold : Real.log 320 < 6)
    (henclosure : ∀ x : ℝ, 320 ≤ x → lower ≤ tailHLeft x ∧ tailHLeft x ≤ upper)
    (hwidth : Real.exp (upper - lower) - 1 ≤ 0.012869396) :
    tailSieveVolume (tailUpperCutoff (N ^ (3 / 50 : ℝ)) (N ^ (47 / 100 : ℝ) / q)) /
        tailSieveVolume (N ^ (3 / 50 : ℝ)) ≤
      (1 + 1 / 76) * max 1 ((23 / 4) * (3 / 50) / (47 / 100 - Real.log q / Real.log N)) := by
  have hcut := tail_upper_cutoff_above_threshold hN hlarge hqpos hq hthreshold
  have h := tailSieveVolumeRatio_le henclosure hwidth hcut.le
    (tail_upper_level (Real.one_lt_rpow hN (show 0 < (3 / 50 : ℝ) by norm_num))
      (tail_middle_prime_level hN hqpos hq)).2.1
  rwa [tail_prime_log_ratio hN hqpos hq] at h

/-- Sum (5.4) cell by cell. Each input prime mass is for the actual subset
of middle primes in that cell. The upper endpoint bounds the volume ratio. -/
theorem tail_actual_weighted_volume_bound {N lower upper : ℝ}
    (middle bins : Finset ℕ) (bin : ℕ → ℕ) (left right mass : ℕ → ℝ)
    (hN : 1 < N) (hlarge : 12000 ≤ Real.log N)
    (hq : ∀ q ∈ middle, 1 < (q : ℝ) ∧ (q : ℝ) ≤ N ^ (17 / 40 : ℝ))
    (hthreshold : Real.log 320 < 6)
    (henclosure : ∀ x : ℝ, 320 ≤ x → lower ≤ tailHLeft x ∧ tailHLeft x ≤ upper)
    (hwidth : Real.exp (upper - lower) - 1 ≤ 0.012869396)
    (hmap : ∀ q ∈ middle, bin q ∈ bins)
    (hcover : ∀ q ∈ middle, left (bin q) ≤ Real.log q / Real.log N ∧
      Real.log q / Real.log N ≤ right (bin q))
    (hcell : ∀ j ∈ bins, left j ≤ right j ∧ right j ≤ 17 / 40)
    (hmass : ∀ j ∈ bins, (∑ q ∈ middle.filter (fun q => bin q = j),
      1 / ((q : ℝ) - 1)) ≤ mass j) :
    (∑ q ∈ middle, ((1 - (Real.log q / Real.log N) / (17 / 40)) *
        (tailSieveVolume (tailUpperCutoff (N ^ (3 / 50 : ℝ)) (N ^ (47 / 100 : ℝ) / q)) /
          tailSieveVolume (N ^ (3 / 50 : ℝ)))) * (1 / ((q : ℝ) - 1))) ≤
    ∑ j ∈ bins, ((1 - left j / (17 / 40)) * ((1 + 1 / 76) *
      max 1 ((23 / 4) * (3 / 50) / (47 / 100 - right j)))) * mass j := by
  apply tail_sum_by_bins middle bins bin _ _ _ mass hmap _ _ _ hmass
  · intro q hq'
    exact one_div_nonneg.mpr (sub_nonneg.mpr (hq q hq').1.le)
  · intro q hq'
    obtain ⟨hleft, hright⟩ := hcover q hq'
    have hb := (hcell _ (hmap q hq')).2
    apply tail_bin_weight_ratio hleft hright hb (by norm_num) (by linarith)
      (by norm_num) (by norm_num) (div_nonneg (tailSieveVolume_pos _).le (tailSieveVolume_pos _).le)
    exact tail_actual_volume_ratio hN hlarge (lt_trans zero_lt_one (hq q hq').1)
      (hq q hq').2 hthreshold henclosure hwidth
  · intro j hj
    have h := (hcell j hj).1.trans (hcell j hj).2
    have hw : 0 ≤ 1 - left j / (17 / 40) :=
      sub_nonneg.mpr ((div_le_one₀ (by norm_num : (0 : ℝ) < 17 / 40)).2 h)
    exact mul_nonneg hw (mul_nonneg (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)))

/-- Convert the interval estimate to the exact coefficient and density that
occur in the modified sieve sequence. At primes its density is 1/(q-1). -/
theorem tail_weighted_volume_of_bins {N : ℕ} {u upper lower : ℝ}
    (bins : Finset ℕ) (bin : ℕ → ℕ) (left right mass : ℕ → ℝ)
    (hN : 1 < (N : ℝ)) (hlarge : 12000 ≤ Real.log N)
    (hu : 0 ≤ u) (hthreshold : Real.log 320 < 6)
    (henclosure : ∀ x : ℝ, 320 ≤ x → lower ≤ tailHLeft x ∧ tailHLeft x ≤ upper)
    (hwidth : Real.exp (upper - lower) - 1 ≤ 0.012869396)
    (hmap : ∀ q ∈ tailMiddlePrimes N, bin q ∈ bins)
    (hcover : ∀ q ∈ tailMiddlePrimes N, left (bin q) ≤ Real.log q / Real.log N ∧
      Real.log q / Real.log N ≤ right (bin q))
    (hcell : ∀ j ∈ bins, left j ≤ right j ∧ right j ≤ 17 / 40)
    (hmass : ∀ j ∈ bins, (∑ q ∈ (tailMiddlePrimes N).filter (fun q => bin q = j),
      1 / ((q : ℝ) - 1)) ≤ mass j) :
    u * (∑ q ∈ tailMiddlePrimes N, (tailScaledWeight N q *
        (tailSieveVolume (tailAuxiliary N q) / tailSieveVolume (tailSmallCutoff N))) * tailDensity q) ≤
    (u / (4 - 1 / (17 / 40))) * ∑ j ∈ bins, ((1 - left j / (17 / 40)) * ((1 + 1 / 76) *
      max 1 ((23 / 4) * (3 / 50) / (47 / 100 - right j)))) * mass j := by
  have hb := tail_actual_weighted_volume_bound (tailMiddlePrimes N) bins bin left right mass
    hN hlarge (fun q hq => ⟨by exact_mod_cast (tail_middle_membership.mp hq).1.one_lt,
        (tail_middle_membership.mp hq).2.2.2.le⟩) hthreshold henclosure hwidth hmap hcover hcell hmass
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (div_nonneg hu (by norm_num)))
  apply le_of_eq
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hp := (tail_middle_membership.mp hq).1
  rw [tailScaledWeight, tailMiddleCutoff, Real.log_rpow (zero_lt_one.trans hN),
    tailDensity, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  simp only [tailAuxiliary, tailSieveLevel, tailSmallCutoff, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The exact width of one of the 1024 half-open cells in §5.3. -/
noncomputable abbrev tailBinWidth : ℝ := ((17 / 40 : ℝ) - 3 / 50) / 1024
noncomputable abbrev tailBinLeft (j : ℕ) : ℝ := 3 / 50 + tailBinWidth * j
noncomputable abbrev tailBinRight (j : ℕ) : ℝ := 3 / 50 + tailBinWidth * ((j : ℝ) + 1)
noncomputable def tailPrimeBin (N q : ℕ) : ℕ :=
  ⌊((Real.log q / Real.log N) - 3 / 50) / tailBinWidth⌋₊

theorem tail_bin_endpoints {j : ℕ} (hj : j ∈ Finset.range 1024) :
    3 / 50 ≤ tailBinLeft j ∧ tailBinLeft j ≤ tailBinRight j ∧
      tailBinRight j ≤ 17 / 40 := by
  have hmax : (j : ℝ) ≤ 1023 := by exact_mod_cast (show j ≤ 1023 by have := Finset.mem_range.mp hj; omega)
  have hmin : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  unfold tailBinLeft tailBinRight tailBinWidth
  constructor
  · linarith
  constructor <;> linarith

theorem tail_prime_bin_membership {N q : ℕ} (hN : 1 < (N : ℝ)) (hq : q ∈ tailMiddlePrimes N) :
    tailPrimeBin N q ∈ Finset.range 1024 ∧
    tailBinLeft (tailPrimeBin N q) ≤ Real.log q / Real.log N ∧
    Real.log q / Real.log N < tailBinRight (tailPrimeBin N q) := by
  obtain ⟨hp, _, hz, hy⟩ := tail_middle_membership.mp hq
  have hL := Real.log_pos hN
  have hpos := zero_lt_one.trans hN
  have hlo := Real.log_le_log (Real.rpow_pos_of_pos hpos (3 / 50 : ℝ)) hz
  have hhi := Real.log_lt_log (show 0 < (q : ℝ) by exact_mod_cast hp.pos) hy
  change Real.log ((N : ℝ) ^ (3 / 50 : ℝ)) ≤ _ at hlo
  change _ < Real.log ((N : ℝ) ^ (17 / 40 : ℝ)) at hhi
  rw [Real.log_rpow hpos] at hlo hhi
  have hxl := (le_div_iff₀ hL).2 hlo
  have hxr := (div_lt_iff₀ hL).2 hhi
  have hw : 0 < tailBinWidth := by norm_num [tailBinWidth]
  have hfloor : (tailPrimeBin N q : ℝ) ≤ ((Real.log q / Real.log N) - 3 / 50) / tailBinWidth :=
    Nat.floor_le (div_nonneg (sub_nonneg.mpr hxl) hw.le)
  have hnext : ((Real.log q / Real.log N) - 3 / 50) / tailBinWidth < (tailPrimeBin N q : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hl := (le_div_iff₀ hw).1 hfloor
  have hr := (div_lt_iff₀ hw).1 hnext
  simp only [tailBinWidth] at hl hr
  refine ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩
  · exact_mod_cast (show (tailPrimeBin N q : ℝ) < 1024 by linarith)
  · unfold tailBinLeft tailBinWidth; linarith
  · unfold tailBinRight tailBinWidth; linarith

/-- Normalize the main terms after the true lower and upper sieves have been
combined. The cost inequalities are expressed in units X V(z), as in §5.3.
The weighted prime factor in the certificate is the same finite sum as in W. -/
theorem tail_count_of_raw_sieve {N : ℕ} (middle : Finset ℕ)
    (volumeAt weight density : ℕ → ℝ)
    (volume lower upper errorBudget edgeCost weightedBound ap₀ edges₀ score : ℝ)
    (hN : 1 < (N : ℝ)) (hlarge : 12000 ≤ Real.log N)
    (hvolume : 1 / (2 * 0.06 * Real.log N) ≤ volume)
    (hraw : lower * volume * ((N : ℝ) / 2) -
      (∑ q ∈ middle, weight q * ((upper * volumeAt q) * (((N : ℝ) / 2) * density q))) -
      errorBudget ≤ score)
    (hweighted : upper * (∑ q ∈ middle, (weight q * (volumeAt q / volume)) * density q) ≤
      weightedBound)
    (hAP : errorBudget / (((N : ℝ) / 2) * volume) ≤ ap₀)
    (hedges : edgeCost / (((N : ℝ) / 2) * volume) ≤ edges₀)
    (hcertificate : 0.064991566 ≤ lower - weightedBound - ap₀ - edges₀)
    (hweightedReduction : score - edgeCost ≤ Real.log N * representationCount N) :
    0.27 * (N : ℝ) / Real.log N ^ 2 < representationCount N := by
  have hNpos := lt_trans zero_lt_one hN
  have hL := Real.log_pos hN
  have hV : 0 < volume := lt_of_lt_of_le (by positivity) hvolume
  have hXV : 0 < ((N : ℝ) / 2) * volume := by positivity
  have hsum :
      (((N : ℝ) / 2) * volume) *
          (upper * ∑ q ∈ middle, (weight q * (volumeAt q / volume)) * density q) =
        ∑ q ∈ middle, weight q * ((upper * volumeAt q) * (((N : ℝ) / 2) * density q)) := by
    rw [← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    field_simp [hV.ne']
  have hsub := mul_le_mul_of_nonneg_left hweighted hXV.le
  rw [hsum] at hsub
  have hap := (div_le_iff₀ hXV).mp hAP
  have hed := (div_le_iff₀ hXV).mp hedges
  have hcert := mul_le_mul_of_nonneg_right hcertificate hXV.le
  apply tail_representation_count hNpos hL hvolume
  nlinarith only [hraw, hweightedReduction, hsub, hap, hed, hcert]

/-- The square tail uses the telescoping integer majorant, also when a prime
is exactly the lower endpoint. -/
theorem tail_reciprocal_pair_sum (s : Finset ℕ) (z : ℝ) (hz : 1 < z)
    (hs : ∀ q ∈ s, z ≤ (q : ℝ)) :
    (∑ q ∈ s, 1 / ((q : ℝ) * ((q : ℝ) - 1))) ≤ 1 / (z - 1) := by
  classical
  induction s using Finset.induction_on_min generalizing z with
  | empty => simpa using (show 0 ≤ 1 / (z - 1) by positivity)
  | insert q s hmin ih =>
    have hq := hs q (Finset.mem_insert_self q s)
    have hq₁ : 1 < (q : ℝ) := hz.trans_le hq
    have hqpos : 0 < (q : ℝ) := by linarith
    have hqm : 0 < (q : ℝ) - 1 := by linarith
    have htail := ih ((q : ℝ) + 1) (by linarith) (by
      intro p hp
      exact_mod_cast (Nat.succ_le_of_lt (hmin p hp)))
    rw [add_sub_cancel_right] at htail
    have hstep : 1 / ((q : ℝ) * ((q : ℝ) - 1)) + 1 / (q : ℝ) =
        1 / ((q : ℝ) - 1) := by field_simp; ring
    rw [Finset.sum_insert (fun h => (lt_irrefl q) (hmin q h))]
    exact (add_le_add le_rfl htail).trans (hstep.le.trans
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)))

/-- Normalized analytic tail with the real modulus cost, the original
progression hypothesis of Lemma 2, and the directed certificate at L=12000. -/
theorem tail_count_from_paper_sieve {N : ℕ} (hN : 1 < N) (heven : Even N)
    (hlarge : 12000 ≤ Real.log N) (hAP : PaperProgressionEstimate N)
    (lower upper Q₀ weightedBound : ℝ) (hQ₀ : 0 ≤ Q₀)
    (hmertens : 1 / (2 * (0.06 * Real.log N)) ≤
      ∏ p ∈ allPrimesBefore (tailSmallCutoff N), (1 - 1 / (p : ℝ)))
    (hweighted : upper * (∑ q ∈ tailMiddlePrimes N, (tailScaledWeight N q *
      (tailSieveVolume (tailAuxiliary N q) / tailSieveVolume (tailSmallCutoff N))) * tailDensity q) ≤ weightedBound)
    (hraw : lower * tailSieveVolume (tailSmallCutoff N) * ((N : ℝ) / 2) -
      (∑ q ∈ tailMiddlePrimes N, tailScaledWeight N q *
        ((upper * tailSieveVolume (tailAuxiliary N q)) * (((N : ℝ) / 2) * tailDensity q))) -
      4 * tailAPError N * Q₀ * tailSieveLevel N ≤
        paperRichertWeight N (tailSmallProduct (tailSmallCutoff N)) (tailMiddlePrimes N)
          (tailMiddleCutoff N) (4 - 1 / (17 / 40)))
    (hcertificate : 0.064991566 ≤ lower - weightedBound -
      4.32 * 0.06 * Q₀ * 12000 ^ 2 * Real.exp (-(0.03 * 12000)) -
      2 * 0.06 * 12000 * (weightedReductionError 12000 + 1 / (Real.exp (0.06 * 12000) - 1))) :
    0.27 * (N : ℝ) / Real.log N ^ 2 < representationCount N := by
  have hN₁ : 1 < (N : ℝ) := by exact_mod_cast hN
  have hnpos := zero_lt_one.trans hN₁
  have hL := Real.log_pos hN₁
  have hzexp : tailSmallCutoff N = Real.exp (0.06 * Real.log N) := by
    rw [tailSmallCutoff, Real.rpow_def_of_pos hnpos]; congr 1; ring
  have hz : 2 < tailSmallCutoff N := by
    rw [hzexp]
    have := Real.add_one_le_exp (0.06 * Real.log N)
    linarith
  have hv := tail_actual_volume_lower (tailSmallCutoff N) (0.06 * Real.log N) hz hmertens
  rw [← mul_assoc] at hv
  have hy := Real.one_lt_rpow hN₁ (show (0 : ℝ) < 17 / 40 by norm_num)
  have hlam : (4 - 1 / (17 / 40) : ℝ) ≤ 4 - Real.log N / Real.log (tailMiddleCutoff N) := by
    rw [tailMiddleCutoff, Real.log_rpow hnpos]
    field_simp [hL.ne']
    nlinarith
  have hr := paper_weighted_reduction_tail hN heven (tailSmallCutoff N) (tailMiddleCutoff N)
    (4 - 1 / (17 / 40)) hy (by norm_num) hlam hAP
  apply tail_count_of_raw_sieve (tailMiddlePrimes N) (fun q => tailSieveVolume (tailAuxiliary N q))
    (tailScaledWeight N) tailDensity (tailSieveVolume (tailSmallCutoff N)) lower upper
    (4 * tailAPError N * Q₀ * tailSieveLevel N)
    (((N : ℝ) / 2) * ((∑ q ∈ tailMiddlePrimes N, 1 / ((q : ℝ) * ((q : ℝ) - 1))) +
      weightedReductionError (Real.log N)))
    weightedBound _ _ _ hN₁ hlarge hv hraw hweighted _ _ hcertificate hr
  · have h := tail_ap_cost_at_left hlarge hQ₀ hv
    rw [Real.exp_log hnpos, Real.exp_half, Real.exp_log hnpos] at h
    have hD : tailSieveLevel N = Real.exp (0.47 * Real.log N) := by
      rw [tailSieveLevel, Real.rpow_def_of_pos hnpos]; congr 1; ring
    simpa only [tailAPError, hD] using h
  · rw [mul_div_mul_left _ _ (show (N : ℝ) / 2 ≠ 0 by positivity)]
    have hsq := tail_reciprocal_pair_sum (tailMiddlePrimes N) (tailSmallCutoff N)
      ((by norm_num : (1 : ℝ) < 2).trans hz) (fun q hq => (tail_middle_membership.mp hq).2.2.1)
    rw [hzexp] at hsq
    exact (div_le_div_of_nonneg_right
      (by linarith : (∑ q ∈ tailMiddlePrimes N, 1 / ((q : ℝ) * ((q : ℝ) - 1))) +
        weightedReductionError (Real.log N) ≤ weightedReductionError (Real.log N) +
          1 / (Real.exp (0.06 * Real.log N) - 1)) (tailSieveVolume_pos _).le).trans
      (tail_edge_cost_at_left hlarge hv)

end OnePlusThree

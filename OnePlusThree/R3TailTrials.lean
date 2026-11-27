import OnePlusThree.R3TailPrimeWeight
import OnePlusThree.R3Weighted

open scoped BigOperators Interval
namespace OnePlusThree

noncomputable abbrev r3TailTrial (L : ℝ) (q : ℕ) : ℝ :=
  max (Real.log 41) (min (0.06*L) ((0.49*L-Real.log q)/(51/8)))

noncomputable abbrev r3TailPrimes (L : ℝ) : Finset ℕ :=
  oddSievePrimesBelow (Real.exp (0.43*L)) \ oddSievePrimesBelow (Real.exp (0.06*L))

theorem r3_tail_prime_mem {L : ℝ} : r3TailPrimes L ⊆ r3PrimeBin (0.06*L) (0.43*L) := by
  intro p hp
  obtain ⟨hr,hn⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hR,hprime,hodd⟩ := mem_oddSievePrimesBelow.mp hr
  exact mem_r3PrimeBin.mpr ⟨hprime,le_of_not_gt (fun hL => hn
    (mem_oddSievePrimesBelow.mpr ⟨hL,hprime,hodd⟩)),hR.le⟩

theorem r3_tail_trial_range {L : ℝ} (hL : 200 ≤ L) (q : ℕ) :
    Real.log 41 ≤ r3TailTrial L q ∧ r3TailTrial L q ≤ 0.06*L := by
  have ht : Real.log (41:ℝ) < 12 := by r3_decimal
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem r3_tail_short_primes {L : ℝ} (hL : 200 ≤ L) :
    (r3TailPrimes L).filter (fun q => r3TailTrial L q < 6) ⊆ r3PrimeBin (239/800*L) (0.43*L) := by
  intro q hq
  obtain ⟨hmem,hshort⟩ := Finset.mem_filter.mp hq
  obtain ⟨hp,hA,hB⟩ := mem_r3PrimeBin.mp (r3_tail_prime_mem hmem)
  have hmin := (le_max_right _ _).trans_lt hshort
  rcases min_lt_iff.mp hmin with a | a
  · linarith
  · exact mem_r3PrimeBin.mpr ⟨hp,(Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hA)).mp
      (by linarith),hB⟩

theorem r3_tail_trial_log_ratio {L : ℝ} (hL : 200 ≤ L) {q : ℕ} (hq : q ∈ r3TailPrimes L) :
    (1-Real.log q/(0.43*L))*(0.06*L/r3TailTrial L q) ≤ r3RichertKernel (Real.log q/L) := by
  have hLp : 0 < L := by linarith
  obtain ⟨_,hA,hB⟩ := mem_r3PrimeBin.mp (r3_tail_prime_mem hq)
  have hb := (Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le hA)).mpr hB
  have hqL : Real.log q/L ≤ 0.43 := (div_le_iff₀ hLp).mpr hb
  have hden : 0 < (0.49*L-Real.log q)/(51/8) := by linarith
  have hsp := (Real.log_pos (by norm_num : (1:ℝ)<41)).trans_le (r3_tail_trial_range hL q).1
  unfold r3RichertKernel
  rw [show Real.log q/(0.43*L) = Real.log q/L/0.43 by ring]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ((div_le_one (by norm_num)).mpr hqL))
  by_cases hz : 0.06*L ≤ (0.49*L-Real.log q)/(51/8)
  · apply le_trans _ (le_max_left _ _)
    exact (div_le_one hsp).mpr (by simp only [r3TailTrial,min_eq_left hz]; exact le_max_right _ _)
  · apply le_trans _ (le_max_right _ _)
    have hs : (0.49*L-Real.log q)/(51/8) ≤ r3TailTrial L q := by
      simp only [r3TailTrial,min_eq_right (le_of_not_ge hz)]; exact le_max_right _ _
    apply (div_le_div_of_nonneg_left (by positivity) hden hs).trans_eq
    field_simp [hLp.ne', show 0.49-Real.log q/L ≠ 0 by linarith,
      show 0.49*L-Real.log q ≠ 0 by linarith]
    ring

theorem r3_tail_nonfloor_modulus {L : ℝ} {q : ℕ} (hq : q ∈ r3TailPrimes L)
    (hs : Real.log 41 < r3TailTrial L q) :
    (q:ℝ)*Real.exp (r3TailTrial L q*(51/8)) ≤ Real.exp (0.49*L) := by
  have hmin := lt_max_iff.mp hs
  have h := hmin.resolve_left (lt_irrefl _)
  have htrial : r3TailTrial L q ≤ (0.49*L-Real.log q)/(51/8) := by
    rw [r3TailTrial,max_eq_right h.le]
    exact min_le_right _ _
  have hp := (mem_r3PrimeBin.mp (r3_tail_prime_mem hq)).1
  rw [← Real.exp_log (by exact_mod_cast hp.pos : (0:ℝ)<q),← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem r3_tail_reciprocal_weight (input : R3TailPrimeMass) {L : ℝ} (hL : 200 ≤ L) :
    (∑ q ∈ r3TailPrimes L, (1-Real.log q/(0.43*L))/(q:ℝ)) < 1.12 := by
  have hLp : 0 < L := by linarith
  have hanti : AntitoneOn (fun x : ℝ => 1-x/0.43) (Set.Icc 0.06 0.43) :=
    fun _ _ _ _ h => sub_le_sub_left (div_le_div_of_nonneg_right h (by norm_num)) _
  have h := r3_tail_weighted_by_integral input hL (le_refl (0.06:ℝ)) (by norm_num) _
    r3_tail_prime_mem (fun x => 1-x/0.43) (by fun_prop) hanti
    (fun _ hx => sub_nonneg.mpr ((div_le_one (by norm_num)).mpr hx.2)) (by norm_num)
  have eint : (∫ x in (0.06:ℝ)..0.43, (1-x/0.43)/x) =
      Real.log (0.43/0.06)-1+0.06/0.43 := by
    have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume 0.06 0.43 :=
      ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (continuousOn_inv₀.mono
        (fun x hx => by change x ≠ 0; linarith [hx.1]))
    calc
      _ = ∫ x in (0.06:ℝ)..0.43, x⁻¹-1/0.43 := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (by norm_num)] at hx
        have hx' : x≠0 := by linarith [hx.1]
        field_simp [hx']
      _ = _ := by
        rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
          integral_inv (by rw [Set.uIcc_of_le (by norm_num)]; norm_num),
          intervalIntegral.integral_const,smul_eq_mul]
        ring
  rw [eint] at h
  have hm : (∑ q ∈ r3TailPrimes L, (1-Real.log q/(0.43*L))/(q:ℝ)) ≤
      ∑ q ∈ r3TailPrimes L, (1-Real.log q/L/0.43)*r3TailDensity q := by
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hp,hA,hB⟩ := mem_r3PrimeBin.mp (r3_tail_prime_mem hq)
    have hpos := (Real.exp_pos _).trans_le hA
    have hq2 : (1:ℝ) < q := by exact_mod_cast hp.one_lt
    have hW := (div_le_one (show 0 < 0.43*L by positivity)).mpr
      ((Real.log_le_iff_le_exp hpos).mpr hB)
    rw [show Real.log q/L/0.43 = Real.log q/(0.43*L) by ring, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by linarith) (by linarith))
      (sub_nonneg.mpr hW)
  linarith only [hm,h,r3_reciprocal_integral_numeric]

end OnePlusThree

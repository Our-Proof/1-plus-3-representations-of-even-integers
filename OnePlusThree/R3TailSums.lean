import OnePlusThree.R3TailTrials
import OnePlusThree.R3TailSupportSizes

open scoped BigOperators
namespace OnePlusThree

noncomputable abbrev r3TailWeight (L : ℝ) (q : ℕ) := 1-Real.log q/(0.43*L)
noncomputable abbrev r3TailUnitCost (L : ℝ) := 4*0.06*L^2*Real.exp (-(L/2))

theorem r3_tail_weight_nonneg {L : ℝ} (hL : 200 ≤ L) {q : ℕ} (hq : q ∈ r3TailPrimes L) :
    0 ≤ r3TailWeight L q := by
  obtain ⟨_,hA,hB⟩ := mem_r3PrimeBin.mp (r3_tail_prime_mem hq)
  exact sub_nonneg.mpr ((div_le_one (show 0 < 0.43*L by linarith)).mpr
    ((Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le hA)).mpr hB))

theorem r3_tail_main_weighted (input : R3TailPrimeMass) {L : ℝ} (hL : 200 ≤ L) (coef : ℕ → ℝ)
    (hcoef : ∀ q ∈ r3TailPrimes L, coef q ≤ (if r3TailTrial L q < 6 then 1.13 else 1.105) *
      (0.06*L/r3TailTrial L q)) :
    (43/72) * (∑ q ∈ r3TailPrimes L, r3TailWeight L q * r3TailDensity q * coef q) < 0.899 := by
  let K (q : ℕ) := r3RichertKernel (Real.log q/L)*r3TailDensity q
  have hterm (q : ℕ) (hq : q ∈ r3TailPrimes L) :
      r3TailWeight L q * r3TailDensity q * coef q ≤
        1.105*K q + (if r3TailTrial L q < 6 then 0.025*K q else 0) := by
    have h := hcoef q hq
    have hp : (1:ℝ) < q := by exact_mod_cast (mem_r3PrimeBin.mp (r3_tail_prime_mem hq)).1.one_lt
    have hg : 0 ≤ r3TailDensity q := one_div_nonneg.mpr (by linarith)
    have hw := r3_tail_weight_nonneg hL hq
    have hc := mul_le_mul_of_nonneg_left h (mul_nonneg hw hg)
    have hK := mul_le_mul_of_nonneg_right (r3_tail_trial_log_ratio hL hq) hg
    change r3TailWeight L q * (0.06*L/r3TailTrial L q) * r3TailDensity q ≤ K q at hK
    by_cases hs : r3TailTrial L q < 6 <;> simp only [hs,if_true,if_false,add_zero] at hc ⊢ <;> linarith only [hc,hK]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,← Finset.mul_sum] at hsum
  have hsub := r3_tail_richert_subtraction input hL _ _ r3_tail_prime_mem (r3_tail_short_primes hL)
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_lt hsub

theorem r3_tail_actual_lower_cost {L : ℝ} (hL : 200 ≤ L) :
    r3TailUnitCost L * (r3LowerCount (0.06*L):ℝ) < 0.00001 := by
  have hs : 12 ≤ 0.06*L := by linarith
  have h := mul_le_mul_of_nonneg_left (r3_lower_large_support hs)
    (by unfold r3TailUnitCost; positivity : 0 ≤ r3TailUnitCost L)
  apply h.trans_lt
  convert r3_tail_lower_support_cost hL using 1
  unfold r3TailUnitCost
  rw [show -(2*(0.06*L)/3) = -(0.04*L) by ring]
  rw [show -(0.0575*L) = -(L/2)+(0.06*L)*(51/8+1) by ring,Real.exp_add]
  ring

theorem r3_tail_actual_nonfloor_cost (input : R3TailPrimeMass) {L : ℝ} (hL : 200 ≤ L) :
    (43/72)*r3TailUnitCost L *
      (∑ q ∈ (r3TailPrimes L).filter (fun q => Real.log 41 < r3TailTrial L q),
        r3TailWeight L q*(r3UpperCount (r3TailTrial L q):ℝ)) < 0.009 := by
  let s := (r3TailPrimes L).filter (fun q => Real.log 41 < r3TailTrial L q)
  have hmass : (∑ q ∈ s, r3TailWeight L q/(q:ℝ)) ≤ 1.12 := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans
      (r3_tail_reciprocal_weight input hL).le
    exact fun q hq _ => div_nonneg (r3_tail_weight_nonneg hL hq) (Nat.cast_nonneg _)
  have hsum : (∑ q ∈ s, r3TailWeight L q*(r3UpperCount (r3TailTrial L q):ℝ)) ≤
      (0.00001*Real.exp (0.49*L))*∑ q ∈ s, r3TailWeight L q/(q:ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hq,hv⟩ := Finset.mem_filter.mp hq
    have hp : 0 < (q:ℝ) := by exact_mod_cast (mem_r3PrimeBin.mp (r3_tail_prime_mem hq)).1.pos
    have hP := r3_tail_nonfloor_modulus hq hv
    have hsave := r3_upper_support hv
    have hm := mul_le_mul_of_nonneg_left hsave.le hp.le
    have hdiv : (r3UpperCount (r3TailTrial L q):ℝ) ≤ 0.00001*Real.exp (0.49*L)/q :=
      (le_div_iff₀ hp).mpr (by linarith only [hm,hP])
    convert mul_le_mul_of_nonneg_left hdiv (r3_tail_weight_nonneg hL hq) using 1 <;> ring
  have hm := hsum.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  apply (mul_le_mul_of_nonneg_left hm (by unfold r3TailUnitCost; positivity :
    (0:ℝ) ≤ (43/72)*r3TailUnitCost L)).trans_lt
  convert r3_tail_upper_support_cost hL using 1
  unfold r3TailUnitCost
  rw [show -(0.01*L) = -(L/2)+0.49*L by ring,Real.exp_add]
  ring

theorem r3_tail_actual_floor_cost {L : ℝ} (hL : 200 ≤ L)
    (hcount : (∑ q ∈ r3TailPrimes L, r3TailWeight L q) ≤ 5*Real.exp (0.43*L)/(0.43*L)^2) :
    (43/72)*r3TailUnitCost L *
      (∑ q ∈ (r3TailPrimes L).filter (fun q => ¬Real.log 41 < r3TailTrial L q),
        r3TailWeight L q*(r3UpperCount (r3TailTrial L q):ℝ)) < 0.007 := by
  let s := (r3TailPrimes L).filter (fun q => ¬Real.log 41 < r3TailTrial L q)
  have hsum : (∑ q ∈ s, r3TailWeight L q*(r3UpperCount (r3TailTrial L q):ℝ)) =
      (∑ q ∈ s, r3TailWeight L q)*2^11 := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    have ht := le_of_not_gt (Finset.mem_filter.mp hq).2
    rw [le_antisymm ht (r3_tail_trial_range hL q).1,r3_upper_floor_support]
    norm_num
  have hmass : (∑ q ∈ s, r3TailWeight L q) ≤ 5*Real.exp (0.43*L)/(0.43*L)^2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun q hq _ => r3_tail_weight_nonneg hL hq)).trans hcount
  change (43/72)*r3TailUnitCost L * (∑ q ∈ s, _) < _
  rw [hsum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmass (by norm_num : (0:ℝ)≤2^11))
    (by unfold r3TailUnitCost; positivity : (0:ℝ)≤(43/72)*r3TailUnitCost L)).trans_lt
  convert r3_tail_floor_support_cost hL using 1
  unfold r3TailUnitCost
  rw [show -(0.07*L) = -(L/2)+0.43*L by ring,Real.exp_add]
  field_simp [show L≠0 by linarith] <;> ring

end OnePlusThree

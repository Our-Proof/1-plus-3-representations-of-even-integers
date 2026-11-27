import OnePlusThree.R3BlockCombine
import OnePlusThree.R3BlockMass
import OnePlusThree.R3BlockTail
import OnePlusThree.R3SieveFamilies

open scoped BigOperators
namespace OnePlusThree

noncomputable abbrev r3BlockDeficits (s : ℝ) (j : ℕ) : ℝ×ℝ :=
  (r3UpperDeficit (r3GeometricBlock s j) r3BlockDensity (2+j/2),
   r3LowerDeficit (r3GeometricBlock s j) r3BlockDensity (2+j/2))

noncomputable abbrev r3BlockTailList (s : ℝ) : List (ℝ×ℝ) :=
  (List.range ⌈s⌉₊).map fun j => r3BlockDeficits s (j+2)

private theorem r3_list_range_two (n : ℕ) :
    List.range (n+2) = 0::1::(List.range n).map (·+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+2=(n+2)+1 by omega,List.range_succ,ih,List.range_succ]
    simp

theorem r3_block_input_list (s : ℝ) :
    r3DeficitList (r3ChosenBlocks s) r3BlockDensity =
      r3BlockDeficits s 0 :: r3BlockDeficits s 1 :: r3BlockTailList s := by
  simp only [r3DeficitList, r3ChosenBlocks, r3BlockCount, r3_list_range_two, List.map_cons,
    List.map_map, Function.comp_def, r3BlockTailList, r3BlockDeficits]
  simp

private theorem r3_list_sum_range (f : ℕ → ℝ) (K : ℕ) :
    ((List.range K).map f).sum = ∑ j ∈ Finset.range K, f j := by
  induction K with
  | zero => simp
  | succ K ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem r3_block_data_nonneg (s : ℝ) (j : ℕ) :
    0 ≤ (r3BlockDeficits s j).1 ∧ 0 ≤ (r3BlockDeficits s j).2 :=
  r3_block_actual_nonneg _ _ _ fun p hp =>
    ⟨(r3_block_weights s j p hp).1, ((r3_block_weights s j p hp).2.trans_lt (by norm_num))⟩

theorem r3_block_list_nonneg (s : ℝ) :
    ∀ b ∈ r3BlockDeficits s 0::r3BlockDeficits s 1::r3BlockTailList s, 0 ≤ b.1 ∧ 0 ≤ b.2 := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact r3_block_data_nonneg s 0
  rcases List.mem_cons.mp hb with rfl | hb
  · exact r3_block_data_nonneg s 1
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  exact r3_block_data_nonneg s _

private theorem r3_block_tail_data_bounds (input : R3BlockPrimeInput) (s : ℝ) :
    ((r3BlockTailList s).map Prod.fst).sum < 0.005 ∧ ((r3BlockTailList s).map Prod.snd).sum < 0.00071 := by
  have bounds (j : ℕ) :
      (r3BlockDeficits s (j+2)).1 ≤ r3FactorialBlockTerm 1.193 0.295 7 (j/2) ∧
      (r3BlockDeficits s (j+2)).2 ≤ r3FactorialBlockTerm 1.193 0.295 8 (j/2) := by
    have est := r3_block_general_estimates input s (j+2)
    have h := r3_block_factorials_actual _ _ ((j+2)/2) (r3_block_weights s (j+2))
      (by norm_num) (by norm_num) est.1.le (by norm_num) est.2.le
    simpa only [r3BlockDeficits, r3FactorialBlockTerm,
      show (j+2)/2+2=2+(j+2)/2 by omega, show 2*((j+2)/2)+5=7+2*(j/2) by omega,
      show 2*((j+2)/2)+6=8+2*(j/2) by omega] using h
  simp only [r3BlockTailList, List.map_map, r3_list_sum_range, Function.comp_apply]
  have h := r3_block_tail_constants ⌈s⌉₊
  exact ⟨(Finset.sum_le_sum (fun j _ => (bounds j).1)).trans_lt h.1,
    (Finset.sum_le_sum (fun j _ => (bounds j).2)).trans_lt h.2⟩

theorem r3_block_data_empty {s : ℝ} {j : ℕ} (hr : r3BlockRight s j ≤ Real.log 41) :
    r3BlockDeficits s j = (0,0) := by
  simp [r3BlockDeficits, r3GeometricBlock_empty hr, r3UpperDeficit, r3LowerDeficit, r3SieveVolume]

theorem r3_block_tail_empty {s : ℝ} (hs : 0 ≤ s) (h25 : s ≤ 25) :
    ((r3BlockTailList s).map Prod.fst).sum = 0 ∧ ((r3BlockTailList s).map Prod.snd).sum = 0 := by
  have ht : (3.7:ℝ) ≤ Real.log 41 := by r3_decimal
  have he (j : ℕ) : r3BlockDeficits s (j+2) = (0,0) := by
    apply r3_block_data_empty
    apply (r3BlockRight_antitone hs (show 2 ≤ j+2 by omega)).trans
    change s / (3:ℝ)^2 ≤ Real.log 41
    linarith
  simp only [r3BlockTailList, List.map_map, r3_list_sum_range, Function.comp_apply, he, Finset.sum_const_zero,
    and_self]

theorem r3_block_first_two (input : R3BlockPrimeInput) (s : ℝ) (j : ℕ) (hj : j ≤ 1) :
    (r3BlockDeficits s j).1 < 0.0614 ∧ (r3BlockDeficits s j).2 < 0.0127 := by
  have est := r3_block_general_estimates input s j
  simpa only [r3BlockDeficits, show j/2=0 by omega, Nat.add_zero] using
    r3_block_degree_four_actual _ _ (r3_block_weights s j) est.1.le est.2.le

private theorem r3_block_second (input : R3BlockPrimeInput) {s : ℝ} (hs : s ≤ 25) :
    (r3BlockDeficits s 1).1 < 0.020 ∧ (r3BlockDeficits s 1).2 < 0.003 := by
  have hright : r3BlockRight s 1 ≤ (25:ℝ)/3 := by
    simp only [r3BlockRight, pow_one]
    linarith
  have est := r3_block_short_estimates input 1 hright (by norm_num)
    (by convert r3_block_endpoint_second.1 using 1 <;> norm_num)
    (by convert r3_block_endpoint_second.2 using 1 <;> norm_num)
    (by norm_num) (by norm_num)
  have pol := r3_block_degree_four_polynomial _ _ (by norm_num) (by norm_num) (r3_block_weights s 1)
  exact r3_block_second_short (r3_block_H_nonneg s 1) est.1.le est.2.le pol.1 pol.2

private theorem r3_block_first_large_actual (input : R3BlockPrimeInput) {s : ℝ} (hs : 25 ≤ s) :
    (r3BlockDeficits s 0).1 < 0.0356 ∧ (r3BlockDeficits s 0).2 < 0.0068 := by
  have est := r3_block_large_first_estimates input hs
  have pol := r3_block_degree_four_polynomial _ _ (by norm_num) (by norm_num) est.2.2
  exact r3_block_first_large (r3_block_H_nonneg s 0) est.1.le est.2.1.le pol.1 pol.2

theorem r3_block_short_main (input : R3BlockPrimeInput) {s : ℝ} (hs : 0 ≤ s) (h25 : s ≤ 25) :
    r3RelativeUpper (r3DeficitList (r3ChosenBlocks s) r3BlockDensity) ≤ (1+0.0614)*(1+0.020) ∧
    0.98 < r3RelativeLower (r3DeficitList (r3ChosenBlocks s) r3BlockDensity) := by
  have h₀ := r3_block_first_two input s 0 (by decide)
  have h₁ := r3_block_second input h25
  have ht := r3_block_tail_empty hs h25
  have h := r3_block_relative_enclosure _ (r3_block_list_nonneg s) h₀.1.le h₁.1.le
    h₀.2.le h₁.2.le ht.1.le ht.2.le
  rw [r3_block_input_list]
  simp only [Real.exp_zero, mul_one, add_zero, mul_zero, zero_pow (by decide : 2≠0), zero_div] at h
  exact ⟨h.1, r3_block_main_short_numbers.2.trans_le h.2⟩

theorem r3_block_large_main (input : R3BlockPrimeInput) {s : ℝ} (hs : 25 ≤ s) :
    r3RelativeUpper (r3DeficitList (r3ChosenBlocks s) r3BlockDensity) ≤
      (1+0.0356)*(1+0.0614)*Real.exp 0.005 ∧
    0.974 < r3RelativeLower (r3DeficitList (r3ChosenBlocks s) r3BlockDensity) := by
  have h₀ := r3_block_first_large_actual input hs
  have h₁ := r3_block_first_two input s 1 le_rfl
  have ht := r3_block_tail_data_bounds input s
  have h := r3_block_relative_enclosure _ (r3_block_list_nonneg s) h₀.1.le h₁.1.le
    h₀.2.le h₁.2.le ht.1.le ht.2.le
  rw [r3_block_input_list]
  exact ⟨h.1, r3_block_main_large_numbers.2.trans_le h.2⟩

theorem r3_lower_block_main_gt_0974 (input : R3BlockPrimeInput) {s : ℝ} (hs : 12 ≤ s) :
    0.974 < r3RelativeLower (r3DeficitList (r3ChosenBlocks s) r3BlockDensity) := by
  rcases le_total 25 s with h | h
  · exact (r3_block_large_main input h).2
  · exact (by norm_num : (0.974:ℝ)<0.98).trans (r3_block_short_main input (by linarith) h).2

/-- Only the first block can contribute below logarithmic cutoff 10. -/
theorem r3_block_single_upper {s : ℝ} (hs : 0 ≤ s) (h10 : s ≤ 10) :
    r3RelativeUpper (r3DeficitList (r3ChosenBlocks s) r3BlockDensity) = 1+(r3BlockDeficits s 0).1 := by
  have h41 : (3.7:ℝ) ≤ Real.log 41 := by r3_decimal
  have he : r3BlockRight s 1 ≤ Real.log 41 := by
    simp only [r3BlockRight,pow_one]
    linarith
  have ht := r3_block_tail_empty hs (by linarith)
  have hn (b : ℝ×ℝ) (hb : b ∈ r3BlockTailList s) : 0 ≤ b.1 :=
    (r3_block_list_nonneg s b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))).1
  have htU := r3_block_relative_upper_exp (r3BlockTailList s) hn
  rw [ht.1,Real.exp_zero] at htU
  have heq := le_antisymm htU (r3Upper_relative_bounds _ hn).1
  rw [r3_block_input_list,r3_block_data_empty he]
  simp only [r3RelativeUpper, heq, add_zero, mul_one]

private theorem r3_block_first_at_six (input : R3BlockPrimeInput) {s : ℝ} (hs : s ≤ 6) :
    (r3BlockDeficits s 0).1 < 0.002 := by
  have hi := r3_block_short_estimates input 0 (by simpa [r3BlockRight] using hs)
    (by norm_num) r3_block_endpoint_six.1 r3_block_endpoint_six.2 (by norm_num) (by norm_num)
  have hd := r3_block_degree_four_polynomial _ _ (by norm_num) (by norm_num) (r3_block_weights s 0)
  exact r3_block_first_below_six (r3_block_H_nonneg s 0) hi.1.le hi.2.le hd.1

private theorem r3_block_first_at_eight (input : R3BlockPrimeInput) {s : ℝ} (hs : s ≤ 8) :
    (r3BlockDeficits s 0).1 < 0.015 := by
  have hi := r3_block_short_estimates input 0 (by simpa [r3BlockRight] using hs)
    (by norm_num) r3_block_endpoint_eight.1 r3_block_endpoint_eight.2 (by norm_num) (by norm_num)
  have hd := r3_block_degree_four_polynomial _ _ (by norm_num) (by norm_num) (r3_block_weights s 0)
  exact r3_block_first_below_eight (r3_block_H_nonneg s 0) hi.1.le hi.2.le hd.1

noncomputable abbrev r3BlockExcess (s b : ℝ) : ℝ :=
  Real.exp (r3PrimeEta s b + 2/(Real.exp s-2))

private theorem r3_block_excess_mono {t s b : ℝ} (ht : 3 ≤ t) (hs : t ≤ s) (hb : s ≤ b) :
    r3BlockExcess s b ≤ r3BlockExcess t t := by
  have ht0 : 0 < t := by linarith
  exact Real.exp_le_exp.mpr (add_le_add (r3_block_eta_antitone ht0 ht0 hs (hs.trans hb))
    (div_le_div_of_nonneg_left (by norm_num) (by linarith [Real.add_one_le_exp t])
      (sub_le_sub_right (Real.exp_le_exp.mpr hs) 2)))

private theorem r3_block_upper_ratio {s b g k C : ℝ} (hs : 0 < s) (hb : 0 < b)
    (cover : tailSieveVolume (Real.exp s) / tailSieveVolume (Real.exp b) ≤ r3PrimeVolumeBound s b)
    (hg0 : 0 ≤ g) (hg : r3RelativeUpper (r3DeficitList (r3ChosenBlocks s) r3BlockDensity) ≤ g)
    (hk : r3BlockExcess s b ≤ k) (hc : g*k < C) :
    r3RelativeUpper (r3DeficitList (r3ChosenBlocks s) r3BlockDensity) *
      (tailSieveVolume (Real.exp s) / tailSieveVolume (Real.exp b)) < C*(b/s) := by
  have hbs := div_pos hb hs
  have V := div_nonneg (tailSieveVolume_pos (Real.exp s)).le (tailSieveVolume_pos (Real.exp b)).le
  have cover' := cover.trans (mul_le_mul_of_nonneg_left hk hbs.le)
  have le := mul_le_mul hg cover' V hg0
  exact le.trans_lt (by simpa only [mul_left_comm, mul_comm, mul_assoc] using
    mul_lt_mul_of_pos_right hc hbs)

theorem r3_upper_block_main_with_volume_ratio (input : R3BlockPrimeInput) {s b : ℝ}
    (hs : Real.log 41 ≤ s) (h12 : 12 ≤ b) (hb : s ≤ b)
    (cover : tailSieveVolume (Real.exp s) / tailSieveVolume (Real.exp b) ≤ r3PrimeVolumeBound s b) :
    r3RelativeUpper (r3DeficitList (r3ChosenBlocks s) r3BlockDensity) *
      (tailSieveVolume (Real.exp s) / tailSieveVolume (Real.exp b)) <
      (if s < 6 then 1.13 else 1.105)*(b/s) := by
  have h41 : (3.7:ℝ) ≤ Real.log 41 := by r3_decimal
  have hs0 := (by norm_num : (0:ℝ)<3.7).trans_le (h41.trans hs)
  have hb0 := hs0.trans_le hb
  by_cases h6 : s < 6
  · rw [if_pos h6]
    have hprime : 41 ≤ Real.exp s := (Real.log_le_iff_le_exp (by norm_num)).mp hs
    have hsum := r3_block_eta_antitone (by norm_num) (by norm_num) (h41.trans hs) h12
    have hex : r3BlockExcess s b ≤ Real.exp (r3PrimeEta 3.7 12+2/39) := by
      exact Real.exp_le_exp.mpr (add_le_add hsum
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)))
    refine r3_block_upper_ratio hs0 hb0 cover (g := 1.002) (by norm_num) ?_ hex ?_
    · rw [r3_block_single_upper hs0.le (by linarith)]
      linarith [r3_block_first_at_six input h6.le]
    · unfold r3PrimeEta
      r3_decimal <;> ring
  rw [if_neg h6]
  rcases le_total s 8 with h8 | h8
  · refine r3_block_upper_ratio hs0 hb0 cover (g := 1.015) (by norm_num) ?_
      (r3_block_excess_mono (t := 6) (by norm_num) (le_of_not_gt h6) hb) ?_
    · rw [r3_block_single_upper hs0.le (by linarith)]
      linarith [r3_block_first_at_eight input h8]
    · unfold r3BlockExcess r3PrimeEta
      r3_decimal <;> ring
  rcases le_total s 10 with h10 | h10
  · refine r3_block_upper_ratio hs0 hb0 cover (g := 1.0614) (by norm_num) ?_
      (r3_block_excess_mono (t := 8) (by norm_num) h8 hb) ?_
    · rw [r3_block_single_upper hs0.le h10]
      linarith [(r3_block_first_two input s 0 (by decide)).1]
    · unfold r3BlockExcess r3PrimeEta
      r3_decimal <;> ring
  rcases le_total s 25 with h25 | h25
  · apply r3_block_upper_ratio hs0 hb0 cover (by norm_num) (r3_block_short_main input hs0.le h25).1
      (r3_block_excess_mono (t := 10) (by norm_num) h10 hb)
    unfold r3BlockExcess r3PrimeEta
    r3_decimal <;> ring
  · apply r3_block_upper_ratio hs0 hb0 cover (by positivity) (r3_block_large_main input h25).1
      (r3_block_excess_mono (t := 25) (by norm_num) h25 hb)
    unfold r3BlockExcess r3PrimeEta
    r3_decimal <;> ring

end OnePlusThree

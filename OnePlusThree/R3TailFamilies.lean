import OnePlusThree.R3SieveFamilies
import OnePlusThree.R3SieveGeometry
import OnePlusThree.R3TailSupport

open scoped BigOperators
namespace OnePlusThree

theorem r3_tail_next_layer (ps : List ℕ) (m : ℕ) :
    ps.length.choose (m+1) ≤ ps.length*(r3CutTerms ps m).length := by
  rw [r3CutTerms_length]
  have h := Nat.choose_succ_right_eq ps.length m
  have hm : ps.length.choose m ≤ ∑ j ∈ Finset.range (m+1), ps.length.choose j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  calc
    _ ≤ ps.length.choose (m+1) * (m+1) := Nat.le_mul_of_pos_right _ (by omega)
    _ = _ := h
    _ ≤ _ := by rw [mul_comm ps.length]; exact Nat.mul_le_mul hm (Nat.sub_le _ _)

theorem r3_tail_cut_count_power (ps : List ℕ) (m : ℕ) :
    (r3CutTerms ps m).length ≤ (ps.length+1)^m := by
  induction m with
  | zero => simp [r3CutTerms]
  | succ m ih =>
    simp only [r3CutTerms, List.length_append, r3LayerTerms_length, pow_succ]
    calc
      _ ≤ (r3CutTerms ps m).length + ps.length*(r3CutTerms ps m).length :=
        Nat.add_le_add_left (r3_tail_next_layer ps m) _
      _ = (r3CutTerms ps m).length * (ps.length+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

/-- Mark an extra prime, or use one empty tag if every block is at its upper order. -/
theorem r3_tail_lower_tags (small : List ℕ) (bs : List (List ℕ × ℕ)) :
    (r3LowerFamily small bs).length ≤
      (1+(bs.map (fun b => b.1.length)).sum)*(r3UpperFamily small bs).length := by
  induction bs with
  | nil => simp [r3LowerFamily,r3UpperFamily]
  | cons b bs ih =>
    rcases b with ⟨ps,t⟩
    rw [r3LowerFamily_length_cons]
    simp only [List.map_cons, List.sum_cons, r3UpperFamily, r3FamilyProduct_length]
    have h₁ := Nat.mul_le_mul_left (r3CutTerms ps (2*t)).length ih
    have h₂ := Nat.mul_le_mul_right (r3UpperFamily small bs).length (r3_tail_next_layer ps (2*t))
    exact (Nat.add_le_add h₁ h₂).trans_eq (by ring)

noncomputable abbrev r3BlockSupportFactor (s : ℝ) (j : ℕ) :=
  (r3CutTerms ((r3GeometricBlock s j).sort (· ≥ ·)) (2*(2+j/2))).length

theorem r3_exact_small_length {s : ℝ} (hs : Real.log 41 ≤ s) : (r3ExactSmall s).length = 11 := by
  have hmin : (41:ℝ) ≤ Real.exp s := (Real.log_le_iff_le_exp (by norm_num)).mp hs
  have e : oddPrimesBefore (41:ℝ) = (Finset.range 41).filter (fun n => n.Prime ∧ 3 ≤ n) := by
    ext n
    simp only [mem_oddPrimesBefore, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h,hp,h3⟩
      exact ⟨by exact_mod_cast h,hp,h3⟩
    · rintro ⟨h,hp,h3⟩
      exact ⟨by exact_mod_cast h,hp,h3⟩
  simp only [r3ExactSmall, min_eq_right hmin, Finset.length_sort, e]
  decide

theorem r3_block_factor_empty {s : ℝ} {j : ℕ} (h : r3BlockRight s j ≤ Real.log 41) :
    r3BlockSupportFactor s j = 1 := by
  simp [r3BlockSupportFactor,r3GeometricBlock_empty h,r3CutTerms_length]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    exact Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb)
  · simp

theorem r3_block_factor_four {s : ℝ} {j : ℕ} (hj : j < 2)
    (h : Real.log 41 ≤ r3BlockRight s j) :
    (r3BlockSupportFactor s j:ℝ) ≤ (Real.exp (r3BlockRight s j)-23)^4/(24*3^4) := by
  have he := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<41)).mp h
  have key := r3_four_block_count (r3GeometricBlock s j) he (fun p hp =>
    ⟨(mem_r3GeometricBlock.mp hp).1,r3GeometricBlock_prime_bound hp,(mem_r3GeometricBlock.mp hp).2.2.2.le⟩)
  simpa [r3BlockSupportFactor, r3CutTerms_length, show j/2=0 by omega] using key

theorem r3_block_exp_degree (s : ℝ) (j : ℕ) :
    (Real.exp (r3BlockRight s j))^(2*(2+j/2)) =
      Real.exp (s*(r3BlockDegree j/3^j)) := by
  rw [← Real.exp_nat_mul]
  congr 1
  unfold r3BlockDegree r3BlockRight
  push_cast
  ring

theorem r3_block_factor_power {s : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    (r3BlockSupportFactor s j:ℝ) ≤ Real.exp (s*(r3BlockDegree j/3^j)) := by
  rw [← r3_block_exp_degree]
  by_cases h : r3BlockRight s j ≤ Real.log 41
  · rw [r3_block_factor_empty h, Nat.cast_one]
    exact one_le_pow₀ (Real.one_le_exp (div_nonneg hs (by positivity)))
  have he := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<41)).mp (le_of_not_ge h)
  have k := r3_tail_block_prime_count (r3GeometricBlock s j) he (fun p hp =>
    ⟨(mem_r3GeometricBlock.mp hp).1,r3GeometricBlock_prime_bound hp,(mem_r3GeometricBlock.mp hp).2.2.2.le⟩)
  have c := r3_tail_cut_count_power ((r3GeometricBlock s j).sort (· ≥ ·)) (2*(2+j/2))
  have c' : (r3BlockSupportFactor s j:ℝ) ≤ ((r3GeometricBlock s j).card+1:ℝ)^(2*(2+j/2)) := by
    exact_mod_cast (by simpa using c : r3BlockSupportFactor s j ≤ ((r3GeometricBlock s j).card+1)^(2*(2+j/2)))
  exact c'.trans (pow_le_pow_left₀ (by positivity) (by linarith only [k,he]) _)

end OnePlusThree

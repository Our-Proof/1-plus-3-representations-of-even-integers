import OnePlusThree.R3TailFamilies
import OnePlusThree.R3SieveTrials

open scoped BigOperators
namespace OnePlusThree

noncomputable abbrev r3TailBlock (s : ℝ) (j : ℕ) : List ℕ × ℕ :=
  ((r3GeometricBlock s j).sort (· ≥ ·), 2+j/2)

noncomputable def r3TailBlocksFrom (s : ℝ) (j n : ℕ) :=
  ((List.range n).map (fun k => r3TailBlock s (j+k)))

theorem r3_tail_blocks_cons (s : ℝ) (j n : ℕ) :
    r3TailBlocksFrom s j (n+1) = r3TailBlock s j :: r3TailBlocksFrom s (j+1) n := by
  simp [r3TailBlocksFrom,List.range_succ_eq_map,Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem r3_tail_blocks_chosen (s : ℝ) :
    r3ChosenBlocks s = r3TailBlocksFrom s 0 (r3BlockCount s) := by
  simp [r3ChosenBlocks,r3TailBlocksFrom,r3TailBlock]

private noncomputable def prefixDegrees (j : ℕ) := ∑ i ∈ Finset.range j, r3BlockDegree i/3^i

theorem r3_upper_from_prefix (s : ℝ) (hs : 0 ≤ s) (small : List ℕ) (j n : ℕ) :
    ((r3UpperFamily small (r3TailBlocksFrom s j n)).length:ℝ) ≤
      2^small.length * Real.exp (s*(prefixDegrees (j+n)-prefixDegrees j)) := by
  induction n generalizing j with
  | zero => simp [r3TailBlocksFrom,r3UpperFamily_length]
  | succ n ih =>
    rw [r3_tail_blocks_cons, r3UpperFamily, r3FamilyProduct_length,Nat.cast_mul]
    apply (mul_le_mul (r3_block_factor_power hs j) (ih (j+1)) (by positivity) (Real.exp_pos _).le).trans_eq
    rw [show (j+1+n) = j+(n+1) by omega]
    have hD : prefixDegrees (j+1) = prefixDegrees j+r3BlockDegree j/3^j := Finset.sum_range_succ ..
    rw [hD, mul_left_comm, ← Real.exp_add]
    congr 2
    ring

theorem r3_upper_after (s : ℝ) (hs : 0 ≤ s) (small : List ℕ) (j n : ℕ) :
    ((r3UpperFamily small (r3TailBlocksFrom s j n)).length:ℝ) ≤
      2^small.length * Real.exp (s*(51/8-prefixDegrees j)) := by
  apply (r3_upper_from_prefix s hs small j n).trans
  gcongr
  exact (r3_truncated_block_degrees _).trans (sub_le_self _ (by positivity))

theorem r3_upper_from_empty {s : ℝ} (hs : 0 ≤ s) (small : List ℕ) (j n : ℕ)
    (h : r3BlockRight s j ≤ Real.log 41) :
    (r3UpperFamily small (r3TailBlocksFrom s j n)).length = 2^small.length := by
  induction n generalizing j with
  | zero => simp [r3TailBlocksFrom,r3UpperFamily_length]
  | succ n ih =>
    rw [r3_tail_blocks_cons, r3UpperFamily, r3FamilyProduct_length,ih (j+1)
      ((r3BlockRight_antitone hs (Nat.le_succ j)).trans h)]
    exact congrArg (· * 2^small.length) (r3_block_factor_empty h) |>.trans (one_mul _)

theorem r3_upper_small_support {s : ℝ} (hs : Real.log 41 ≤ s) (ht : s ≤ 3*Real.log 41) :
    (r3UpperCount s:ℝ) < 0.00001*Real.exp (s*(51/8)) := by
  have hs0 := (Real.log_pos (by norm_num : (1:ℝ)<41)).le.trans hs
  have h₁ : r3BlockRight s 1 ≤ Real.log 41 := by simp [r3BlockRight]; linarith
  have hcount : r3BlockCount s = (⌈s⌉₊+1)+1 := rfl
  rw [r3UpperCount,r3_tail_blocks_chosen,hcount,r3_tail_blocks_cons,r3UpperFamily,r3FamilyProduct_length,
    r3_upper_from_empty hs0 _ _ _ h₁, r3_exact_small_length hs, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hfour := r3_block_factor_four (j:=0) (by decide) (by simpa [r3BlockRight] using hs)
  simp only [r3BlockRight,pow_zero,div_one] at hfour
  have hsave := r3_first_block_support_saving ((Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<41)).mp hs)
  rw [← Real.exp_mul] at hsave
  change (r3BlockSupportFactor s 0:ℝ)*2^11 < _
  linarith

theorem r3_upper_floor_support : r3UpperCount (Real.log 41) = 2^11 := by
  rw [r3UpperCount,r3_tail_blocks_chosen,r3_upper_from_empty (Real.log_nonneg (by norm_num)) _ _ _
    (by simp [r3BlockRight]),r3_exact_small_length le_rfl]

private theorem four_exponential {s : ℝ} {j : ℕ} (hj : j < 2) (h : Real.log 41 ≤ r3BlockRight s j) :
    (r3BlockSupportFactor s j:ℝ) ≤ Real.exp (s*(r3BlockDegree j/3^j))/1944 := by
  have hpos := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<41)).mp h
  have hpow := pow_le_pow_left₀ (show 0 ≤ Real.exp (r3BlockRight s j)-23 by linarith)
    (show Real.exp (r3BlockRight s j)-23 ≤ Real.exp (r3BlockRight s j) by linarith) 4
  rw [← r3_block_exp_degree,show 2*(2+j/2) = 4 by omega]
  linarith only [hpow,r3_block_factor_four hj h]

private theorem third_exponential {s : ℝ} (h : 3*Real.log 41 ≤ s) :
    (r3BlockSupportFactor s 2:ℝ) ≤ Real.exp (s*(r3BlockDegree 2/3^2))/64 := by
  rw [← r3_block_exp_degree]
  norm_num only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMul]
  have hlog : 3*Real.log 2 < Real.log 41 := by r3_decimal
  have htwo : (2:ℝ) ≤ Real.exp (r3BlockRight s 2) := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mp
    unfold r3BlockRight
    norm_num
    linarith
  have hbase : ((r3GeometricBlock s 2).card:ℝ)+1 ≤ Real.exp (r3BlockRight s 2)/2 := by
    by_cases ht : r3BlockRight s 2 ≤ Real.log 41
    · rw [r3GeometricBlock_empty ht,Finset.card_empty,Nat.cast_zero]
      linarith
    · have he := (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<41)).mp (le_of_not_ge ht)
      have k := r3_tail_block_prime_count (r3GeometricBlock s 2) he (fun p hp =>
        ⟨(mem_r3GeometricBlock.mp hp).1,r3GeometricBlock_prime_bound hp,(mem_r3GeometricBlock.mp hp).2.2.2.le⟩)
      linarith
  have c := r3_tail_cut_count_power ((r3GeometricBlock s 2).sort (· ≥ ·)) 6
  have cc : (r3BlockSupportFactor s 2:ℝ) ≤ ((r3GeometricBlock s 2).card+1:ℝ)^6 := by
    exact_mod_cast (by simpa using c : r3BlockSupportFactor s 2 ≤ ((r3GeometricBlock s 2).card+1)^6)
  exact cc.trans ((pow_le_pow_left₀ (by positivity) hbase 6).trans_eq (by ring))

theorem r3_upper_large_support {s : ℝ} (h : 3*Real.log 41 ≤ s) :
    (r3UpperCount s:ℝ) < 0.00001*Real.exp (s*(51/8)) := by
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<41)
  have hs0 : 0 ≤ s := by linarith
  have hs : Real.log 41 ≤ s := by linarith
  have hceil : 1 ≤ ⌈s⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hcnt : r3BlockCount s = (⌈s⌉₊-1)+1+1+1 := by unfold r3BlockCount; omega
  have held₀ := four_exponential (s:=s) (j:=0) (by decide) (by simpa [r3BlockRight] using hs)
  have held₁ := four_exponential (s:=s) (j:=1) (by decide) (by dsimp [r3BlockRight]; linarith)
  have held₂ := third_exponential h
  have held₃ := r3_upper_after s hs0 (r3ExactSmall s) 3 (⌈s⌉₊-1)
  rw [r3_exact_small_length hs] at held₃
  have prod := mul_le_mul held₀ (mul_le_mul held₁ (mul_le_mul held₂ held₃ (by positivity) (by positivity))
    (by positivity) (by positivity)) (by positivity) (by positivity)
  rw [r3UpperCount,r3_tail_blocks_chosen,hcnt,r3_tail_blocks_cons,r3UpperFamily,r3FamilyProduct_length,
    r3_tail_blocks_cons,r3UpperFamily,r3FamilyProduct_length,
    r3_tail_blocks_cons,r3UpperFamily,r3FamilyProduct_length]
  push_cast
  apply prod.trans_lt
  norm_num [prefixDegrees,Finset.sum_range_succ,r3BlockDegree]
  ring_nf
  simp_rw [← Real.exp_add]
  ring_nf
  exact mul_lt_mul_of_pos_left (by norm_num) (Real.exp_pos _)

theorem r3_upper_support {s : ℝ} (h : Real.log 41 < s) :
    (r3UpperCount s:ℝ) < 0.00001*Real.exp (s*(51/8)) := by
  rcases le_total s (3*Real.log 41) with hs | hs
  · exact r3_upper_small_support h.le hs
  · exact r3_upper_large_support hs

private theorem primeList_append_small (small : List ℕ) (bs : List (List ℕ × ℕ)) :
    r3PrimeList small bs = r3PrimeList [] bs ++ small := by
  induction bs with
  | nil => simp [r3PrimeList]
  | cons b bs ih => simp [r3PrimeList,ih,List.append_assoc]

private theorem tag_list_length (bs : List (List ℕ × ℕ)) :
    (bs.map (fun b => b.1.length)).sum = (r3PrimeList [] bs).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [r3PrimeList,ih]

private theorem tag_list_mem (s : ℝ) (j n p : ℕ) (hp : p ∈ r3PrimeList [] (r3TailBlocksFrom s j n)) :
    ∃ k, j ≤ k ∧ p ∈ r3GeometricBlock s k := by
  induction n generalizing j with
  | zero => simp [r3TailBlocksFrom,r3PrimeList] at hp
  | succ n ih =>
    rw [r3_tail_blocks_cons] at hp
    rcases List.mem_append.mp hp with h | h
    · exact ⟨j,le_rfl,by simpa [r3TailBlock] using h⟩
    · obtain ⟨k,hk,hm⟩ := ih (j+1) h
      exact ⟨k,by omega,hm⟩

private theorem tail_tag_saving {s : ℝ} (hs : 0 ≤ s) (n : ℕ) (hcnt : r3BlockCount s = n+1) :
    (1+(((r3TailBlocksFrom s 1 n).map (fun b => b.1.length)).sum):ℝ) ≤ Real.exp (s/3) := by
  let tags := r3PrimeList [] (r3TailBlocksFrom s 1 n)
  have hd := (r3PrimeList_chosen hs).1
  rw [r3_tail_blocks_chosen,hcnt,r3_tail_blocks_cons] at hd
  change (_ ++ r3PrimeList (r3ExactSmall s) (r3TailBlocksFrom s 1 n)).Nodup at hd
  rw [primeList_append_small] at hd
  have hn : tags.Nodup := (List.nodup_append.mp (List.nodup_append.mp hd).2.1).1
  have hmem {p : ℕ} (hp : p ∈ tags) : 41 ≤ p ∧ (p:ℝ) ≤ Real.exp (s/3) := by
    obtain ⟨k,hk,hm⟩ := tag_list_mem s 1 n p hp
    exact ⟨r3GeometricBlock_prime_bound hm,(mem_r3GeometricBlock.mp hm).2.2.2.le.trans
      (Real.exp_le_exp.mpr (by simpa [r3BlockRight] using r3BlockRight_antitone hs hk))⟩
  have hnot : 1 ∉ tags.toFinset := fun h => by have := (hmem (List.mem_toFinset.mp h)).1; omega
  have hsub : insert 1 tags.toFinset ⊆ Finset.Icc 1 ⌊Real.exp (s/3)⌋₊ := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa using Real.one_le_exp (show 0 ≤ s/3 by linarith))⟩
    · obtain ⟨h41,hp'⟩ := hmem (List.mem_toFinset.mp hp)
      exact Finset.mem_Icc.mpr ⟨by omega,Nat.le_floor hp'⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot,List.toFinset_card_of_nodup hn,Nat.card_Icc] at hc
  rw [tag_list_length]
  have hc' : (1:ℝ)+(tags.length:ℝ) ≤ (⌊Real.exp (s/3)⌋₊:ℝ) := by
    exact_mod_cast (show 1+tags.length ≤ ⌊Real.exp (s/3)⌋₊ by omega)
  exact hc'.trans (Nat.floor_le (Real.exp_pos _).le)

theorem r3_lower_large_support {s : ℝ} (hs : 12 ≤ s) :
    (r3LowerCount s:ℝ) ≤ (2^11/41^2) *
      (1/(120*3^5)+Real.exp (-(2*s/3))/(24*3^4)) * Real.exp (s*(51/8+1)) := by
  let n := ⌈s⌉₊
  have hc : r3BlockCount s = n+1+1 := rfl
  have hlog : 3*Real.log (41:ℝ) < 12 := by r3_decimal
  have hT : Real.log (41:ℝ) ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h0 : Real.log 41 ≤ r3BlockRight s 0 := by simpa [r3BlockRight] using hT
  have h1 : Real.log 41 ≤ r3BlockRight s 1 := by dsimp [r3BlockRight]; linarith
  let small := r3ExactSmall s
  let tail := r3TailBlocksFrom s 1 (n+1)
  have ht : ((r3UpperFamily small tail).length:ℝ) ≤
      (2^11/1944)*Real.exp (s*(51/8-4)) := by
    have hr := r3_upper_after s hs0 small 2 n
    rw [show small.length=11 from r3_exact_small_length hT] at hr
    have hprod := mul_le_mul (four_exponential (s:=s) (j:=1) (by decide) h1) hr
      (by positivity) (by positivity)
    change ((r3UpperFamily small (r3TailBlocksFrom s 1 (n+1))).length:ℝ) ≤ _
    rw [r3_tail_blocks_cons,r3UpperFamily,r3FamilyProduct_length,Nat.cast_mul]
    apply hprod.trans_eq
    norm_num [prefixDegrees,Finset.sum_range_succ,r3BlockDegree]
    ring_nf
    simp_rw [← Real.exp_add]
    ring_nf
  have hl : ((r3LowerFamily small tail).length:ℝ) ≤
      Real.exp (s/3) * ((2^11/1944)*Real.exp (s*(51/8-4))) := by
    have htag := r3_tail_lower_tags small tail
    have htag' : ((r3LowerFamily small tail).length:ℝ) ≤
      (1+(((tail.map (fun b => b.1.length)).sum:ℕ):ℝ))*(r3UpperFamily small tail).length := by exact_mod_cast htag
    exact htag'.trans (mul_le_mul (tail_tag_saving hs0 (n+1) hc) ht (by positivity) (Real.exp_pos _).le)
  have hf := r3_five_block_count (r3GeometricBlock s 0)
    ((Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<41)).mp h0) (fun p hp =>
      ⟨(mem_r3GeometricBlock.mp hp).1,r3GeometricBlock_prime_bound hp,(mem_r3GeometricBlock.mp hp).2.2.2.le⟩)
  have hF : (((r3TailBlock s 0).1.length.choose 5:ℕ):ℝ) ≤ Real.exp (s*5)/(120*3^5) := by
    simpa [r3TailBlock,r3BlockRight,Real.exp_mul] using hf
  have hP := add_le_add (mul_le_mul (four_exponential (s:=s) (j:=0) (by decide) h0) hl
    (by positivity) (by positivity)) (mul_le_mul hF ht (by positivity) (by positivity))
  rw [r3LowerCount,r3_tail_blocks_chosen,hc,r3_tail_blocks_cons,r3LowerFamily_length_cons]
  push_cast
  apply hP.trans
  norm_num [r3BlockDegree]
  ring_nf
  simp_rw [← Real.exp_add]
  ring_nf
  nlinarith only [Real.exp_pos (s* (59/8:ℝ)), Real.exp_pos (s*(161/24:ℝ))]

end OnePlusThree

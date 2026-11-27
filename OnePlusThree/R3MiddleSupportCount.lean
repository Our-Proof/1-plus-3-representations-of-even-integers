import OnePlusThree.R3TailFamilies
import OnePlusThree.R3SieveSmall
import OnePlusThree.R3SieveTrials
import OnePlusThree.R3MiddleDefs
import OnePlusThree.R3Scalar

open scoped BigOperators
namespace OnePlusThree

private theorem middle_prime_in_block {s : ℝ} {j p : ℕ} (hp : p ∈ r3GeometricBlock s j) :
    p.Prime ∧ 41 ≤ p ∧ (p:ℝ) ≤ Real.exp (r3BlockRight s j) :=
  ⟨(mem_r3GeometricBlock.mp hp).1, r3GeometricBlock_prime_bound hp,
    (mem_r3GeometricBlock.mp hp).2.2.2.le⟩

private theorem middle_upper_one {u : ℝ} (ht : Real.log 41 ≤ u) (hu : u ≤ 3*Real.log 41) :
    (r3UpperCount u : ℝ) =
      2048 * ∑ k ∈ Finset.range 5, ((r3GeometricBlock u 0).card.choose k : ℝ) := by
  have hpos : 0 ≤ u := (Real.log_nonneg (by norm_num)).trans ht
  have e := (r3ChosenPrefix_families (n := 1) hpos (by unfold r3BlockCount; omega)
    (by change u/3^1 ≤ _; linarith)).1
  simp only [r3UpperCount,e,r3ChosenPrefix_one,r3UpperFamily_length,r3_exact_small_length ht,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,r3CutTerms_length,Finset.length_sort]
  push_cast
  norm_num

private theorem middle_small_upper {n : ℕ} (hn : 2 ≤ n) (hT : n ≤ 41) :
    r3UpperCount (Real.log n) = 2^((Finset.range n).filter (fun p => p.Prime ∧ 3 ≤ p)).card := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hlt := Real.log_le_log hn' (by exact_mod_cast hT : (n:ℝ) ≤ 41)
  have h0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))
  have small : oddPrimesBefore (n:ℝ) = (Finset.range n).filter (fun q => q.Prime ∧ 3 ≤ q) := by
    ext q
    simp only [mem_oddPrimesBefore, Finset.mem_filter, Finset.mem_range, Nat.cast_lt]
  rw [r3UpperCount,(r3_small_exact h0 hlt).1,rosserSubsets_eq_sublists,List.length_sublists']
  simp [r3ExactSmall,Real.exp_log hn',min_eq_left (show (n:ℝ)≤41 by exact_mod_cast hT),small]

theorem r3_middle_exact_counts :
    r3UpperCount (Real.log 41) = 2048 ∧ r3UpperCount (Real.log 14) = 32 ∧
    r3UpperCount (Real.log 6) = 4 := by
  have h (n : ℕ) (hn : 2 ≤ n) (ht : n ≤ 41) := middle_small_upper hn ht
  refine ⟨(h 41 (by decide) (by decide)).trans (by decide),
          (h 14 (by decide) (by decide)).trans (by decide),
          (h 6 (by decide) (by decide)).trans (by decide)⟩

/-- For every inner cutoff in this row, use the better of the residue-class and
prime-count bounds on the number of choices in its only nonempty block. -/
theorem r3_middle_upper_support
    (piBound : ∀ u : ℝ, 8 ≤ u → ((primesThroughReal (Real.exp u)).card : ℝ) ≤ 2*Real.exp u/u)
    {c u d : ℝ} (hcu : c ≤ u) (hud : u ≤ d)
    (ht : Real.log 41 ≤ u) (hu : u ≤ 3*Real.log 41) :
    (r3UpperCount u : ℝ) ≤ (2^11/24)*Real.exp (4*u)*(r3MiddleP c d)^4 := by
  let k := (r3GeometricBlock u 0).card
  have hp (p : ℕ) (h : p ∈ r3GeometricBlock u 0) : p.Prime ∧ 41 ≤ p ∧ (p:ℝ) ≤ Real.exp u := by
    simpa [r3BlockRight] using middle_prime_in_block h
  have hexp : (41:ℝ) ≤ Real.exp u := (Real.log_le_iff_le_exp (by norm_num)).mp ht
  have hk := r3_tail_block_prime_count (r3GeometricBlock u 0) hexp hp
  have hexpd : Real.exp (-d) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
  have cancel : Real.exp u * Real.exp (-u) = 1 := by rw [←Real.exp_add]; simp
  have hbase : (k:ℝ)+4 ≤ Real.exp u*((1-23*Real.exp (-d))/3) := by
    have hm := mul_le_mul_of_nonneg_left hexpd (Real.exp_pos u).le
    change ((r3GeometricBlock u 0).card:ℝ)+4 ≤ _
    nlinarith only [hk, hm, cancel]
  have hkP : (k:ℝ)+4 ≤ Real.exp u*r3MiddleP c d := by
    unfold r3MiddleP
    split
    · rename_i hc
      rw [mul_min_of_nonneg _ _ (Real.exp_pos u).le]
      refine le_min hbase ?_
      have hs : r3GeometricBlock u 0 ⊆ primesThroughReal (Real.exp u) :=
        fun p h => mem_primesThroughReal.mpr ⟨(hp p h).2.2, (hp p h).1⟩
      have hcount : (k:ℝ) ≤ 2*Real.exp u/u :=
        (show (k:ℝ) ≤ (primesThroughReal (Real.exp u)).card by
          exact_mod_cast Finset.card_le_card hs).trans (piBound u (hc.trans hcu))
      have hinv := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num)
        (show 0<c by linarith) hcu
      have hm := mul_le_mul_of_nonneg_left hinv (Real.exp_pos u).le
      have hsmall := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (show -u ≤ -c by linarith)) (Real.exp_pos u).le
      rw [show 2*Real.exp u/u = Real.exp u*(2/u) by ring] at hcount
      nlinarith only [hcount,hm,hsmall,cancel]
    · exact hbase
  have hpow := pow_le_pow_left₀ (show (0:ℝ) ≤ k+4 by positivity) hkP 4
  rw [mul_pow, ←Real.exp_nat_mul] at hpow
  rw [middle_upper_one ht hu]
  have h := r3_four_subset_bound k
  change _ ≤ ((k:ℝ)+4)^4/24 at h
  norm_num only [Nat.cast_ofNat] at hpow
  change 2048*(∑ i ∈ Finset.range 5, (k.choose i:ℝ)) ≤ _
  linarith only [h,hpow]

private theorem middle_second_card {s : ℝ} (hs : s ≤ 12) :
    (r3GeometricBlock s 1).card ≤ 4 := by
  let S := (Finset.Icc 41 54).filter Nat.Prime
  have h54 : Real.exp 4 < 55 := by r3_decimal
  have h : r3GeometricBlock s 1 ⊆ S := by
    intro p hp
    have hprime := middle_prime_in_block hp
    have hu := (mem_r3GeometricBlock.mp hp).2.2.2
    have h4 : r3BlockRight s 1 ≤ 4 := by simp [r3BlockRight]; linarith
    have he : (p:ℝ) < 55 := hu.trans_le (Real.exp_le_exp.mpr h4) |>.trans h54
    have he' : p < 55 := by exact_mod_cast he
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.2.1,by omega⟩,hprime.1⟩
  exact (Finset.card_le_card h).trans (by decide : S.card ≤ 4)

theorem r3_middle_lower_support {s : ℝ} (ht : Real.log 41 ≤ s) (hs : s ≤ 12) :
    (r3LowerCount s : ℝ) ≤ 2^11 * 16 * Real.exp (5*s)/(3^5*120) := by
  have hpos : 0 ≤ s := (Real.log_nonneg (by norm_num)).trans ht
  have hlog : 2 < Real.log (41:ℝ) := by r3_decimal
  have e := (r3ChosenPrefix_families (n := 2) hpos (by unfold r3BlockCount; omega)
    (by change s/3^2 ≤ _; linarith)).2
  let k := (r3GeometricBlock s 0).card
  let j := (r3GeometricBlock s 1).card
  have hj : j ≤ 4 := middle_second_card hs
  have Hk : (k:ℝ)+5 ≤ Real.exp s/3 := by
    have B := r3_tail_block_prime_count (r3GeometricBlock s 0)
      ((Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<41)).mp ht)
      (fun _ hp => by simpa [r3BlockRight] using middle_prime_in_block hp)
    unfold k
    linarith only [B]
  have hcj : (∑ i ∈ Finset.range 5, j.choose i) ≤ 16 := by
    interval_cases j <;> decide
  have hj5 : j.choose 5 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have upper : r3LowerCount s ≤ 2048*16*(∑ i ∈ Finset.range 6, k.choose i) := by
    rw [r3LowerCount,e,r3ChosenPrefix_two,r3LowerFamily_length_cons,r3LowerFamily_length_cons]
    simp only [r3UpperFamily_length,r3_exact_small_length ht,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,r3LowerFamily,rosserSubsets_eq_sublists,
      List.length_sublists',r3CutTerms_length,Finset.length_sort, show 2*2=4 by decide,
      show 2*2+1=5 by decide]
    change _ + k.choose 5 * _ ≤ _
    change (∑ i ∈ Finset.range 5, k.choose i) * ((∑ i ∈ Finset.range 5, j.choose i)*2048 +
      j.choose 5*(2048*1)) + k.choose 5*(2048*((∑ i ∈ Finset.range 5, j.choose i)*1)) ≤ _
    have hsum6 : (∑ i ∈ Finset.range 6, k.choose i) =
        (∑ i ∈ Finset.range 5, k.choose i) + k.choose 5 := Finset.sum_range_succ _ 5
    rw [hj5,hsum6]
    nlinarith only [Nat.mul_le_mul_left (∑ i ∈ Finset.range 5, k.choose i) hcj,
      Nat.mul_le_mul_left (k.choose 5) hcj]
  have hsum : (∑ i ∈ Finset.range 6, (k.choose i:ℝ)) ≤ ((k:ℝ)+5)^5/120 := by
    apply (Finset.sum_le_sum fun i _ => Nat.choose_le_pow_div (α := ℝ) i k).trans
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]
    nlinarith [Nat.cast_nonneg (α:=ℝ) k, sq_nonneg (k:ℝ),
      pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) 3, pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) 4]
  have u : (r3LowerCount s:ℝ) ≤ 2048*16*∑ i ∈ Finset.range 6, (k.choose i:ℝ) := by
    exact_mod_cast upper
  have p := pow_le_pow_left₀ (show (0:ℝ) ≤ k+5 by positivity) Hk 5
  rw [div_pow, ←Real.exp_nat_mul] at p
  norm_num only [Nat.cast_ofNat] at p
  linarith only [hsum,u,p]

end OnePlusThree

import OnePlusThree.R3SieveSmall
import OnePlusThree.R3SieveTrials
import OnePlusThree.R3SieveSupport

namespace OnePlusThree

theorem r3_chosen_counts_le {s : ℝ} (hs : 0 ≤ s) :
    r3UpperCount s ≤ 2^(oddPrimesBefore (Real.exp s)).card ∧
    r3LowerCount s ≤ 2^(oddPrimesBefore (Real.exp s)).card := by
  obtain ⟨hn,hm⟩ := r3PrimeList_chosen hs
  have h := r3Families_count_le_powerset _ _ hn
  rwa [← List.toFinset_card_of_nodup hn,hm] at h

private theorem small_volume {s : ℝ} (hst : s ≤ Real.log 41) :
    rosserVolume finiteBinDensity (r3ExactSmall s) = tailSieveVolume (Real.exp s) := by
  have h := Real.exp_le_exp.mpr hst
  rw [Real.exp_log (by norm_num)] at h
  unfold rosserVolume r3ExactSmall
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset, min_eq_left h,
    tailSieveVolume_eq_prod]
  apply Finset.prod_congr rfl
  intro p hp
  have h₁ : 1 ≤ p := by have := (mem_oddPrimesBefore.mp hp).2.2; omega
  simp [finiteBinDensity, Nat.cast_sub h₁,one_div]

theorem r3_small_upperCoefficient {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ Real.log 41) :
    r3UpperCoefficient s = 1 := by
  have he := (r3Chosen_models hs).1
  rw [(r3_small_exact hs hst).1,r3Exact_value,small_volume hst] at he
  nlinarith [tailSieveVolume_pos (Real.exp s)]

theorem r3_small_lowerCoefficient {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ Real.log 41) :
    r3LowerCoefficient s = 1 := by
  have he := (r3Chosen_models hs).2
  rw [(r3_small_exact hs hst).2,r3Exact_value,small_volume hst] at he
  nlinarith [tailSieveVolume_pos (Real.exp s)]

theorem r3_small_counts {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ Real.log 41) :
    r3UpperCount s = 2^(oddPrimesBefore (Real.exp s)).card ∧
    r3LowerCount s = 2^(oddPrimesBefore (Real.exp s)).card := by
  have h := Real.exp_le_exp.mpr hst
  rw [Real.exp_log (by norm_num)] at h
  unfold r3UpperCount r3LowerCount
  rw [(r3_small_exact hs hst).1,(r3_small_exact hs hst).2]
  simp [rosserSubsets_eq_sublists,List.length_sublists',r3ExactSmall,min_eq_left h]

private theorem relative_append_zero (bs : List (ℝ × ℝ)) :
    r3RelativeUpper (bs++[(0,0)]) = r3RelativeUpper bs ∧
    r3RelativeLower (bs++[(0,0)]) = r3RelativeLower bs := by
  induction bs with
  | nil => simp [r3RelativeUpper,r3RelativeLower]
  | cons b bs ih => rcases b with ⟨d,e⟩; simp [r3RelativeUpper,r3RelativeLower,ih.1,ih.2]

theorem r3ChosenPrefix_coefficients {s : ℝ} {n : ℕ} (hs : 0 ≤ s)
    (hn : n ≤ r3BlockCount s) (hend : r3BlockRight s n ≤ Real.log 41) :
    r3UpperCoefficient s = r3RelativeUpper (r3DeficitList (r3ChosenPrefix s n) finiteBinDensity) ∧
    r3LowerCoefficient s = r3RelativeLower (r3DeficitList (r3ChosenPrefix s n) finiteBinDensity) := by
  let deficits (k : ℕ) := r3DeficitList (r3ChosenPrefix s k) finiteBinDensity
  have step (k : ℕ) : r3RelativeUpper (deficits (n+k)) = r3RelativeUpper (deficits n) ∧
      r3RelativeLower (deficits (n+k)) = r3RelativeLower (deficits n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := r3GeometricBlock_empty ((r3BlockRight_antitone hs (Nat.le_add_right n k)).trans hend)
      have hd : deficits (n+(k+1)) = deficits (n+k) ++ [(0,0)] := by
        rw [← Nat.add_assoc]
        simp [deficits,r3DeficitList,r3ChosenPrefix,List.range_succ,he,
          r3UpperDeficit,r3LowerDeficit,r3SieveVolume]
      rw [hd]
      obtain ⟨hu,hl⟩ := relative_append_zero (deficits (n+k))
      exact ⟨hu.trans ih.1,hl.trans ih.2⟩
  have := step (r3BlockCount s-n)
  rw [show n+(r3BlockCount s-n)=r3BlockCount s by omega] at this
  exact this

theorem r3_oneBlock_coefficients {s : ℝ} (hs : 0 ≤ s) (hend : r3BlockRight s 1 ≤ Real.log 41) :
    r3UpperCoefficient s = 1+r3UpperDeficit (r3GeometricBlock s 0) finiteBinDensity 2 ∧
    r3LowerCoefficient s = 1-r3LowerDeficit (r3GeometricBlock s 0) finiteBinDensity 2 := by
  obtain ⟨hu,hl⟩ := r3ChosenPrefix_coefficients hs (by unfold r3BlockCount; omega) hend
  rw [r3ChosenPrefix_one] at hu hl
  simp [r3DeficitList,r3RelativeUpper,r3RelativeLower] at hu hl
  exact ⟨hu,by linarith⟩

theorem r3_oneBlock_counts {s : ℝ} (hs : 0 ≤ s) (hend : r3BlockRight s 1 ≤ Real.log 41) :
    r3UpperCount s = 2^(r3ExactSmall s).length *
      (∑ i ∈ Finset.range 5, (r3GeometricBlock s 0).card.choose i) ∧
    r3LowerCount s = 2^(r3ExactSmall s).length *
      (∑ i ∈ Finset.range 6, (r3GeometricBlock s 0).card.choose i) := by
  obtain ⟨hu,hl⟩ := r3ChosenPrefix_families hs (by unfold r3BlockCount; omega) hend
  unfold r3UpperCount r3LowerCount
  rw [hu,hl,r3ChosenPrefix_one,r3UpperFamily_length,r3LowerFamily_length_cons]
  simp only [r3CutTerms_length,r3LowerFamily,r3UpperFamily,rosserSubsets_eq_sublists,
    List.length_sublists',List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    Finset.length_sort,mul_one,Nat.reduceMul,Nat.reduceAdd]
  constructor
  · trivial
  · rw [Finset.sum_range_succ _ 5]
    ring

end OnePlusThree

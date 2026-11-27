import OnePlusThree.R3SieveGeometry

namespace OnePlusThree

noncomputable def r3ChosenPrefix (s : ℝ) (n : ℕ) : List (List ℕ × ℕ) :=
  (List.range n).map fun j => ((r3GeometricBlock s j).sort (· ≥ ·), 2+j/2)

@[simp] theorem r3CutTerms_nil (k : ℕ) : r3CutTerms [] k = [[]] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [r3CutTerms, r3LayerTerms, ih]

@[simp] theorem r3FamilyProduct_one (f : List (List ℕ)) : r3FamilyProduct [[]] f = f := by
  simp [r3FamilyProduct]

private theorem append_empty (small : List ℕ) (bs : List (List ℕ × ℕ)) (t : ℕ) :
    r3UpperFamily small (bs++[([],t)]) = r3UpperFamily small bs ∧
    r3LowerFamily small (bs++[([],t)]) = r3LowerFamily small bs := by
  induction bs with
  | nil => simp [r3UpperFamily, r3LowerFamily, r3LayerTerms, r3FamilyProduct]
  | cons b bs ih =>
    rcases b with ⟨ps,t⟩
    simp [r3UpperFamily, r3LowerFamily, ih.1, ih.2]

/-- Any sufficiently long prefix gives exactly the same signed families as the full partition. -/
theorem r3ChosenPrefix_stable {s : ℝ} {n m : ℕ} (hs : 0 ≤ s)
    (hn : n ≤ m) (hend : r3BlockRight s n ≤ Real.log 41) :
    r3UpperFamily (r3ExactSmall s) (r3ChosenPrefix s m) =
        r3UpperFamily (r3ExactSmall s) (r3ChosenPrefix s n) ∧
    r3LowerFamily (r3ExactSmall s) (r3ChosenPrefix s m) =
        r3LowerFamily (r3ExactSmall s) (r3ChosenPrefix s n) := by
  have step (k : ℕ) :
      r3UpperFamily (r3ExactSmall s) (r3ChosenPrefix s (n+k)) =
          r3UpperFamily (r3ExactSmall s) (r3ChosenPrefix s n) ∧
      r3LowerFamily (r3ExactSmall s) (r3ChosenPrefix s (n+k)) =
          r3LowerFamily (r3ExactSmall s) (r3ChosenPrefix s n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he := r3GeometricBlock_empty ((r3BlockRight_antitone hs (Nat.le_add_right n k)).trans hend)
      have hprefix : r3ChosenPrefix s (n+(k+1)) =
          r3ChosenPrefix s (n+k) ++ [([],2+(n+k)/2)] := by
        rw [← Nat.add_assoc]
        simp [r3ChosenPrefix, List.range_succ, he]
      rw [hprefix]
      have eqs := append_empty (r3ExactSmall s) (r3ChosenPrefix s (n+k)) (2+(n+k)/2)
      exact ⟨eqs.1.trans ih.1, eqs.2.trans ih.2⟩
  simpa only [show n+(m-n) = m by omega] using step (m-n)

theorem r3ChosenPrefix_families {s : ℝ} {n : ℕ} (hs : 0 ≤ s)
    (hn : n ≤ r3BlockCount s) (hend : r3BlockRight s n ≤ Real.log 41) :
    r3UpperFamily (r3ExactSmall s) (r3ChosenBlocks s) =
        r3UpperFamily (r3ExactSmall s) (r3ChosenPrefix s n) ∧
    r3LowerFamily (r3ExactSmall s) (r3ChosenBlocks s) =
        r3LowerFamily (r3ExactSmall s) (r3ChosenPrefix s n) :=
  r3ChosenPrefix_stable hs hn hend

theorem r3_small_exact {s : ℝ} (hs : 0 ≤ s) (hsmall : s ≤ Real.log 41) :
    r3UpperFamily (r3ExactSmall s) (r3ChosenBlocks s) = rosserSubsets (r3ExactSmall s) ∧
    r3LowerFamily (r3ExactSmall s) (r3ChosenBlocks s) = rosserSubsets (r3ExactSmall s) := by
  exact r3ChosenPrefix_families hs (Nat.zero_le _) (by simpa [r3BlockRight] using hsmall)

@[simp] theorem r3ChosenPrefix_one (s : ℝ) :
    r3ChosenPrefix s 1 = [((r3GeometricBlock s 0).sort (· ≥ ·), 2)] := rfl

@[simp] theorem r3ChosenPrefix_two (s : ℝ) :
    r3ChosenPrefix s 2 = [((r3GeometricBlock s 0).sort (· ≥ ·), 2),
      ((r3GeometricBlock s 1).sort (· ≥ ·),2)] := rfl

end OnePlusThree

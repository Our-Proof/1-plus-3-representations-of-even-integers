import OnePlusThree.R3BlockGeometry
import OnePlusThree.R3SieveFamilies

namespace OnePlusThree

/-- Primes below both the sieve cutoff and the exact small-prime threshold. -/
noncomputable def r3ExactSmall (s : ℝ) : List ℕ :=
  (oddPrimesBefore (min (Real.exp s) 41)).sort (· ≥ ·)

private noncomputable def level (s : ℝ) (j : ℕ) : Finset ℕ :=
  oddPrimesBefore (min (Real.exp s) (max 41 (Real.exp (r3BlockRight s j))))

private theorem level_zero (s : ℝ) : level s 0 = oddPrimesBefore (Real.exp s) := by
  simp [level, r3BlockRight]

private theorem level_final (s : ℝ) :
    level s (r3BlockCount s) = (r3ExactSmall s).toFinset := by
  have h := Real.exp_le_exp.mpr (r3BlockRight_final s)
  rw [Real.exp_log (by norm_num)] at h
  simp [level, max_eq_left h, r3ExactSmall]

private theorem level_subset {s : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    level s (j+1) ⊆ level s j := by
  intro p h
  obtain ⟨hb,hp,ho⟩ := mem_oddPrimesBefore.mp h
  exact mem_oddPrimesBefore.mpr ⟨hb.trans_le (min_le_min_left _ (max_le_max_left _
    (Real.exp_le_exp.mpr (r3BlockRight_antitone hs (Nat.le_succ j))))),hp,ho⟩

private theorem level_diff {s : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    r3GeometricBlock s j = level s j \ level s (j+1) := by
  have he (j : ℕ) : Real.exp (r3BlockRight s j) ≤ Real.exp s := by
    apply Real.exp_le_exp.mpr
    simpa [r3BlockRight] using r3BlockRight_antitone hs (Nat.zero_le j)
  have hl : Real.exp (r3BlockLeft s j) = max 41 (Real.exp (r3BlockRight s (j+1))) := by
    by_cases h : Real.log 41 ≤ r3BlockRight s (j+1)
    · have h' := Real.exp_le_exp.mpr h
      rw [Real.exp_log (by norm_num)] at h'
      simp [r3BlockLeft, max_eq_right h, max_eq_right h']
    · have h' := Real.exp_le_exp.mpr (le_of_not_ge h)
      rw [Real.exp_log (by norm_num)] at h'
      simp [r3BlockLeft, max_eq_left (le_of_not_ge h), max_eq_left h', Real.exp_log (by norm_num : (0:ℝ)<41)]
  ext p
  simp only [mem_r3GeometricBlock, Finset.mem_sdiff, level, mem_oddPrimesBefore, hl,
    lt_min_iff, lt_max_iff]
  grind [he j, he (j+1)]

private theorem primeList_append (small : List ℕ) (xs ys : List (List ℕ × ℕ)) :
    r3PrimeList small (xs++ys) = r3PrimeList (r3PrimeList small ys) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [r3PrimeList, ih]

/-- Finite telescoping partition, including the endpoint convention at 41. -/
theorem r3PrimeList_chosen {s : ℝ} (hs : 0 ≤ s) :
    (r3PrimeList (r3ExactSmall s) (r3ChosenBlocks s)).Nodup ∧
      (r3PrimeList (r3ExactSmall s) (r3ChosenBlocks s)).toFinset = oddPrimesBefore (Real.exp s) := by
  let block (j : ℕ) := ((r3GeometricBlock s j).sort (· ≥ ·), 2+j/2)
  have partition (n : ℕ) (small : List ℕ) (hn : small.Nodup) (hset : small.toFinset = level s n) :
      (r3PrimeList small ((List.range n).map block)).Nodup ∧
        (r3PrimeList small ((List.range n).map block)).toFinset = level s 0 := by
    induction n generalizing small with
    | zero => simpa [r3PrimeList] using And.intro hn hset
    | succ n ih =>
      rw [List.range_succ, List.map_append, primeList_append]
      change (r3PrimeList ((r3GeometricBlock s n).sort (· ≥ ·) ++ small) _).Nodup ∧ _
      apply ih
      · rw [List.nodup_append]
        refine ⟨Finset.sort_nodup _ _,hn,?_⟩
        intro p hg q hsm he
        subst q
        have hg' : p ∈ r3GeometricBlock s n := by simpa using hg
        have hsm' := List.mem_toFinset.mpr hsm
        rw [hset] at hsm'
        rw [level_diff hs n] at hg'
        exact (Finset.mem_sdiff.mp hg').2 hsm'
      · rw [List.toFinset_append, Finset.sort_toFinset, hset, level_diff hs n]
        ext p
        simpa only [Finset.mem_union, Finset.mem_sdiff] using
          (show (p ∈ level s n ∧ p ∉ level s (n+1)) ∨ p ∈ level s (n+1) ↔ p ∈ level s n
            from by have := @level_subset s hs n p; tauto)
  simpa [level_zero, r3ChosenBlocks, block] using
    partition (r3BlockCount s) (r3ExactSmall s) (Finset.sort_nodup _ _) (level_final s).symm

theorem r3ChosenBlocks_nodup (s : ℝ) : ∀ b ∈ r3ChosenBlocks s, b.1.Nodup := by
  intro b hb
  unfold r3ChosenBlocks at hb
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  change ((r3GeometricBlock s j).sort (· ≥ ·)).Nodup
  exact Finset.sort_nodup _ _

theorem r3PrimeList_chosen_prod {s : ℝ} (hs : 0 ≤ s) :
    (r3PrimeList (r3ExactSmall s) (r3ChosenBlocks s)).prod = ∏ p ∈ oddPrimesBefore (Real.exp s), p := by
  obtain ⟨hn,hm⟩ := r3PrimeList_chosen hs
  rw [← hm]
  simpa using (List.prod_toFinset id hn).symm

end OnePlusThree

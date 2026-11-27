import Mathlib.Tactic

open scoped BigOperators

namespace OnePlusThree

private theorem low_square_series {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), 1/(R+6*i)^2) ≤
      1/R^2 + (1/R-1/(R+6*n))/6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hp : 0 < R+6*n := by positivity
    have hq : 0 < R+6*(n+1) := by positivity
    have h : 1/(R+6*(n+1))^2 ≤ (1/(R+6*n)-1/(R+6*(n+1)))/6 := by
      rw [div_sub_div _ _ hp.ne' hq.ne']
      field_simp [hp.ne',hq.ne'] <;> nlinarith [sq_nonneg (R+6*n)]
    linarith

private theorem low_square_residue {q : ℕ} (hp : q.Prime) (hq : 58 ≤ q) :
    q = 59 + 6*((q-59)/6) ∨ q = 61 + 6*((q-61)/6) := by
  have h2 : ¬2 ∣ q := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  have h3 : ¬3 ∣ q := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega
  have hmod : q % 6 < 6 := Nat.mod_lt _ (by decide)
  have decomp := Nat.mod_add_div q 6
  have excl (i : ℕ) (hi : q%6=i) (hd : 2∣i ∨ 3∣i) : False := by
    rcases hd with ⟨t,ht⟩|⟨t,ht⟩
    · exact h2 ⟨t+3*(q/6), by omega⟩
    · exact h3 ⟨t+2*(q/6), by omega⟩
  have hz : q%6 ≠ 0 := fun e => excl 0 e (by decide)
  have ht : q%6 ≠ 2 := fun e => excl 2 e (by decide)
  have hh : q%6 ≠ 3 := fun e => excl 3 e (by decide)
  have hf : q%6 ≠ 4 := fun e => excl 4 e (by decide)
  have hr : q%6=1 ∨ q%6=5 := by omega
  rcases hr with h|h
  · right; omega
  · left; omega

private theorem low_square_progression {R : ℝ} (hR : 0 < R) (n m : ℕ) (hm : R+1 ≤ m) :
    (∑ q ∈ (Finset.range (n+1)).image (fun i => m+6*i), 1/((q:ℝ)*(q-1))) ≤
      1/R^2+1/(6*R) := by
  rw [Finset.sum_image (by intro x _ y _ he; dsimp at he; omega)]
  calc _ ≤ ∑ i ∈ Finset.range (n+1), 1/(R+6*i)^2 := by
          apply Finset.sum_le_sum
          intro i hi
          have hpos : 0 < R+6*i := by positivity
          push_cast
          apply one_div_le_one_div_of_le (by positivity)
          rw [pow_two]
          apply mul_le_mul <;> linarith
    _ ≤ 1/R^2+(1/R-1/(R+6*n))/6 := low_square_series hR n
    _ ≤ _ := by
          have h : 0 ≤ 1/(R+6*n) := by positivity
          rw [show 1/(6*R)=(1/R)/6 by ring]
          linarith

theorem r3Low_square_loss (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime ∧ 58 ≤ q) :
    (∑ q ∈ S, 1/((q:ℝ)*(q-1))) < 0.006342 := by
  classical
  let n := S.sup id
  let A := (Finset.range (n+1)).image (fun i => 59+6*i)
  let B := (Finset.range (n+1)).image (fun i => 61+6*i)
  have hs : S ⊆ A ∪ B := by
    intro q hq
    have hq' : q ≤ n := Finset.le_sup (f := id) hq
    rcases low_square_residue (hp q hq).1 (hp q hq).2 with h|h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (by omega),h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (by omega),h.symm⟩)
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro q ha hb
    rcases Finset.mem_image.mp ha with ⟨i,_,he⟩
    rcases Finset.mem_image.mp hb with ⟨j,_,hf⟩
    omega
  calc _ ≤ ∑ q ∈ A ∪ B, 1/((q:ℝ)*(q-1)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hs
          intro q hq hn
          rcases Finset.mem_union.mp hq with h|h <;>
            obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h <;>
            push_cast <;> apply div_nonneg (by norm_num) <;> apply mul_nonneg <;> first | positivity | linarith
    _ = _ := Finset.sum_union hdis
    _ ≤ (1/58^2+1/(6*58))+(1/58^2+1/(6*58)) :=
          add_le_add (low_square_progression (R := 58) (by norm_num) n 59 (by norm_num))
            (low_square_progression (R := 58) (by norm_num) n 61 (by norm_num))
    _ < _ := by norm_num

private theorem low_residue_class {R : ℝ} (hR : 0 < R) (S : Finset ℕ)
    (hp : ∀ q ∈ S, R+1 ≤ (q:ℝ)) (r : ℕ) :
    (∑ q ∈ S.filter (fun q => q%6=r), 1/((q:ℝ)*(q-1))) ≤ 1/R^2+1/(6*R) := by
  classical
  let T := S.filter (fun q => q%6=r)
  by_cases ht : T.Nonempty
  · let m := T.min' ht
    have hm : m ∈ T := T.min'_mem ht
    have hmr : m%6 = r := (Finset.mem_filter.mp hm).2
    have hmp := hp _ (Finset.mem_filter.mp hm).1
    let n := S.sup id
    have hsub : T ⊆ (Finset.range (n+1)).image (fun i => m+6*i) := by
      intro q hq
      have hq' := (Finset.mem_filter.mp hq).2
      have hmin : m ≤ q := T.min'_le _ hq
      have hmax : q ≤ n := Finset.le_sup (f := id) (Finset.mem_filter.mp hq).1
      exact Finset.mem_image.mpr ⟨(q-m)/6, Finset.mem_range.mpr (by omega), by omega⟩
    apply (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans (low_square_progression hR n m hmp)
    intro q hq _
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    push_cast
    exact div_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith))
  · change (∑ q ∈ T, _) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.sum_empty]
    positivity

theorem r3_square_loss_from {z : ℝ} (hz : 58 ≤ z) (S : Finset ℕ)
    (hp : ∀ q ∈ S, q.Prime ∧ z ≤ (q:ℝ)) :
    (∑ q ∈ S, 1/((q:ℝ)*(q-1))) ≤ 1/(3*(z-2))+2/(z-2)^2 := by
  classical
  have h1 := low_residue_class (R := z-2) (by linarith) S
    (fun q hq => by linarith [(hp q hq).2]) 1
  have h5 := low_residue_class (R := z-2) (by linarith) S
    (fun q hq => by linarith [(hp q hq).2]) 5
  have he : S.filter (fun q => q%6=1) ∪ S.filter (fun q => q%6=5) = S := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro hq
      have hr : (58:ℝ) ≤ q := hz.trans (hp q hq).2
      rcases low_square_residue (hp q hq).1 (by exact_mod_cast hr) with h|h
      · exact Or.inr ⟨hq,by omega⟩
      · exact Or.inl ⟨hq,by omega⟩
  have hdis : Disjoint (S.filter (fun q => q%6=1)) (S.filter (fun q => q%6=5)) := by
    apply Finset.disjoint_left.mpr
    intro q ha hb
    have := (Finset.mem_filter.mp ha).2
    have := (Finset.mem_filter.mp hb).2
    omega
  calc _ = _ := (congrArg (fun t : Finset ℕ => ∑ q ∈ t, 1/((q:ℝ)*(q-1))) he.symm).trans
              (Finset.sum_union hdis)
    _ ≤ _ := add_le_add h1 h5
    _ = _ := by field_simp [show z-2 ≠ 0 by linarith] <;> ring

end OnePlusThree

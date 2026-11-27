import OnePlusThree.R3SieveBonferroni
import OnePlusThree.R3SieveCombine

namespace OnePlusThree

/-- Lists in a family are monomials, with sign equal to the parity of their degree. -/
noncomputable def r3Term (g : ℕ → ℝ) (s : List ℕ) : ℝ := (-1:ℝ)^s.length * (s.map g).prod
noncomputable def r3Value (g : ℕ → ℝ) (f : List (List ℕ)) : ℝ := (f.map (r3Term g)).sum

theorem r3Value_append (g : ℕ → ℝ) (a b : List (List ℕ)) :
    r3Value g (a ++ b) = r3Value g a + r3Value g b := by simp [r3Value]

def r3FamilyProduct (a b : List (List ℕ)) : List (List ℕ) :=
  a.flatMap (fun x => b.map (fun y => x ++ y))

private theorem term_append (g : ℕ → ℝ) (a b : List ℕ) :
    r3Term g (a ++ b) = r3Term g a * r3Term g b := by
  simp only [r3Term, List.length_append, pow_add, List.map_append, List.prod_append]
  ring

theorem r3Value_product (g : ℕ → ℝ) (a b : List (List ℕ)) :
    r3Value g (r3FamilyProduct a b) = r3Value g a * r3Value g b := by
  induction a with
  | nil => simp [r3FamilyProduct, r3Value]
  | cons x xs ih =>
    change r3Value g ((b.map (x ++ ·)) ++ r3FamilyProduct xs b) = _
    rw [r3Value_append, ih]
    simp only [r3Value, List.map_map, Function.comp_def, term_append, List.sum_map_mul_left,
      List.map_cons, List.sum_cons, add_mul]

theorem r3FamilyProduct_length (a b : List (List ℕ)) :
    (r3FamilyProduct a b).length = a.length*b.length := by
  induction a with
  | nil => simp [r3FamilyProduct]
  | cons x xs ih =>
    change ((b.map (x ++ ·)) ++ r3FamilyProduct xs b).length = _
    simp [ih, Nat.succ_mul, Nat.add_comm]

def r3LayerTerms : List ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | [], _+1 => []
  | p::ps,r+1 => r3LayerTerms ps (r+1) ++ (r3LayerTerms ps r).map (p::·)

def r3CutTerms (ps : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => r3CutTerms ps k ++ r3LayerTerms ps (k+1)

theorem r3LayerTerms_length (ps : List ℕ) (r : ℕ) :
    (r3LayerTerms ps r).length = ps.length.choose r := by
  induction ps generalizing r with
  | nil => cases r <;> simp [r3LayerTerms]
  | cons p ps ih => cases r <;> simp [r3LayerTerms, ih, Nat.choose_succ_succ, Nat.add_comm]

theorem r3CutTerms_length (ps : List ℕ) (k : ℕ) :
    (r3CutTerms ps k).length = ∑ r ∈ Finset.range (k+1), ps.length.choose r := by
  induction k with
  | zero => simp [r3CutTerms]
  | succ k ih => simp [r3CutTerms, ih, r3LayerTerms_length, Finset.sum_range_succ]

private theorem value_prefix (g : ℕ → ℝ) (p : ℕ) (a : List (List ℕ)) :
    r3Value g (a.map (p::·)) = -g p * r3Value g a := by
  have he (s : List ℕ) : r3Term g (p::s) = -g p * r3Term g s := by
    simp [r3Term, pow_succ]
    ring
  simp only [r3Value, List.map_map, Function.comp_def, he, List.sum_map_mul_left]

theorem r3LayerTerms_value (ps : List ℕ) (g : ℕ → ℝ) (hn : ps.Nodup) (r : ℕ) :
    r3Value g (r3LayerTerms ps r) = (-1:ℝ)^r * rosserMoment ps.toFinset g r := by
  induction ps generalizing r with
  | nil =>
    cases r with
    | zero => simp [r3LayerTerms, r3Value, r3Term]
    | succ r =>
      have he : (∅ : Finset ℕ).powersetCard (r+1) = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
      simp [r3LayerTerms, r3Value, rosserMoment, he]
  | cons p ps ih =>
    obtain ⟨h,hps⟩ := List.nodup_cons.mp hn
    cases r with
    | zero => simp [r3LayerTerms, r3Value, r3Term]
    | succ r =>
      rw [r3LayerTerms, r3Value_append, value_prefix, ih hps, ih hps, List.toFinset_cons,
        rosserMoment_insert _ _ (by simpa using h)]
      rw [pow_succ]
      ring

theorem r3CutTerms_value (ps : List ℕ) (g : ℕ → ℝ) (hn : ps.Nodup) (k : ℕ) :
    r3Value g (r3CutTerms ps k) = r3Bonferroni ps.toFinset g k := by
  induction k with
  | zero => simp [r3CutTerms, r3Value, r3Term, r3Bonferroni]
  | succ k ih => rw [r3CutTerms, r3Value_append, ih, r3LayerTerms_value _ _ hn, r3Bonferroni]

theorem r3Exact_value (ps : List ℕ) (g : ℕ → ℝ) :
    r3Value g (rosserSubsets ps) = rosserVolume g ps := by
  induction ps with
  | nil => simp [rosserSubsets, r3Value, r3Term, rosserVolume]
  | cons p ps ih =>
    rw [rosserSubsets, r3Value_append, value_prefix, ih]
    change _ = (1-g p)*rosserVolume g ps
    ring

def r3UpperFamily (small : List ℕ) : List (List ℕ × ℕ) → List (List ℕ)
  | [] => rosserSubsets small
  | (ps,t)::bs => r3FamilyProduct (r3CutTerms ps (2*t)) (r3UpperFamily small bs)

def r3LowerFamily (small : List ℕ) : List (List ℕ × ℕ) → List (List ℕ)
  | [] => rosserSubsets small
  | (ps,t)::bs => r3FamilyProduct (r3CutTerms ps (2*t)) (r3LowerFamily small bs) ++
      r3FamilyProduct (r3LayerTerms ps (2*t+1)) (r3UpperFamily small bs)

theorem r3UpperFamily_length (small : List ℕ) (bs : List (List ℕ × ℕ)) :
    (r3UpperFamily small bs).length = 2^small.length *
      (bs.map (fun b => (r3CutTerms b.1 (2*b.2)).length)).prod := by
  induction bs with
  | nil => simp [r3UpperFamily, rosserSubsets_eq_sublists, List.length_sublists']
  | cons b bs ih =>
    rcases b with ⟨ps,t⟩
    simp only [r3UpperFamily, r3FamilyProduct_length, ih, List.map_cons, List.prod_cons]
    ring

theorem r3LowerFamily_length_cons (small ps : List ℕ) (bs : List (List ℕ × ℕ)) (t : ℕ) :
    (r3LowerFamily small ((ps,t)::bs)).length =
      (r3CutTerms ps (2*t)).length * (r3LowerFamily small bs).length +
        ps.length.choose (2*t+1) * (r3UpperFamily small bs).length := by
  simp [r3LowerFamily, r3FamilyProduct_length, r3LayerTerms_length]

def r3PrimeList (small : List ℕ) : List (List ℕ × ℕ) → List ℕ
  | [] => small
  | (ps,_)::bs => ps ++ r3PrimeList small bs

private theorem layer_sublist (ps : List ℕ) (r : ℕ) : ∀ s ∈ r3LayerTerms ps r, s.Sublist ps := by
  induction ps generalizing r with
  | nil => cases r <;> simp [r3LayerTerms]
  | cons p ps ih =>
    cases r with
    | zero => simp [r3LayerTerms]
    | succ r =>
      intro s hs
      rcases List.mem_append.mp hs with he | he
      · exact (ih _ s he).cons p
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
        exact (ih _ _ hz).cons_cons p

private theorem cut_sublist (ps : List ℕ) (r : ℕ) : ∀ s ∈ r3CutTerms ps r, s.Sublist ps := by
  induction r with
  | zero => simp [r3CutTerms]
  | succ r ih =>
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact ih _ h
    · exact layer_sublist ps (r+1) s h

private theorem prod_sublist {a b : List (List ℕ)} {ps qs : List ℕ}
    (ha : ∀ s ∈ a, s.Sublist ps) (hb : ∀ s ∈ b, s.Sublist qs) :
    ∀ s ∈ r3FamilyProduct a b, s.Sublist (ps++qs) := by
  intro s hs
  obtain ⟨x,hx,ys⟩ := List.mem_flatMap.mp hs
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ys
  exact (ha x hx).append (hb y hy)

theorem r3Families_sublist (small : List ℕ) (bs : List (List ℕ × ℕ)) :
    (∀ s ∈ r3UpperFamily small bs, s.Sublist (r3PrimeList small bs)) ∧
    (∀ s ∈ r3LowerFamily small bs, s.Sublist (r3PrimeList small bs)) := by
  induction bs with
  | nil => simp [r3UpperFamily, r3LowerFamily, r3PrimeList, rosserSubsets_eq_sublists]
  | cons b bs ih =>
    rcases b with ⟨ps,t⟩
    constructor
    · exact prod_sublist (cut_sublist _ _) ih.1
    · intro s hs
      rcases List.mem_append.mp hs with h | h
      · exact prod_sublist (cut_sublist _ _) ih.2 s h
      · exact prod_sublist (layer_sublist _ _) ih.1 s h

private theorem r3Volume_list (ps : List ℕ) (g : ℕ → ℝ) (hn : ps.Nodup) :
    r3SieveVolume ps.toFinset g = rosserVolume g ps := List.prod_toFinset _ hn

private theorem r3Volume_append (g : ℕ → ℝ) (ps qs : List ℕ) :
    rosserVolume g (ps ++ qs) = rosserVolume g ps * rosserVolume g qs := by
  simp [rosserVolume]

private theorem r3Volume_nonneg (ps : List ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ ps, g p ≤ 1) :
    0 ≤ rosserVolume g ps := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact sub_nonneg.mpr (hg _ hp)

private theorem r3odd_sign (t : ℕ) : (-1:ℝ)^(2*t+1) = -1 := by
  rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]

theorem r3Families_sandwich (small : List ℕ) (bs : List (List ℕ × ℕ)) (g : ℕ → ℝ)
    (hn : ∀ b ∈ bs, b.1.Nodup)
    (hg : ∀ p ∈ r3PrimeList small bs, 0 ≤ g p ∧ g p ≤ 1) :
    r3Value g (r3LowerFamily small bs) ≤ rosserVolume g (r3PrimeList small bs) ∧
    rosserVolume g (r3PrimeList small bs) ≤ r3Value g (r3UpperFamily small bs) := by
  induction bs with
  | nil => simp [r3LowerFamily, r3UpperFamily, r3PrimeList, r3Exact_value]
  | cons b bs ih =>
    rcases b with ⟨ps,t⟩
    have hps := hn (ps,t) (by simp)
    have hgp : ∀ p ∈ ps.toFinset, 0 ≤ g p ∧ g p ≤ 1 := fun p h =>
      hg _ (List.mem_append.mpr (Or.inl (List.mem_toFinset.mp h)))
    have hgt : ∀ p ∈ r3PrimeList small bs, 0 ≤ g p ∧ g p ≤ 1 := fun p h =>
      hg _ (List.mem_append.mpr (Or.inr h))
    obtain ⟨hl,hu⟩ := ih (fun a ha => hn a (List.mem_cons_of_mem _ ha)) hgt
    obtain ⟨hbp,hbu⟩ := r3Bonferroni_sandwich ps.toFinset g hgp t
    rw [r3Volume_list _ _ hps] at hbp hbu
    have hv := r3Volume_nonneg ps g (fun p h => (hgp p (List.mem_toFinset.mpr h)).2)
    have hvt := r3Volume_nonneg (r3PrimeList small bs) g (fun p h => (hgt p h).2)
    have hE := rosserMoment_nonneg ps.toFinset g (fun p h => (hgp p h).1) (2*t+1)
    simp only [r3LowerFamily, r3UpperFamily, r3PrimeList, r3Value_append, r3Value_product,
      r3CutTerms_value _ _ hps, r3LayerTerms_value _ _ hps, r3odd_sign,
      neg_one_mul, r3Volume_append]
    constructor
    · have diff : r3Bonferroni ps.toFinset g (2*t+1) =
          r3Bonferroni ps.toFinset g (2*t) - rosserMoment ps.toFinset g (2*t+1) := by
        simp [r3Bonferroni, pow_succ, pow_mul, sub_eq_add_neg]
      rw [diff] at hbp
      nlinarith [mul_le_mul_of_nonneg_left hl (hv.trans hbu),
        mul_le_mul_of_nonneg_left hu hE, mul_le_mul_of_nonneg_right hbp hvt]
    · exact mul_le_mul hbu hu hvt (hv.trans hbu)

noncomputable def r3DeficitList (bs : List (List ℕ × ℕ)) (g : ℕ → ℝ) : List (ℝ × ℝ) :=
  bs.map fun b => (r3UpperDeficit b.1.toFinset g b.2, r3LowerDeficit b.1.toFinset g b.2)

theorem r3Families_model (small : List ℕ) (bs : List (List ℕ × ℕ)) (g : ℕ → ℝ)
    (hn : ∀ b ∈ bs, b.1.Nodup) (hpos : ∀ b ∈ bs, 0 < r3SieveVolume b.1.toFinset g) :
    r3Value g (r3UpperFamily small bs) =
      rosserVolume g (r3PrimeList small bs) * r3RelativeUpper (r3DeficitList bs g) ∧
    r3Value g (r3LowerFamily small bs) =
      rosserVolume g (r3PrimeList small bs) * r3RelativeLower (r3DeficitList bs g) := by
  induction bs with
  | nil => simp [r3UpperFamily, r3LowerFamily, r3DeficitList, r3RelativeUpper, r3RelativeLower,
      r3PrimeList, r3Exact_value]
  | cons b bs ih =>
    rcases b with ⟨ps,t⟩
    have hd := hn (ps,t) (by simp)
    have hV := (hpos (ps,t) (by simp)).ne'
    obtain ⟨hu,hl⟩ := ih (fun b hb => hn b (List.mem_cons_of_mem _ hb))
      (fun b hb => hpos b (List.mem_cons_of_mem _ hb))
    have hq : r3Bonferroni ps.toFinset g (2*t+1) =
        r3Bonferroni ps.toFinset g (2*t) - rosserMoment ps.toFinset g (2*t+1) := by
      simp [r3Bonferroni, pow_succ, pow_mul, sub_eq_add_neg]
    simp only [r3UpperFamily, r3LowerFamily, r3Value_append, r3Value_product,
      r3CutTerms_value _ _ hd, r3LayerTerms_value _ _ hd, r3odd_sign,
      neg_one_mul, r3PrimeList, r3Volume_append, hu, hl]
    rw [← r3Volume_list _ _ hd]
    change _ = _ * ((1+r3UpperDeficit ps.toFinset g t)*r3RelativeUpper (r3DeficitList bs g)) ∧
      _ = _ * ((1+r3UpperDeficit ps.toFinset g t)*r3RelativeLower (r3DeficitList bs g) -
        (r3UpperDeficit ps.toFinset g t+r3LowerDeficit ps.toFinset g t)*r3RelativeUpper (r3DeficitList bs g))
    unfold r3UpperDeficit r3LowerDeficit
    rw [hq]
    constructor <;> field_simp [hV] <;> ring

end OnePlusThree

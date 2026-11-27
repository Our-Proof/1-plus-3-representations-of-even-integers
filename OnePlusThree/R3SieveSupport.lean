import OnePlusThree.R3SieveFamilies
import OnePlusThree.Moduli

namespace OnePlusThree

private theorem layer_spec (ps : List ℕ) (r : ℕ) : ∀ s ∈ r3LayerTerms ps r,
    s.Sublist ps ∧ s.length = r := by
  induction ps generalizing r with
  | nil => cases r <;> simp [r3LayerTerms]
  | cons p ps ih =>
    cases r with
    | zero => simp [r3LayerTerms]
    | succ r =>
      intro s hs
      rcases List.mem_append.mp hs with h | h
      · exact ⟨(ih _ _ h).1.cons p,(ih _ _ h).2⟩
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        exact ⟨(ih _ _ hx).1.cons_cons p,by simp [(ih _ _ hx).2]⟩

private theorem cut_spec (ps : List ℕ) (k : ℕ) : ∀ s ∈ r3CutTerms ps k,
    s.Sublist ps ∧ s.length ≤ k := by
  induction k with
  | zero => simp [r3CutTerms]
  | succ k ih =>
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact ⟨(ih _ h).1,(ih _ h).2.trans k.le_succ⟩
    · exact ⟨(layer_spec _ _ _ h).1,(layer_spec _ _ _ h).2.le⟩

private theorem layer_nodup (ps : List ℕ) (hn : ps.Nodup) (r : ℕ) : (r3LayerTerms ps r).Nodup := by
  induction ps generalizing r with
  | nil => cases r <;> simp [r3LayerTerms]
  | cons p ps ih =>
    obtain ⟨hnot,ht⟩ := List.nodup_cons.mp hn
    cases r with
    | zero => simp [r3LayerTerms]
    | succ r =>
      apply (ih ht (r+1)).append ((ih ht r).map (fun _ _ eq => (List.cons.inj eq).2))
      intro s hs hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact hnot ((layer_spec _ _ _ hs).1.subset (by simp))

private theorem cut_nodup (ps : List ℕ) (hn : ps.Nodup) (k : ℕ) : (r3CutTerms ps k).Nodup := by
  induction k with
  | zero => simp [r3CutTerms]
  | succ k ih =>
    apply ih.append (layer_nodup ps hn _)
    intro s h hz
    have h₁ := (cut_spec _ _ _ h).2
    have h₂ := (layer_spec _ _ _ hz).2
    omega

private theorem recover_left {ps qs x y : List ℕ} (hdis : ∀ p ∈ ps, p ∉ qs)
    (hx : x.Sublist ps) (hy : y.Sublist qs) :
    ((x++y).filter (fun p => decide (p ∈ ps))) = x := by
  rw [List.filter_append,List.filter_eq_self.mpr (fun p h => by simp [hx.subset h])]
  have he : y.filter (fun p => decide (p ∈ ps)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p h
    simp [show p ∉ ps from fun hp => hdis p hp (hy.subset h)]
  simp [he]

private theorem product_nodup {ps qs : List ℕ} (hdis : ∀ p ∈ ps, p ∉ qs)
    (f g : List (List ℕ)) (hf : f.Nodup) (hg : g.Nodup)
    (hs : ∀ x ∈ f, x.Sublist ps) (ht : ∀ y ∈ g, y.Sublist qs) :
    (r3FamilyProduct f g).Nodup := by
  induction f with
  | nil => simp [r3FamilyProduct]
  | cons x f ih =>
    obtain ⟨hnot,hf⟩ := List.nodup_cons.mp hf
    have hx := hs x (by simp)
    have hs' := fun a (ha : a ∈ f) => hs a (List.mem_cons_of_mem _ ha)
    apply (hg.map (fun a b eq => List.append_cancel_left eq)).append (ih hf hs')
    intro z hz hm
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp hm
    have e := congrArg (fun l : List ℕ => l.filter (fun p => decide (p ∈ ps))) eq
    rw [recover_left hdis (hs' _ ha) (ht _ hb), recover_left hdis hx (ht _ hy)] at e
    exact hnot (e ▸ ha)

theorem r3Families_nodup (small : List ℕ) (bs : List (List ℕ × ℕ))
    (hn : (r3PrimeList small bs).Nodup) :
    (r3UpperFamily small bs).Nodup ∧ (r3LowerFamily small bs).Nodup := by
  induction bs with
  | nil =>
    simp [r3UpperFamily,r3LowerFamily,rosserSubsets_eq_sublists]
    exact hn
  | cons b bs ih =>
    rcases b with ⟨ps,t⟩
    obtain ⟨hp,ht,hdis⟩ := List.nodup_append.mp hn
    have hdis' (p) (h : p ∈ ps) (h' : p ∈ r3PrimeList small bs) := hdis p h p h' rfl
    obtain ⟨hu,hl⟩ := ih ht
    obtain ⟨su,sl⟩ := r3Families_sublist small bs
    have sc := fun x (hx : x ∈ r3CutTerms ps (2*t)) => (cut_spec _ _ _ hx).1
    have se := fun x (hx : x ∈ r3LayerTerms ps (2*t+1)) => (layer_spec _ _ _ hx).1
    constructor
    · exact product_nodup hdis' _ _ (cut_nodup ps hp _) hu sc su
    · apply (product_nodup hdis' _ _ (cut_nodup ps hp _) hl sc sl).append
        (product_nodup hdis' _ _ (layer_nodup ps hp _) hu se su)
      intro z hz hz'
      obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hz
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      obtain ⟨c,hc,hm⟩ := List.mem_flatMap.mp hz'
      obtain ⟨d,hd,eq⟩ := List.mem_map.mp hm
      have e := congrArg (fun l : List ℕ => l.filter (fun p => decide (p ∈ ps))) eq
      rw [recover_left hdis' (se _ hc) (su _ hd),recover_left hdis' (sc _ ha) (sl _ hb)] at e
      have h₁ := (layer_spec _ _ _ hc).2
      have h₂ := (cut_spec _ _ _ ha).2
      rw [e] at h₁
      omega

private theorem map_unique {α β : Type} {f : α → β} (l : List α) (hn : (l.map f).Nodup)
    (x y : α) (hx : x ∈ l) (hy : y ∈ l) (he : f x = f y) : x=y := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    obtain ⟨hnot,hn⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hx with ex | ex
    · rcases List.mem_cons.mp hy with ey | ey
      · exact ex.trans ey.symm
      · have hm : f y ∈ l.map f := List.mem_map_of_mem ey
        rw [← he,ex] at hm
        exact (hnot hm).elim
    · rcases List.mem_cons.mp hy with ey | ey
      · have hm : f x ∈ l.map f := List.mem_map_of_mem ex
        rw [he,ey] at hm
        exact (hnot hm).elim
      · exact ih hn ex ey

private theorem divisor_nodup {ps : List ℕ} (hn : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime)
    (f : List (List ℕ)) (hF : f.Nodup) (hs : ∀ s ∈ f, s.Sublist ps) : (f.map List.prod).Nodup := by
  have h := sieve_sublist_products_nodup ps hn hp
  induction f with
  | nil => simp
  | cons s f ih =>
    obtain ⟨hnot,hh⟩ := List.nodup_cons.mp hF
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨t,ht,he⟩ := List.mem_map.mp hm
      have eq := map_unique _ h _ _ (List.mem_sublists'.mpr (hs t (List.mem_cons_of_mem _ ht)))
        (List.mem_sublists'.mpr (hs s (by simp))) he
      exact hnot (eq ▸ ht)
    · exact ih hh (fun t ht => hs t (List.mem_cons_of_mem _ ht))

/-- Distinct terms in either expanded polynomial give distinct squarefree divisors;
the number of terms equals its sum of absolute coefficients. -/
theorem r3Families_distinct_moduli (small : List ℕ) (bs : List (List ℕ × ℕ))
    (hn : (r3PrimeList small bs).Nodup) (hp : ∀ p ∈ r3PrimeList small bs, p.Prime) :
    ((r3UpperFamily small bs).map List.prod).Nodup ∧
    ((r3LowerFamily small bs).map List.prod).Nodup := by
  obtain ⟨hu,hl⟩ := r3Families_nodup small bs hn
  obtain ⟨su,sl⟩ := r3Families_sublist small bs
  exact ⟨divisor_nodup hn hp _ hu su,divisor_nodup hn hp _ hl sl⟩

/-- Signed coefficient of d after collecting all terms having the same modulus. -/
noncomputable def r3DivisorCoefficient (d : ℕ) : List (List ℕ) → ℝ
  | [] => 0
  | s::f => (if s.prod = d then (-1:ℝ)^s.length else 0) + r3DivisorCoefficient d f

private theorem coeff_abs (d : ℕ) (f : List (List ℕ)) (hn : (f.map List.prod).Nodup) :
    |r3DivisorCoefficient d f| = if d ∈ f.map List.prod then 1 else 0 := by
  induction f with
  | nil => simp [r3DivisorCoefficient]
  | cons s f ih =>
    obtain ⟨hnot,ht⟩ := List.nodup_cons.mp hn
    by_cases he : s.prod = d
    · subst d
      have h0 : r3DivisorCoefficient s.prod f = 0 :=
        abs_eq_zero.mp (by simpa only [ite_eq_right hnot] using ih ht)
      simp [r3DivisorCoefficient,h0]
    · simp [r3DivisorCoefficient,he,Ne.symm he,ih ht]

theorem r3_sum_abs_coefficients (f : List (List ℕ)) (hn : (f.map List.prod).Nodup) :
    (∑ d ∈ (f.map List.prod).toFinset, |r3DivisorCoefficient d f|) = f.length := by
  calc
    _ = ∑ _ ∈ (f.map List.prod).toFinset, (1:ℝ) := Finset.sum_congr rfl
      (fun d hd => (coeff_abs d f hn).trans (ite_eq_left (List.mem_toFinset.mp hd)))
    _ = _ := by simp [List.toFinset_card_of_nodup hn]

theorem r3Families_count_le_powerset (small : List ℕ) (bs : List (List ℕ × ℕ))
    (hn : (r3PrimeList small bs).Nodup) :
    (r3UpperFamily small bs).length ≤ 2^(r3PrimeList small bs).length ∧
    (r3LowerFamily small bs).length ≤ 2^(r3PrimeList small bs).length := by
  have bound (ps : List ℕ) (f : List (List ℕ)) (hf : f.Nodup) (hp : ∀ s ∈ f, s.Sublist ps) :
      f.length ≤ 2^ps.length := by
    have hsub : f.toFinset ⊆ ps.sublists'.toFinset := fun s h =>
      List.mem_toFinset.mpr (List.mem_sublists'.mpr (hp s (List.mem_toFinset.mp h)))
    calc
      _ = f.toFinset.card := (List.toFinset_card_of_nodup hf).symm
      _ ≤ ps.sublists'.toFinset.card := Finset.card_le_card hsub
      _ ≤ ps.sublists'.length := List.toFinset_card_le _
      _ = _ := List.length_sublists' _
  obtain ⟨hu,hl⟩ := r3Families_nodup small bs hn
  obtain ⟨su,sl⟩ := r3Families_sublist small bs
  exact ⟨bound _ _ hu su,bound _ _ hl sl⟩

end OnePlusThree

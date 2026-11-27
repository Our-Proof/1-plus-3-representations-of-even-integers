import OnePlusThree.R3SieveScore
import OnePlusThree.R3SieveSmall

namespace OnePlusThree

private theorem integer_test {p : ℕ} (hp : 0 < p) {v : ℝ} (hv : 0 < v) (j : ℕ) :
    (p:ℝ) < Real.exp (r3BlockRight (Real.log v) j) ↔ ((p^(3^j):ℕ):ℝ) < v := by
  rw [← Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr hp)]
  unfold r3BlockRight
  rw [lt_div_iff₀ (by positivity), ← Real.log_lt_log_iff (by positivity) hv, Nat.cast_pow, Real.log_pow]
  push_cast
  ring_nf

private theorem equal_blocks {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (he : ∀ m : ℕ, (m:ℝ)<u ↔ (m:ℝ)<v) (j : ℕ) :
    r3GeometricBlock (Real.log u) j = r3GeometricBlock (Real.log v) j := by
  have lower (x : ℝ) : Real.exp (r3BlockLeft x j) = max 41 (Real.exp (r3BlockRight x (j+1))) := by
    by_cases h : Real.log 41 ≤ r3BlockRight x (j+1)
    · have h' := Real.exp_le_exp.mpr h
      rw [Real.exp_log (by norm_num)] at h'
      simp [r3BlockLeft, max_eq_right h, max_eq_right h']
    · have h' := Real.exp_le_exp.mpr (le_of_not_ge h)
      rw [Real.exp_log (by norm_num)] at h'
      simp [r3BlockLeft, max_eq_left (le_of_not_ge h), max_eq_left h', Real.exp_log (by norm_num : (0:ℝ)<41)]
  ext p
  by_cases hp : 0 < p
  · simp only [mem_r3GeometricBlock,lower, ← not_lt (a := (p:ℝ)), lt_max_iff,
      integer_test hp hu, integer_test hp hv, he]
  · have hp' : p=0 := by omega
    simp [mem_r3GeometricBlock,hp']

/-- Every comparison with a prime or a prime power uses a strict upper endpoint. -/
theorem r3TrialCost_eq_of_integer_cuts {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (he : ∀ m : ℕ, (m:ℝ)<u ↔ (m:ℝ)<v) (L : ℝ) (q : ℕ) :
    r3TrialCost L q u = r3TrialCost L q v := by
  have hu' := zero_lt_one.trans_le hu
  have hv' := zero_lt_one.trans_le hv
  have hsmall : r3ExactSmall (Real.log u) = r3ExactSmall (Real.log v) := by
    unfold r3ExactSmall
    congr 1
    ext p
    simp [mem_oddPrimesBefore, Real.exp_log hu', Real.exp_log hv', lt_min_iff, he]
  let n := max (r3BlockCount (Real.log u)) (r3BlockCount (Real.log v))
  have hprefix : r3ChosenPrefix (Real.log u) n = r3ChosenPrefix (Real.log v) n := by
    simp only [r3ChosenPrefix, equal_blocks hu' hv' he]
  have huF := (r3ChosenPrefix_stable (m := n) (Real.log_nonneg hu) (le_max_left _ _)
    (r3BlockRight_final (Real.log u))).1
  have hvF := (r3ChosenPrefix_stable (m := n) (Real.log_nonneg hv) (le_max_right _ _)
    (r3BlockRight_final (Real.log v))).1
  have hF : r3UpperFamily (r3ExactSmall (Real.log u)) (r3ChosenBlocks (Real.log u)) =
      r3UpperFamily (r3ExactSmall (Real.log v)) (r3ChosenBlocks (Real.log v)) := by
    exact huF.symm.trans (by rw [hsmall,hprefix]; exact hvF)
  simp only [r3TrialCost, r3UpperCount, hF]

private noncomputable def candidates (z : ℝ) : Finset ℝ :=
  (Finset.Icc 2 ⌈z⌉₊).image (fun n : ℕ => min z (n:ℝ))

private theorem candidate_mem {x z : ℝ} (hx : x ∈ candidates z) (hz : 2 ≤ z) :
    x ∈ Set.Icc 2 z := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨le_min hz (by exact_mod_cast (Finset.mem_Icc.mp hk).1),min_le_left _ _⟩

private theorem candidate_right {x z : ℝ} (hx : x ∈ Set.Icc 2 z) :
    ∃ r ∈ candidates z, x ≤ r ∧ ∀ m : ℕ, (m:ℝ)<x ↔ (m:ℝ)<r := by
  have hlo : (2:ℝ) ≤ ⌈x⌉₊ := hx.1.trans (Nat.le_ceil x)
  refine ⟨min z (⌈x⌉₊:ℝ),Finset.mem_image.mpr
    ⟨⌈x⌉₊,Finset.mem_Icc.mpr ⟨by exact_mod_cast hlo,Nat.ceil_mono hx.2⟩,rfl⟩,
    le_min hx.2 (Nat.le_ceil x),?_⟩
  intro m
  constructor
  · intro h
    exact h.trans_le (le_min hx.2 (Nat.le_ceil x))
  · intro h
    have h' : (m:ℝ) < ⌈x⌉₊ := h.trans_le (min_le_right _ _)
    exact Nat.lt_ceil.mp (by exact_mod_cast h')

/-- The continuous trial interval has a greatest minimizing argument.  The finite
candidate set consists of integer right endpoints and the endpoint z. -/
theorem r3_largest_minimizer (L : ℝ) (q : ℕ) {z : ℝ} (hz : 2 ≤ z) :
    ∃ v ∈ Set.Icc 2 z, (∀ x ∈ Set.Icc 2 z, r3TrialCost L q v ≤ r3TrialCost L q x) ∧
      ∀ x ∈ Set.Icc 2 z, r3TrialCost L q x = r3TrialCost L q v → x ≤ v := by
  classical
  let S := candidates z
  obtain ⟨t,ht,_,_⟩ := candidate_right (show (2:ℝ) ∈ Set.Icc 2 z from ⟨le_rfl,hz⟩)
  let costs := S.image (r3TrialCost L q)
  have hcosts : costs.Nonempty := ⟨_,Finset.mem_image_of_mem _ ht⟩
  let c := costs.min' hcosts
  obtain ⟨k,hk,hkc⟩ := Finset.mem_image.mp (costs.min'_mem hcosts)
  let minimizers := S.filter (fun x => r3TrialCost L q x = c)
  have hm : minimizers.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨hk,hkc⟩⟩
  let v := minimizers.max' hm
  obtain ⟨hvc,hv⟩ := Finset.mem_filter.mp (minimizers.max'_mem hm)
  refine ⟨v,candidate_mem hvc hz,?_,?_⟩
  · intro x hx
    obtain ⟨r,hr,_,hr'⟩ := candidate_right hx
    rw [hv,r3TrialCost_eq_of_integer_cuts (by linarith [hx.1]) (by linarith [(candidate_mem hr hz).1]) hr']
    exact costs.min'_le _ (Finset.mem_image_of_mem _ hr)
  · intro x hx he
    obtain ⟨r,hr,hxr,hr'⟩ := candidate_right hx
    apply hxr.trans (minimizers.le_max' _ ?_)
    apply Finset.mem_filter.mpr
    refine ⟨hr,?_⟩
    rw [← r3TrialCost_eq_of_integer_cuts (by linarith [hx.1]) (by linarith [(candidate_mem hr hz).1]) hr',he,hv]

noncomputable def r3BestCutoff (L : ℝ) (q : ℕ) {z : ℝ} (hz : 2 ≤ z) : ℝ :=
  Classical.choose (r3_largest_minimizer L q hz)

theorem r3BestCutoff_spec (L : ℝ) (q : ℕ) {z : ℝ} (hz : 2 ≤ z) :
    r3BestCutoff L q hz ∈ Set.Icc 2 z ∧
      (∀ x ∈ Set.Icc 2 z, r3TrialCost L q (r3BestCutoff L q hz) ≤ r3TrialCost L q x) ∧
        ∀ x ∈ Set.Icc 2 z, r3TrialCost L q x = r3TrialCost L q (r3BestCutoff L q hz) →
          x ≤ r3BestCutoff L q hz := Classical.choose_spec (r3_largest_minimizer L q hz)

theorem r3_optimal_penalty_le {L z y : ℝ} (hz : 2 ≤ z) (hy : 1 < y)
    (trial : ℕ → ℝ) (ht : ∀ q ∈ oddSievePrimesBelow y \ oddSievePrimesBelow z, trial q ∈ Set.Icc 2 z) :
    (∑ q ∈ oddSievePrimesBelow y \ oddSievePrimesBelow z, (1-Real.log q/Real.log y)*
      r3TrialCost L q (r3BestCutoff L q hz)) ≤
    ∑ q ∈ oddSievePrimesBelow y \ oddSievePrimesBelow z, (1-Real.log q/Real.log y)*r3TrialCost L q (trial q) := by
  apply Finset.sum_le_sum
  intro q hq
  apply mul_le_mul_of_nonneg_left ((r3BestCutoff_spec L q hz).2.1 _ (ht q hq))
  obtain ⟨hqp,hp,_⟩ := mem_oddSievePrimesBelow.mp (Finset.mem_sdiff.mp hq).1
  exact sub_nonneg.mpr ((div_le_one (Real.log_pos hy)).mpr (Real.log_le_log (Nat.cast_pos.mpr hp.pos) hqp.le))

theorem r3_optimal_weighted_score {N : ℕ} {z y parameter : ℝ} (hN : 0 < (N:ℝ))
    (heven : Even N) (hL : 42.83 ≤ Real.log N) (hAP : PaperProgressionEstimate N)
    (hz : 2 ≤ z) (hzy : z ≤ y) (hy : 1 < y) (hparam : 0 < parameter) :
    tailSieveVolume z*r3LowerCoefficient (Real.log z) -
      0.54*Real.log N*Real.exp (-Real.log N/2)*r3LowerCount (Real.log z) -
      (∑ q ∈ oddSievePrimesBelow y \ oddSievePrimesBelow z, (1-Real.log q/Real.log y)*
        r3TrialCost (Real.log N) q (r3BestCutoff (Real.log N) q hz))/parameter ≤
    paperRichertWeight N (∏ p ∈ oddSievePrimesBelow z, p)
      (oddSievePrimesBelow y \ oddSievePrimesBelow z) y parameter / (N/2) := by
  apply r3_weighted_trial_score hN heven hL hAP (by linarith) hzy hy hparam
  intro q _
  have h := (r3BestCutoff_spec (Real.log N) q hz).1
  exact ⟨by linarith [h.1],h.2⟩

end OnePlusThree

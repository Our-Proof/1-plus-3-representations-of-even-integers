import OnePlusThree.PrimeBins

namespace OnePlusThree

/-- Error in (3.3), with logarithmic endpoints. -/
noncomputable abbrev r3PrimeEta (a b : ℝ) : ℝ :=
  (Real.exp (-a/4)/a + Real.exp (-b/4)/b)/2 + 0.051 * Real.exp (-a/2) * (5/a + 2/a^2)

/-- The complete right side of the weighted prime inequality (3.4). -/
noncomputable abbrev r3PrimeW (a b : ℝ) : ℝ :=
  Real.log (b/a) - 1 + a/b + Real.exp (-a/4) * (1/a-1/b)/2 +
    0.051 * Real.exp (-a/2) * (5*(1/a-1/b)+2/a^2) + (1-a/b)/(Real.exp a-1)

/-- Upper bound for the ratio of sieve volumes in logarithmic coordinates. -/
noncomputable abbrev r3PrimeVolumeBound (a b : ℝ) : ℝ :=
  (b/a) * Real.exp (r3PrimeEta a b + 2/(Real.exp a-2))

/-- All primes in the closed log interval; every endpoint convention is a subset. -/
noncomputable abbrev r3PrimeBin (a b : ℝ) : Finset ℕ :=
  (primesThroughReal (Real.exp b)).filter (fun p : ℕ => Real.exp a ≤ (p:ℝ))

theorem mem_r3PrimeBin {p : ℕ} {a b : ℝ} :
    p ∈ r3PrimeBin a b ↔ p.Prime ∧ Real.exp a ≤ (p:ℝ) ∧ (p:ℝ) ≤ Real.exp b := by
  simp only [r3PrimeBin, Finset.mem_filter, mem_primesThroughReal]
  tauto

/-- Conversion from a reciprocal-prime estimate to a density estimate. -/
theorem r3PrimeG_of_mass {a b : ℝ} (s : Finset ℕ) (hs : s ⊆ r3PrimeBin a b)
    (ha : Real.log 40 ≤ a)
    (hmass : (∑ p ∈ s, 1 / (p : ℝ)) ≤ Real.log (b/a) + r3PrimeEta a b) :
    (∑ p ∈ s, 1 / ((p : ℝ)-1)) ≤ Real.log (b/a) + r3PrimeEta a b + 1/(Real.exp a-1) := by
  have h40 : 40 ≤ Real.exp a := (Real.log_le_iff_le_exp (by norm_num)).mp ha
  exact ((reciprocal_sieve_bin_bounds s (by linarith : 1 < Real.exp a)
    fun p hp => (mem_r3PrimeBin.mp (hs hp)).2.1).2).trans (add_le_add_left hmass _)

/-- The correction from the weight 1/p to g(p) costs at most the maximum
of the linear cutoff times the telescoping unweighted correction. -/
theorem r3PrimeWeighted_of_reciprocal {a b : ℝ} (s : Finset ℕ) (hs : s ⊆ r3PrimeBin a b)
    (ha : Real.log 40 ≤ a) (hab : a < b)
    (hweighted : (∑ p ∈ s, (1 - Real.log (p:ℝ)/b) / (p:ℝ)) ≤
      r3PrimeW a b - (1-a/b)/(Real.exp a-1)) :
    (∑ p ∈ s, (1 - Real.log (p:ℝ)/b) / ((p:ℝ)-1)) ≤ r3PrimeW a b := by
  have h40 : 40 ≤ Real.exp a := (Real.log_le_iff_le_exp (by norm_num)).mp ha
  have hb : 0 < b := (Real.log_pos (by norm_num : (1:ℝ) < 40)).trans_le (ha.trans hab.le)
  have hdiff := (reciprocal_sieve_bin_bounds s (by linarith : 1 < Real.exp a)
    fun p hp => (mem_r3PrimeBin.mp (hs hp)).2.1).2
  have hcorr :
      (∑ p ∈ s, ((1-Real.log (p:ℝ)/b)/((p:ℝ)-1) - (1-Real.log (p:ℝ)/b)/(p:ℝ)))
      ≤ (1-a/b) * ∑ p ∈ s, (1/((p:ℝ)-1) - 1/(p:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨_, hleft, _⟩ := mem_r3PrimeBin.mp (hs hp)
    have hp' : 0 < (p:ℝ) := (Real.exp_pos a).trans_le hleft
    have hd := one_div_le_one_div_of_le (by linarith : 0 < (p:ℝ)-1)
      (by linarith : (p:ℝ)-1 ≤ (p:ℝ))
    have hw := div_le_div_of_nonneg_right ((Real.le_log_iff_exp_le hp').mpr hleft) hb.le
    convert mul_le_mul_of_nonneg_right (sub_le_sub_left hw 1) (sub_nonneg.mpr hd) using 1
    ring
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hcorr
  have hd := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hdiff)
    (sub_nonneg.mpr ((div_le_one hb).mpr hab.le))
  have hfinal := hcorr.trans hd
  rw [show (1-a/b) * (1/(Real.exp a-1)) = (1-a/b)/(Real.exp a-1) by ring] at hfinal
  linarith

/-- At p > 2 the logarithm of the inverse sieve factor is at most
1/(p-2).  Its excess over 1/p is majorized by a telescoping difference. -/
theorem r3LogPrimeCorrection (s : Finset ℕ) {A : ℝ} (hA : 2 < A)
    (hs : ∀ p ∈ s, A ≤ (p:ℝ)) :
    (∑ p ∈ s, -Real.log (1-1/((p:ℝ)-1))) ≤ (∑ p ∈ s, 1/(p:ℝ)) + 2/(A-2) := by
  let K := max ⌈A⌉₊ (s.sup id + 1)
  have hK : ⌈A⌉₊ ≤ K := le_max_left _ _
  have hk : s ⊆ Finset.Ico ⌈A⌉₊ K := by
    intro p hp
    exact Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr (hs p hp),
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hp)) (le_max_right _ _)⟩
  have step (p : ℕ) (hp : A ≤ (p:ℝ)) :
      -Real.log (1-1/((p:ℝ)-1)) - 1/(p:ℝ) ≤ 2/((p:ℝ)-2) - 2/((p:ℝ)-1) := by
    have h₀ : 0 < (p:ℝ) := by linarith
    have h₁ : 0 < (p:ℝ)-1 := by linarith
    have h₂ : 0 < (p:ℝ)-2 := by linarith
    have hid : (1 - 1/((p:ℝ)-1))⁻¹ = 1 + 1/((p:ℝ)-2) := by
      rw [show 1 - 1/((p:ℝ)-1) = ((p:ℝ)-2)/((p:ℝ)-1) by field_simp [h₁.ne']; ring, inv_div]
      field_simp [h₂.ne']
      ring
    rw [← Real.log_inv, hid]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1/((p:ℝ)-2))
    have htel : 1/((p:ℝ)-2) - 1/(p:ℝ) ≤ 2/((p:ℝ)-2) - 2/((p:ℝ)-1) := by
      field_simp
      nlinarith
    linarith
  apply sub_le_iff_le_add'.mp
  rw [← Finset.sum_sub_distrib]
  let f : ℕ → ℝ := fun n => -(2/((n:ℝ)-2))
  have hd (p : ℕ) : f (p+1) - f p = 2/((p:ℝ)-2) - 2/((p:ℝ)-1) := by
    dsimp [f]
    push_cast
    rw [show (p:ℝ)+1-2 = (p:ℝ)-1 by ring]
    ring
  calc
    _ ≤ ∑ p ∈ s, (f (p+1)-f p) := Finset.sum_le_sum fun p hp => by rw [hd]; exact step p (hs p hp)
    _ ≤ ∑ p ∈ Finset.Ico ⌈A⌉₊ K, (f (p+1)-f p) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hk
      intro p hp _
      have hp' := Nat.ceil_le.mp (Finset.mem_Ico.mp hp).1
      rw [hd]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
    _ = f K - f ⌈A⌉₊ := Finset.sum_Ico_sub f hK
    _ ≤ _ := by
      have hceil := Nat.le_ceil A
      have hK' : (⌈A⌉₊:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
      have hnonneg : 0 ≤ 2/((K:ℝ)-2) := div_nonneg (by norm_num) (by linarith)
      have hbound := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
        (by linarith : 0 < A-2) (by linarith : A-2 ≤ (⌈A⌉₊:ℝ)-2)
      dsimp [f]
      linarith

theorem r3PrimeLog_of_mass {a b : ℝ} (s : Finset ℕ) (hs : s ⊆ r3PrimeBin a b)
    (ha : Real.log 40 ≤ a)
    (hmass : (∑ p ∈ s, 1 / (p : ℝ)) ≤ Real.log (b/a) + r3PrimeEta a b) :
    (∑ p ∈ s, -Real.log (1-1/((p:ℝ)-1))) ≤
      Real.log (b/a) + r3PrimeEta a b + 2/(Real.exp a-2) := by
  have h40 : 40 ≤ Real.exp a := (Real.log_le_iff_le_exp (by norm_num)).mp ha
  exact (r3LogPrimeCorrection s (by linarith : 2 < Real.exp a)
    fun p hp => (mem_r3PrimeBin.mp (hs hp)).2.1).trans (add_le_add_left hmass _)

/-- The strict-cutoff volume quotient reduces to the logarithmic prime sum
on the half-open interval contained in the closed bin. -/
theorem r3PrimeVolumeRatio_of_mass {a b : ℝ} (ha : Real.log 40 ≤ a) (hab : a < b)
    (hmass : (∑ p ∈ r3PrimeBin a b, 1/(p:ℝ)) ≤ Real.log (b/a) + r3PrimeEta a b) :
    tailSieveVolume (Real.exp a) / tailSieveVolume (Real.exp b) ≤ r3PrimeVolumeBound a b := by
  classical
  let s := oddPrimesBefore (Real.exp b) \ oddPrimesBefore (Real.exp a)
  have hsub : oddPrimesBefore (Real.exp a) ⊆ oddPrimesBefore (Real.exp b) := by
    intro p hp
    obtain ⟨hlt, hprime, hodd⟩ := mem_oddPrimesBefore.mp hp
    exact mem_oddPrimesBefore.mpr ⟨hlt.trans (Real.exp_lt_exp.mpr hab), hprime, hodd⟩
  have hs : s ⊆ r3PrimeBin a b := by
    intro p hp
    obtain ⟨hp, hnot⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hlt, hprime, hodd⟩ := mem_oddPrimesBefore.mp hp
    exact mem_r3PrimeBin.mpr ⟨hprime, le_of_not_gt fun h => hnot
      (mem_oddPrimesBefore.mpr ⟨h,hprime,hodd⟩), hlt.le⟩
  have hmass' := (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun p _ _ => show 0 ≤ 1/(p:ℝ) by positivity)).trans hmass
  have hlog := r3PrimeLog_of_mass s hs ha hmass'
  have heq : (∏ p ∈ s, (1-1/((p:ℝ)-1))) * tailSieveVolume (Real.exp a) =
      tailSieveVolume (Real.exp b) := Finset.prod_sdiff hsub
  have hpos : ∀ p ∈ s, 0 < 1-1/((p:ℝ)-1) := by
    intro p hp
    have h40 : 40 ≤ Real.exp a := (Real.log_le_iff_le_exp (by norm_num)).mp ha
    have hp' := (mem_r3PrimeBin.mp (hs hp)).2.1
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  rw [Finset.sum_neg_distrib, ← Real.log_prod (fun p hp => (hpos p hp).ne')] at hlog
  have ha' := (Real.log_pos (by norm_num : (1:ℝ) < 40)).trans_le ha
  have hdiv : 0 < b/a := div_pos (ha'.trans hab) ha'
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_neg, Real.exp_log (Finset.prod_pos hpos), add_assoc, Real.exp_add,
    Real.exp_log hdiv] at he
  rw [← heq]
  convert he using 1
  field_simp [(Finset.prod_pos hpos).ne', (tailSieveVolume_pos _).ne']

end OnePlusThree

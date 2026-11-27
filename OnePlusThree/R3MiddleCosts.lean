import OnePlusThree.R3MiddleTrials

namespace OnePlusThree

/-- Both count majorants decrease when s, b and s/b increase. The
second majorant is selected only after its logarithmic threshold. -/
theorem r3Middle_C_decreases {s S b B : ℝ} (hs : 0 < s) (hsS : s ≤ S)
    (hb : 0 < b) (hbB : b ≤ B) (hSB : S ≤ B) (hrelative : s/b ≤ S/B) :
    r3MiddleC S B ≤ r3MiddleC s b := by
  have hS := hs.trans_le hsS
  have hB := hb.trans_le hbB
  have invB := one_div_le_one_div_of_le hb hbB
  have first : 0.164*(1+(1-S)/B)+256*Real.exp (-S) ≤
      0.164*(1+(1-s)/b)+256*Real.exp (-s) := by
    have h := Real.exp_le_exp.mpr (neg_le_neg hsS)
    rw [sub_div,sub_div]
    linarith only [hrelative,invB,h]
  have t2 : 2/B ≤ 2/b := div_le_div_of_nonneg_left (by norm_num) hb hbB
  have invS : 2/S ≤ 2/s := div_le_div_of_nonneg_left (by norm_num) hs hsS
  have f0 : 0 ≤ 1-S/B+2/B := by
    have := (div_le_one hB).mpr hSB
    positivity
  have second := mul_le_mul invS (show 1-S/B+2/B ≤ 1-s/b+2/b by linarith only [hrelative,t2])
    f0 (by positivity)
  have tail : Real.exp (-S/2)/B ≤ Real.exp (-s/2)/b :=
    div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) hb hbB
  unfold r3MiddleC
  split <;> split
  · exact min_le_min first (add_le_add second tail)
  · exact (min_le_left _ _).trans first
  · exfalso; linarith
  · exact first

/-- The reciprocal-prime excess decreases in both logarithmic endpoints. -/
theorem r3Middle_eta_decreases {s S b B : ℝ} (hs : 0 < s) (hsS : s ≤ S)
    (hb : 0 < b) (hbB : b ≤ B) : r3PrimeEta S B ≤ r3PrimeEta s b := by
  have term {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) :
      Real.exp (-x/4)/x ≤ Real.exp (-a/4)/a :=
    div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) ha hax
  have hd := add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 5) hs hsS)
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (sq_pos_of_pos hs) (pow_le_pow_left₀ hs.le hsS 2))
  have hS := hs.trans_le hsS
  have prod := mul_le_mul (Real.exp_le_exp.mpr (show -S/2 ≤ -s/2 by linarith)) hd
    (by positivity) (Real.exp_pos _).le
  unfold r3PrimeEta
  linarith only [term hs hsS,term hb hbB,prod]

/-- L² exp(-cL) increases up to the critical point 2/c, and
decreases thereafter. -/
theorem r3Middle_exp_square_mono {c A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hc : 0 ≤ c) (hB : c*B ≤ 2) :
    A^2*Real.exp (-c*A) ≤ B^2*Real.exp (-c*B) := by
  let f := fun x : ℝ => x^2*Real.exp (-c*x)
  have hd (x : ℝ) : HasDerivAt f (x*(2-c*x)*Real.exp (-c*x)) x := by
    unfold f
    convert ((hasDerivAt_pow 2 x).mul (((hasDerivAt_id x).const_mul (-c)).exp)) using 1
    · ext y
      simp [mul_comm]
    · simp
      ring
  have hmono : MonotoneOn f (Set.Icc A B) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · intro x _
      exact (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      have h := interior_subset hx
      rw [(hd x).deriv]
      exact mul_nonneg (mul_nonneg (hA.trans h.1)
        (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left h.2 hc).trans hB))) (Real.exp_pos _).le
  exact hmono ⟨le_rfl,hAB⟩ ⟨hAB,le_rfl⟩ hAB

theorem r3Middle_exp_square_anti {c A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hc : 0 ≤ c) (hcrit : 2 ≤ c*A) :
    B^2*Real.exp (-c*B) ≤ A^2*Real.exp (-c*A) := by
  let f := fun x : ℝ => x^2*Real.exp (-c*x)
  have hd (x : ℝ) : HasDerivAt f (x*(2-c*x)*Real.exp (-c*x)) x := by
    unfold f
    convert ((hasDerivAt_pow 2 x).mul (((hasDerivAt_id x).const_mul (-c)).exp)) using 1
    · ext y
      simp [mul_comm]
    · simp
      ring
  have hmono : AntitoneOn f (Set.Icc A B) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · intro x _
      exact (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      have h := interior_subset hx
      rw [(hd x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hA.trans h.1)
        (sub_nonpos.mpr (hcrit.trans (mul_le_mul_of_nonneg_left h.1 hc)))) (Real.exp_pos _).le
  exact hmono ⟨le_rfl,hAB⟩ ⟨hAB,le_rfl⟩ hAB

end OnePlusThree

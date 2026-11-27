import OnePlusThree.R3MiddleDefs

open scoped BigOperators
namespace OnePlusThree

/-- The expression x−1−log x decreases until x=1. -/
theorem r3Middle_log_kernel {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    y - 1 - Real.log y ≤ x - 1 - Real.log x := by
  have hyp := hx.trans_le hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hx hyp)
  rw [Real.log_div hx.ne' hyp.ne'] at h
  have hr : x/y-1 ≤ x-y := by
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hyp).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hy)]
  linarith

/-- W decreases under simultaneous growth of s and of the fraction s/b. -/
theorem r3Middle_W_decreases {s S b B : ℝ} (hs : 0 < s) (hsS : s ≤ S)
    (hb : 0 < b) (hB : 0 < B) (hsb : s ≤ b) (hSB : S ≤ B)
    (hrelative : s/b ≤ S/B) : r3PrimeW S B ≤ r3PrimeW s b := by
  have hS := hs.trans_le hsS
  have hsb' : s/b ≤ 1 := (div_le_one hb).mpr hsb
  have hSB' : S/B ≤ 1 := (div_le_one hB).mpr hSB
  have hinv : 1/S ≤ 1/s := one_div_le_one_div_of_le hs hsS
  have diff (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 1/x-1/y = (1-x/y)*(1/x) := by
    field_simp
  have hdiff : 1/S-1/B ≤ 1/s-1/b := by
    rw [diff _ _ hS hB,diff _ _ hs hb]
    exact mul_le_mul (sub_le_sub_left hrelative 1) hinv (by positivity) (sub_nonneg.mpr hsb')
  have hdpos : 0 ≤ 1/S-1/B := sub_nonneg.mpr (one_div_le_one_div_of_le hS hSB)
  have hquad : 2/S^2 ≤ 2/s^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hs.le hsS 2)
  have h1 : Real.log (B/S)-1+S/B ≤ Real.log (b/s)-1+s/b := by
    have h := r3Middle_log_kernel (div_pos hs hb) hrelative hSB'
    rw [Real.log_div hs.ne' hb.ne', Real.log_div hS.ne' hB.ne'] at h
    rw [Real.log_div hB.ne' hS.ne', Real.log_div hb.ne' hs.ne']
    linarith
  have h2 := mul_le_mul (Real.exp_le_exp.mpr (show -S/4 ≤ -s/4 by linarith))
    hdiff hdpos (Real.exp_pos _).le
  have h3 := mul_le_mul (Real.exp_le_exp.mpr (show -S/2 ≤ -s/2 by linarith))
    (add_le_add (mul_le_mul_of_nonneg_left hdiff (by norm_num : (0:ℝ) ≤ 5)) hquad)
    (by positivity : 0 ≤ 5*(1/S-1/B)+2/S^2) (Real.exp_pos _).le
  have hed : 0 < Real.exp s-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
  have her : 1/(Real.exp S-1) ≤ 1/(Real.exp s-1) := one_div_le_one_div_of_le hed
    (sub_le_sub_right (Real.exp_le_exp.mpr hsS) 1)
  have h4 := mul_le_mul (sub_le_sub_left hrelative 1) her
    (one_div_nonneg.mpr (sub_nonneg.mpr (Real.one_lt_exp_iff.mpr hS).le)) (sub_nonneg.mpr hsb')
  rw [← div_eq_mul_one_div,← div_eq_mul_one_div] at h4
  unfold r3PrimeW
  linarith only [h1,h2,h3,h4]

/-- Five trial coefficients assemble by a finite summation by parts.
The inputs are the nonnegative coefficient increments and the five tail masses. -/
theorem r3Middle_five_tails {g1 g2 g3 g4 g5 x1 x2 x3 x4 x5 w0 w1 w2 w3 w4 : ℝ}
    (hg1 : 0 ≤ g1) (hg2 : g1 ≤ g2) (hg3 : g2 ≤ g3) (hg4 : g3 ≤ g4) (hg5 : g4 ≤ g5)
    (hw0 : x1+x2+x3+x4+x5 ≤ w0) (hw1 : x2+x3+x4+x5 ≤ w1)
    (hw2 : x3+x4+x5 ≤ w2) (hw3 : x4+x5 ≤ w3) (hw4 : x5 ≤ w4) :
    g1*x1 + g2*x2 + g3*x3 + g4*x4 + g5*x5 ≤
      g1*w0 + (g2-g1)*w1 + (g3-g2)*w2 + (g4-g3)*w3 + (g5-g4)*w4 := by
  nlinarith only [mul_le_mul_of_nonneg_left hw0 hg1,
    mul_le_mul_of_nonneg_left hw1 (sub_nonneg.mpr hg2),
    mul_le_mul_of_nonneg_left hw2 (sub_nonneg.mpr hg3),
    mul_le_mul_of_nonneg_left hw3 (sub_nonneg.mpr hg4),
    mul_le_mul_of_nonneg_left hw4 (sub_nonneg.mpr hg5)]

theorem r3Middle_prefix_ordered (g : R3Five ℝ) :
    let t := g.prefixMax
    t.first ≤ t.second ∧ t.second ≤ t.third ∧ t.third ≤ t.fourth ∧ t.fourth ≤ t.fifth :=
  ⟨le_max_left _ _,le_max_left _ _,le_max_left _ _,le_max_left _ _⟩

end OnePlusThree

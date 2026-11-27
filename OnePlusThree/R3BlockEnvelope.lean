import OnePlusThree.R3PrimeMassDefs
import OnePlusThree.R3Scalar
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set
namespace OnePlusThree

theorem r3_block_eta_antitone {a A b B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : a ≤ A) (hB : b ≤ B) :
    r3PrimeEta A B ≤ r3PrimeEta a b := by
  unfold r3PrimeEta
  have : 0 < A := ha.trans_le hA
  have : 0 < B := hb.trans_le hB
  gcongr

theorem r3_block_end_increasing :
    MonotoneOn (fun x : ℝ => Real.log x + Real.exp (-x/4)/(2*x)) (Ici 3) := by
  let slope (x : ℝ) := 1/x +
    (Real.exp (-x/4)*(-1/4)*(2*x)-Real.exp (-x/4)*2)/(2*x)^2
  have hd {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun t : ℝ => Real.log t + Real.exp (-t/4)/(2*t)) (slope x) x := by
    convert (Real.hasDerivAt_log hx.ne').add
      (((hasDerivAt_id x).neg.div_const 4).exp.div ((hasDerivAt_id x).const_mul 2)
        (mul_ne_zero (by norm_num) hx.ne')) using 1
    all_goals try funext t
    all_goals dsimp [slope, Pi.add_apply, Pi.div_apply, Pi.neg_apply]
    all_goals ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := slope) (convex_Ici 3)
  · exact fun x hx => (hd (lt_of_lt_of_le (by norm_num : (0:ℝ)<3) hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (hd (by linarith [show 3 < x from hx])).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have h3 : 3 < x := hx
    have hx' : 0 < x := by linarith
    have hex : Real.exp (-x/4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hex (show 0 ≤ x+4 by linarith)
    rw [neg_div] at hmul
    dsimp [slope]
    field_simp [hx'.ne']
    nlinarith only [hmul, h3]

/-- Increasing the right endpoint to R times the actual left endpoint,
then decreasing the left endpoint to A, bounds each corrected prime sum. -/
theorem r3_block_interval_envelope {a b A R c t : ℝ} (hA : 3 ≤ A) (ha : A ≤ a)
    (hab : a ≤ b) (hb : b ≤ R*a) (hR : 1 ≤ R) (hc : 0 ≤ c) (ht : t ≤ 2) :
    Real.log (b/a) + r3PrimeEta a b + c/(Real.exp a-t) ≤
      Real.log R + r3PrimeEta A (R*A) + c/(Real.exp A-t) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hA0 : 0 < A := by linarith
  have hR0 : 0 < R := by linarith
  have hR' : 3 ≤ R*a := (hA.trans ha).trans (hab.trans hb)
  have h := r3_block_end_increasing (show 3 ≤ b by linarith) hR' hb
  have hlog : Real.log (b/a) + r3PrimeEta a b ≤ Real.log R + r3PrimeEta a (R*a) := by
    rw [Real.log_div hb0.ne' ha0.ne']
    dsimp only at h
    rw [Real.log_mul hR0.ne' ha0.ne'] at h
    have denom (x : ℝ) : Real.exp (-x/4)/(2*x) = Real.exp (-x/4)/x/2 := by
      rw [div_div, mul_comm x 2]
    rw [denom, denom] at h
    unfold r3PrimeEta
    linarith only [h]
  have he := r3_block_eta_antitone hA0 (mul_pos hR0 hA0) ha (mul_le_mul_of_nonneg_left ha hR0.le)
  have hex : 0 < Real.exp A - t := by linarith [Real.add_one_le_exp A]
  have hcor := div_le_div_of_nonneg_left hc hex
    (sub_le_sub_right (Real.exp_le_exp.mpr ha) t)
  linarith only [hlog, he, hcor]

noncomputable abbrev r3BlockMassCap (a R : ℝ) : ℝ :=
  Real.log R + r3PrimeEta a (R*a) + 1/(Real.exp a-1)

noncomputable abbrev r3BlockLogCap (a R : ℝ) : ℝ :=
  Real.log R + r3PrimeEta a (R*a) + 2/(Real.exp a-2)

theorem r3_block_endpoint_general :
    r3BlockMassCap 3.7 3 < 1.193 ∧ 0.295 < Real.exp (-r3BlockLogCap 3.7 3) := by
  unfold r3BlockMassCap r3BlockLogCap r3PrimeEta
  constructor <;> r3_decimal <;> ring

theorem r3_block_endpoint_large :
    r3BlockMassCap (25/3) 3 < 1.107 ∧ 0.330 < Real.exp (-r3BlockLogCap (25/3) 3) ∧
    1/(Real.exp (25/3)-1) < 0.00025 := by
  unfold r3BlockMassCap r3BlockLogCap r3PrimeEta
  refine ⟨?_, ?_, ?_⟩ <;> r3_decimal <;> ring

theorem r3_block_endpoint_second :
    r3BlockMassCap 3.7 (25/(3*3.7)) < 0.96 ∧
    0.374 < Real.exp (-r3BlockLogCap 3.7 (25/(3*3.7))) := by
  unfold r3BlockMassCap r3BlockLogCap r3PrimeEta
  constructor <;> r3_decimal <;> ring

theorem r3_block_endpoint_six :
    r3BlockMassCap 3.7 (6/3.7) < 0.63 ∧
    0.51 < Real.exp (-r3BlockLogCap 3.7 (6/3.7)) := by
  unfold r3BlockMassCap r3BlockLogCap r3PrimeEta
  constructor <;> r3_decimal <;> ring

theorem r3_block_endpoint_eight :
    r3BlockMassCap 3.7 (8/3.7) < 0.92 ∧
    0.385 < Real.exp (-r3BlockLogCap 3.7 (8/3.7)) := by
  unfold r3BlockMassCap r3BlockLogCap r3PrimeEta
  constructor <;> r3_decimal <;> ring

end OnePlusThree

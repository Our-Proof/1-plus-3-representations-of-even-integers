import OnePlusThree.R3LowDefs
import OnePlusThree.R3LowConvex
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace OnePlusThree

noncomputable def r3LowProgressionExpanded (L : ℝ) : ℝ :=
  0.54 * ((131072+2048*256/(72/43))*L*Real.exp (-L/2) +
    (0.164/0.43)/(72/43) * (2016*Real.exp (-14)*(15-0.07*L) +
      30*Real.exp (-9)*(10-0.07*L) + 2*Real.exp (-0.07*L)))

theorem r3Low_progression_expand {L : ℝ} (hL : 0 < L) :
    r3LowProgression L = r3LowProgressionExpanded L := by
  have hmul (k : ℝ) : Real.exp (-L/2)*Real.exp (L/2-k) = Real.exp (-k) := by
    rw [← Real.exp_add]; congr 1 <;> ring
  have hlast : Real.exp (-L/2)*Real.exp (0.43*L) = Real.exp (-0.07*L) := by
    rw [← Real.exp_add]; congr 1 <;> ring
  unfold r3LowProgression r3LowPrimeCount r3LowProgressionExpanded
  rw [← hmul 14, ← hmul 9, ← hlast]
  field_simp [hL.ne'] <;> ring

private abbrev lowRange := Set.Icc (42.83:ℝ) 70

private theorem affine_convex (c d : ℝ) : ConvexOn ℝ lowRange (fun L => c*L+d) := by
  refine ⟨convex_Icc ..,?_⟩
  intro x _ y _ a b _ _ hab
  simp only [smul_eq_mul]
  nlinarith [congrArg (fun t : ℝ => t*d) hab]

private theorem low_xexp_convex (c : ℝ) (hc : 0 ≤ c) (hc' : 2 ≤ c*42.83) :
    ConvexOn ℝ lowRange (fun L : ℝ => L*Real.exp (-c*L)) := by
  have hlin (x : ℝ) : HasDerivAt (fun L : ℝ => -c*L) (-c) x := by
    simpa using (hasDerivAt_id x).const_mul (-c)
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => (1-c*x)*Real.exp (-c*x))
    (f'' := fun x => c*(c*x-2)*Real.exp (-c*x)) (convex_Icc ..)
  · fun_prop
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    convert (hasDerivAt_id x).mul (hlin x).exp using 1
    <;> first | rfl | simp only [id_eq,Pi.mul_apply,Pi.sub_apply] <;> ring
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    convert ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul c)).mul (hlin x).exp using 1
    <;> first | rfl | simp only [id_eq,Pi.mul_apply,Pi.sub_apply] <;> ring
  · intro x hx
    have hl : 42.83 ≤ x := (interior_subset hx).1
    have hn := hc'.trans (mul_le_mul_of_nonneg_left hl hc)
    exact mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hn)) (Real.exp_pos _).le

theorem r3Low_main_convex : ConvexOn ℝ lowRange r3LowMain := by
  have h0 := affine_convex 0.01423 0.213
  have h1 := r3Low_weight_convex 14 (by norm_num) (by norm_num)
  have h2 := r3Low_weight_convex 9 (by norm_num) (by norm_num)
  apply (ConvexOn.smul (c := 43/72) (by norm_num)
    (((h0.smul (c := 51765/262144) (by norm_num)).add
      (h1.smul (c := 33/128-51765/262144) (by norm_num))).add
      (h2.smul (c := 1/2-33/128) (by norm_num)))).congr
  intro x _
  simp only [Pi.add_apply,smul_eq_mul,r3LowMain]
  ring

theorem r3Low_progression_convex : ConvexOn ℝ lowRange r3LowProgression := by
  have h0 := low_xexp_convex (1/2) (by norm_num) (by norm_num)
  have h1 := affine_convex (-0.07) 15
  have h2 := affine_convex (-0.07) 10
  have h3 : ConvexOn ℝ lowRange (fun x => Real.exp (-0.07*x)) := by
    refine ⟨convex_Icc ..,?_⟩
    intro x _ y _ a b ha hb hab
    have he := convexOn_exp.2 (Set.mem_univ (-0.07*x)) (Set.mem_univ (-0.07*y)) ha hb hab
    simp only [smul_eq_mul] at he ⊢
    convert he using 2 <;> ring
  apply (ConvexOn.smul (c := 0.54) (by norm_num)
    ((h0.smul (c := 131072+2048*256/(72/43)) (by norm_num)).add
      (ConvexOn.smul (c := (0.164/0.43)/(72/43)) (by norm_num)
        (((h1.smul (c := 2016*Real.exp (-14)) (by positivity)).add
          (h2.smul (c := 30*Real.exp (-9)) (by positivity))).add (h3.smul (c := 2) (by norm_num)))))).congr
  intro x hx
  rw [r3Low_progression_expand (by linarith [hx.1])]
  simp only [Pi.add_apply,smul_eq_mul,r3LowProgressionExpanded]
  have he : -(1/2:ℝ)*x = -x/2 := by ring
  rw [he]
  ring

theorem r3Low_excess_concave : ConcaveOn ℝ lowRange r3LowExcess := by
  have hJ := (low_xexp_convex (1/4) (by norm_num) (by norm_num)).smul (c := 2.55) (by norm_num)
  have hi : ConvexOn ℝ lowRange (fun x : ℝ => x⁻¹) := by
    have h := (convexOn_zpow (𝕜 := ℝ) (-1)).subset
      (show lowRange ⊆ Set.Ioi 0 from fun x hx => by change 0 < x; linarith [hx.1]) (convex_Icc ..)
    simpa using h
  apply (((((concaveOn_const (0.174262-0.006342) (convex_Icc ..)).sub r3Low_main_convex).sub
    r3Low_progression_convex).sub hJ).sub (hi.smul (c := 0.8) (by norm_num))).congr
  intro x _
  simp only [Pi.sub_apply,smul_eq_mul,r3LowExcess]
  have he : -(1/4:ℝ)*x = -x/4 := by ring
  rw [he]
  ring

end OnePlusThree

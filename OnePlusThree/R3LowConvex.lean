import OnePlusThree.R3PrimeMassDefs
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

namespace OnePlusThree

private abbrev lowInterval := Set.Icc (42.83:ℝ) 70

private structure DecreasingConvex (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ lowInterval, 0 ≤ f x
  decreasing : AntitoneOn f lowInterval
  convex : ConvexOn ℝ lowInterval f

private theorem low_const {c : ℝ} (hc : 0 ≤ c) : DecreasingConvex (fun _ => c) :=
  ⟨fun _ _ => hc, fun _ _ _ _ _ => le_rfl, convexOn_const _ (convex_Icc ..)⟩

private theorem DecreasingConvex.add {f g : ℝ → ℝ} (F : DecreasingConvex f) (G : DecreasingConvex g) :
    DecreasingConvex (fun x => f x + g x) :=
  ⟨fun x hx => add_nonneg (F.nonneg _ hx) (G.nonneg _ hx),
    fun _ hx _ hy h => add_le_add (F.decreasing hx hy h) (G.decreasing hx hy h),F.convex.add G.convex⟩

private theorem DecreasingConvex.mul {f g : ℝ → ℝ} (F : DecreasingConvex f) (G : DecreasingConvex g) :
    DecreasingConvex (fun x => f x * g x) :=
  ⟨fun x hx => mul_nonneg (F.nonneg _ hx) (G.nonneg _ hx),
    fun x hx y hy h => mul_le_mul (F.decreasing hx hy h) (G.decreasing hx hy h) (G.nonneg _ hy) (F.nonneg _ hx),
    F.convex.mul G.convex F.nonneg G.nonneg
      (F.decreasing.monovaryOn G.decreasing)⟩

private theorem low_affine (m c : ℝ) : ConvexOn ℝ lowInterval (fun x => m*x+c) := by
  refine ⟨convex_Icc .., ?_⟩
  intro x _ y _ a b _ _ hab
  dsimp only
  simp only [smul_eq_mul]
  nlinarith [congrArg (fun r : ℝ => r*c) hab]

private theorem low_affine_concave (m c : ℝ) : ConcaveOn ℝ lowInterval (fun x => m*x+c) := by
  refine ⟨convex_Icc .., ?_⟩
  intro x _ y _ a b _ _ hab
  dsimp only
  simp only [smul_eq_mul]
  nlinarith [congrArg (fun r : ℝ => r*c) hab]

private theorem low_exp_affine (m c : ℝ) (hm : m ≤ 0) :
    DecreasingConvex (fun x => Real.exp (m*x+c)) := by
  refine ⟨fun x _ => (Real.exp_pos _).le,
    fun x _ y _ h => Real.exp_le_exp.mpr (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hm (sub_nonneg.mpr h)]),
    convex_Icc .., ?_⟩
  intro x hx y hy a b ha hb hab
  apply (Real.exp_le_exp.mpr ((low_affine m c).2 hx hy ha hb hab)).trans
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private theorem low_inv_concave {f : ℝ → ℝ} (hc : ConcaveOn ℝ lowInterval f)
    (hm : MonotoneOn f lowInterval) (hp : ∀ x ∈ lowInterval, 0 < f x) :
    DecreasingConvex (fun x => (f x)⁻¹) := by
  refine ⟨fun x hx => (inv_pos.mpr (hp x hx)).le,
    fun x hx y hy h => inv_anti₀ (hp _ hx) (hm hx hy h),convex_Icc ..,?_⟩
  intro x hx y hy a b ha hb hab
  have hp' : 0 < a • f x + b • f y := (convex_Ioi (0:ℝ)) (hp _ hx) (hp _ hy) ha hb hab
  have hi : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => x⁻¹) := by
    simpa using (convexOn_zpow (𝕜 := ℝ) (-1))
  exact (inv_anti₀ hp' (hc.2 hx hy ha hb hab)).trans (hi.2 (hp _ hx) (hp _ hy) ha hb hab)

private theorem low_log_ratio_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    y-1-Real.log y ≤ x-1-Real.log x := by
  have h : 0 < y := hx.trans_le hxy
  have ht := Real.one_sub_inv_le_log_of_pos (div_pos h hx)
  rw [Real.log_div h.ne' hx.ne', inv_div] at ht
  have h' : y-x ≤ 1-x/y := by
    apply (le_sub_iff_add_le).mpr
    field_simp [h.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hy)]
  linarith

private theorem low_log_ratio_convex {d : ℝ → ℝ} (hd : DecreasingConvex d)
    (h : ∀ x ∈ lowInterval, d x < 1) :
    ConvexOn ℝ lowInterval (fun x => (1-d x)-1-Real.log (1-d x)) := by
  have hconc : ConcaveOn ℝ lowInterval (fun x => 1-d x) := (concaveOn_const _ (convex_Icc ..)).sub hd.convex
  have hfun : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => x-1-Real.log x) :=
    ((convexOn_id (convex_Ioi _)).sub (concaveOn_const _ (convex_Ioi _))).sub strictConcaveOn_log_Ioi.concaveOn
  refine ⟨convex_Icc ..,?_⟩
  intro x hx y hy a b ha hb hab
  have hp : 0 < a • (1-d x) + b • (1-d y) :=
    (convex_Ioi (0:ℝ)) (sub_pos.mpr (h x hx)) (sub_pos.mpr (h y hy)) ha hb hab
  exact (low_log_ratio_antitone hp (hconc.2 hx hy ha hb hab)
    (sub_le_self _ (hd.nonneg _ (hd.convex.1 hx hy ha hb hab)))).trans
      (hfun.2 (sub_pos.mpr (h x hx)) (sub_pos.mpr (h y hy)) ha hb hab)

private theorem low_diff_inv {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (v-u)*u⁻¹*v⁻¹ = 1/u-1/v := by field_simp [hu.ne',hv.ne'] <;> ring

private theorem low_exp_geom {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) * (1-Real.exp (-u))⁻¹ = (Real.exp u-1)⁻¹ := by
  let a := Real.exp u
  have h : 1 < a := Real.one_lt_exp_iff.mpr hu
  rw [Real.exp_neg]
  change a⁻¹ * (1-a⁻¹)⁻¹ = (a-1)⁻¹
  have ha : a ≠ 0 := by linarith
  have he : 1-a⁻¹=(a-1)/a := by field_simp
  rw [he,inv_div]
  field_simp [ha,sub_ne_zero.mpr (ne_of_gt h)]

theorem r3Low_weight_convex (k : ℝ) (hk : 9 ≤ k) (hk' : k ≤ 14) :
    ConvexOn ℝ (Set.Icc 42.83 70) (fun L : ℝ => r3PrimeW (L/2-k) (0.43*L)) := by
  let s := fun L : ℝ => (1/2)*L + (-k)
  let b := fun L : ℝ => 0.43*L+0
  let gap := fun L : ℝ => (-0.07)*L+k
  have ps : ∀ x ∈ lowInterval, 0 < s x := fun x hx => by dsimp [s]; linarith [hx.1]
  have pb : ∀ x ∈ lowInterval, 0 < b x := fun x hx => by dsimp [b]; linarith [hx.1]
  have hs := low_inv_concave (low_affine_concave (1/2) (-k))
    (show MonotoneOn s lowInterval from fun _ _ _ _ h => by dsimp [s]; linarith) ps
  have hb := low_inv_concave (low_affine_concave 0.43 0)
    (show MonotoneOn b lowInterval from fun _ _ _ _ h => by dsimp [b]; linarith) pb
  have hg : DecreasingConvex gap :=
    ⟨fun x hx => by dsimp [gap]; linarith [hx.2],
      fun _ _ _ _ h => by dsimp [gap]; linarith, low_affine ..⟩
  let d := fun L => gap L * (b L)⁻¹
  have hd : DecreasingConvex d := hg.mul hb
  have hratio (x : ℝ) (hx : x ∈ lowInterval) : 1-d x = s x/b x := by
    dsimp [d]
    field_simp [(pb x hx).ne']
    dsimp [s,b,gap]
    ring
  have hlog := low_log_ratio_convex hd (fun x hx => by
    have := (div_pos (ps x hx) (pb x hx)); rw [← hratio x hx] at this; linarith)
  have reciprocal_gap := (hg.mul hs).mul hb
  have e4 := low_exp_affine (-1/8) (k/4) (by norm_num)
  have e2 := low_exp_affine (-1/4) (k/2) (by norm_num)
  have e1 := low_exp_affine (-1/2) k (by norm_num)
  have c1 : ConcaveOn ℝ lowInterval (fun x : ℝ => 1-Real.exp ((-1/2)*x+k)) :=
    (concaveOn_const _ (convex_Icc ..)).sub e1.convex
  have cm : MonotoneOn (fun x : ℝ => 1-Real.exp ((-1/2)*x+k)) lowInterval :=
    fun _ hx _ hy hxy => sub_le_sub_left (e1.decreasing hx hy hxy) _
  have ic := low_inv_concave c1 cm (fun x hx => sub_pos.mpr (Real.exp_lt_one_iff.mpr (by
    have := ps x hx; dsimp [s] at this; linarith)))
  have first := ((low_const (by norm_num : (0:ℝ) ≤ 1/2)).mul e4).mul reciprocal_gap
  have second := ((low_const (by norm_num : (0:ℝ) ≤ 0.051)).mul e2).mul
    (((low_const (by norm_num : (0:ℝ) ≤ 5)).mul reciprocal_gap).add
      ((low_const (by norm_num : (0:ℝ) ≤ 2)).mul (hs.mul hs)))
  have third := (hd.mul e1).mul ic
  apply (((hlog.add first.convex).add second.convex).add third.convex).congr
  intro x hx
  have hx' : 0 < x/2-k := by have := ps x hx; dsimp [s] at this; linarith
  have hb' : 0 < 0.43*x := by have := pb x hx; dsimp [b] at this; linarith
  have hlogeq : Real.log (0.43*x/(x/2-k)) = -Real.log (s x/b x) := by
    dsimp [s,b]
    rw [Real.log_div hb'.ne' hx'.ne', Real.log_div (by linarith) (by linarith)]
    congr 1 <;> ring_nf
  have he4 : (-1/8)*x+k/4 = -(x/2-k)/4 := by ring
  have he2 : (-1/4)*x+k/2 = -(x/2-k)/2 := by ring
  have he1 : (-1/2)*x+k = -(x/2-k) := by ring
  have hsx : 1/2*x+ -k = x/2-k := by ring
  have hgx : gap x = 0.43*x-(x/2-k) := by dsimp [gap]; ring
  have hdx : d x = 1-(x/2-k)/(0.43*x) := by
    have := hratio x hx
    dsimp [s,b] at this
    rw [hsx,add_zero] at this
    linarith
  simp only [Pi.add_apply,r3PrimeW,hratio x hx,hlogeq,he4,he2,he1,hsx,add_zero,hgx,hdx,
    low_diff_inv hx' hb',mul_assoc _ (Real.exp (-(x/2-k))) _,low_exp_geom hx']
  dsimp only [s,b]
  rw [hsx,add_zero]
  simp only [div_eq_mul_inv,← inv_pow]
  ring

end OnePlusThree

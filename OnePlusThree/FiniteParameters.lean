module

public import OnePlusThree.Finite
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace OnePlusThree

/-- Exact integer data of a finite cell. The mesh is stored in sixteenths. -/
structure FiniteGridParameters where
  mesh16 : ℕ
  Z : ℕ
  Y : ℕ
  K : ℕ
deriving Inhabited, DecidableEq

/-- Source: the 166 detail lines in the fixed paper's finite.py output.
The row mesh and all three levels have been checked against make_cells.
SHA256(finite.py) = 492836f21d6fd126e809dca0b3ffcc7a18d53f1ea5f10c43991b5a754261fd50. -/
@[expose] def finiteParameterTable : Array FiniteGridParameters := #[
    ⟨1, 60, 282, 333⟩, ⟨1, 62, 287, 339⟩, ⟨1, 63, 292, 345⟩, ⟨1, 64, 297, 351⟩, ⟨1, 65, 303, 357⟩,
    ⟨1, 66, 308, 363⟩, ⟨1, 67, 314, 370⟩, ⟨1, 69, 319, 377⟩, ⟨1, 70, 325, 383⟩, ⟨1, 71, 331, 390⟩,
    ⟨1, 72, 337, 397⟩, ⟨1, 74, 343, 404⟩, ⟨1, 75, 349, 412⟩, ⟨1, 76, 355, 419⟩, ⟨1, 78, 361, 426⟩,
    ⟨1, 79, 368, 434⟩, ⟨1, 81, 375, 442⟩, ⟨1, 82, 381, 450⟩, ⟨1, 83, 388, 458⟩, ⟨2, 44, 195, 228⟩,
    ⟨2, 45, 200, 234⟩, ⟨2, 46, 205, 240⟩, ⟨2, 47, 210, 246⟩, ⟨2, 48, 216, 252⟩, ⟨2, 49, 221, 258⟩,
    ⟨2, 51, 227, 265⟩, ⟨2, 52, 232, 272⟩, ⟨2, 53, 238, 278⟩, ⟨2, 55, 244, 285⟩, ⟨2, 56, 250, 292⟩,
    ⟨2, 57, 256, 300⟩, ⟨2, 59, 263, 307⟩, ⟨2, 60, 269, 315⟩, ⟨2, 62, 276, 323⟩, ⟨2, 63, 283, 331⟩,
    ⟨2, 65, 290, 339⟩, ⟨2, 67, 297, 347⟩, ⟨2, 68, 305, 356⟩, ⟨2, 70, 312, 365⟩, ⟨2, 72, 320, 374⟩,
    ⟨2, 74, 328, 384⟩, ⟨2, 75, 336, 393⟩, ⟨2, 77, 345, 403⟩, ⟨2, 79, 353, 413⟩, ⟨2, 81, 362, 423⟩,
    ⟨2, 83, 371, 434⟩, ⟨2, 85, 380, 445⟩, ⟨2, 88, 390, 456⟩, ⟨2, 90, 400, 467⟩, ⟨2, 92, 409, 479⟩,
    ⟨2, 94, 420, 491⟩, ⟨2, 99, 418, 479⟩, ⟨2, 102, 429, 492⟩, ⟨2, 105, 440, 505⟩, ⟨2, 108, 452, 519⟩,
    ⟨2, 111, 465, 533⟩, ⟨2, 114, 477, 547⟩, ⟨2, 117, 490, 562⟩, ⟨2, 120, 503, 577⟩, ⟨2, 123, 517, 593⟩,
    ⟨2, 126, 531, 609⟩, ⟨2, 130, 545, 625⟩, ⟨2, 133, 560, 642⟩, ⟨2, 137, 575, 659⟩, ⟨2, 141, 590, 677⟩,
    ⟨2, 144, 606, 695⟩, ⟨2, 148, 623, 714⟩, ⟨2, 152, 640, 733⟩, ⟨2, 156, 657, 753⟩, ⟨2, 161, 675, 774⟩,
    ⟨2, 165, 693, 794⟩, ⟨4, 92, 341, 387⟩, ⟨4, 95, 351, 398⟩, ⟨4, 98, 362, 410⟩, ⟨4, 100, 373, 423⟩,
    ⟨4, 103, 384, 435⟩, ⟨4, 107, 395, 448⟩, ⟨4, 110, 407, 462⟩, ⟨4, 113, 419, 476⟩, ⟨4, 117, 432, 490⟩,
    ⟨4, 120, 445, 505⟩, ⟨4, 124, 458, 520⟩, ⟨4, 127, 472, 535⟩, ⟨4, 131, 486, 551⟩, ⟨4, 135, 501, 568⟩,
    ⟨4, 139, 516, 585⟩, ⟨4, 143, 531, 603⟩, ⟨4, 148, 547, 621⟩, ⟨4, 152, 564, 639⟩, ⟨4, 157, 581, 659⟩,
    ⟨4, 161, 598, 678⟩, ⟨4, 166, 616, 699⟩, ⟨4, 171, 635, 720⟩, ⟨4, 176, 654, 741⟩, ⟨4, 182, 673, 763⟩,
    ⟨8, 92, 341, 387⟩, ⟨8, 96, 356, 404⟩, ⟨8, 100, 372, 422⟩, ⟨8, 105, 389, 441⟩, ⟨8, 110, 407, 461⟩,
    ⟨8, 115, 425, 482⟩, ⟨8, 120, 444, 504⟩, ⟨8, 125, 464, 526⟩, ⟨8, 131, 485, 550⟩, ⟨8, 137, 507, 575⟩,
    ⟨8, 143, 530, 601⟩, ⟨8, 149, 554, 628⟩, ⟨8, 156, 579, 656⟩, ⟨8, 163, 605, 686⟩, ⟨8, 171, 632, 717⟩,
    ⟨8, 178, 660, 749⟩, ⟨8, 186, 690, 782⟩, ⟨8, 195, 721, 818⟩, ⟨8, 204, 753, 855⟩, ⟨16, 105, 388, 440⟩,
    ⟨16, 110, 407, 462⟩, ⟨16, 115, 427, 485⟩, ⟨16, 121, 449, 509⟩, ⟨16, 127, 471, 534⟩, ⟨16, 134, 495, 561⟩,
    ⟨16, 140, 519, 589⟩, ⟨16, 147, 545, 619⟩, ⟨16, 155, 573, 650⟩, ⟨16, 162, 601, 682⟩, ⟨16, 171, 631, 716⟩,
    ⟨16, 179, 663, 752⟩, ⟨16, 188, 696, 790⟩, ⟨16, 197, 731, 829⟩, ⟨16, 207, 768, 871⟩, ⟨16, 218, 806, 914⟩,
    ⟨16, 229, 846, 960⟩, ⟨16, 240, 889, 1008⟩, ⟨16, 252, 933, 1058⟩, ⟨32, 131, 485, 550⟩, ⟨32, 137, 509, 577⟩,
    ⟨32, 144, 534, 606⟩, ⟨32, 151, 561, 636⟩, ⟨32, 159, 589, 668⟩, ⟨32, 167, 618, 701⟩, ⟨32, 175, 649, 737⟩,
    ⟨32, 184, 682, 773⟩, ⟨32, 193, 716, 812⟩, ⟨32, 203, 752, 853⟩, ⟨32, 213, 790, 895⟩, ⟨32, 224, 829, 940⟩,
    ⟨32, 235, 870, 987⟩, ⟨32, 247, 914, 1037⟩, ⟨32, 259, 960, 1088⟩, ⟨32, 272, 1008, 1143⟩, ⟨32, 286, 1058, 1200⟩,
    ⟨32, 300, 1111, 1260⟩, ⟨64, 157, 582, 660⟩, ⟨64, 165, 611, 693⟩, ⟨64, 173, 641, 727⟩, ⟨64, 182, 673, 764⟩,
    ⟨64, 191, 707, 802⟩, ⟨64, 201, 742, 842⟩, ⟨64, 211, 779, 884⟩, ⟨64, 221, 818, 928⟩, ⟨64, 232, 859, 975⟩,
    ⟨64, 244, 902, 1023⟩, ⟨64, 256, 948, 1075⟩, ⟨64, 269, 995, 1128⟩, ⟨64, 282, 1045, 1185⟩, ⟨64, 296, 1097, 1244⟩,
    ⟨64, 311, 1152, 1306⟩]

@[expose] def finiteGridParameters (i : ℕ) : FiniteGridParameters :=
  (finiteParameterTable[i]?).getD default

@[expose] noncomputable def FiniteGridParameters.h (p : FiniteGridParameters) : ℝ := (p.mesh16 : ℝ)/16
@[expose] noncomputable def FiniteGridParameters.z (p : FiniteGridParameters) : ℝ := Real.exp (p.Z*p.h)
@[expose] noncomputable def FiniteGridParameters.y (p : FiniteGridParameters) : ℝ := Real.exp (p.Y*p.h)
@[expose] noncomputable def FiniteGridParameters.D (p : FiniteGridParameters) : ℝ := Real.exp (p.K*p.h)
@[expose] noncomputable def FiniteGridParameters.parameter (p : FiniteGridParameters) (b : ℝ) : ℝ :=
  4 - b / (p.Y * p.h)
@[expose] noncomputable def FiniteGridParameters.cost (p : FiniteGridParameters) (q : ℕ) : ℕ :=
  ⌈Real.log q / p.h⌉₊
@[expose] def FiniteGridParameters.bins (p : FiniteGridParameters) : Finset ℕ := Finset.Icc (p.Z+1) p.Y
@[expose] noncomputable def FiniteGridParameters.weightBound (p : FiniteGridParameters) (j : ℕ) : ℝ :=
  ((p.Y : ℝ) - j + 1) / p.Y

/-- The rational coefficients of each row of Table 1, expressed in
thousandths, except for the mesh (sixteenths) and right endpoint (hundredths). -/
@[expose] def finiteGridParameterRecipe (r : Fin 8) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((#[(6000, 1018, 1, 89, 412, 486),
       (13000, 1025, 2, 92, 408, 477),
       (22000, 1027, 2, 96, 402, 461),
       (44000, 1030, 4, 105, 388, 440),
       (100000, 1045, 8, 105, 388, 440),
       (250000, 1050, 16, 105, 388, 440),
       (600000, 1050, 32, 105, 388, 440),
       (1200000, 1050, 64, 105, 388, 440)] : Array (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))[r.val]?).getD default

@[expose] def finiteGridEndpoint100 (i : ℕ) : ℕ := (finiteCellHundredths[i]?).getD 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The table agrees, on every row, with the author's rational floor formulas. -/
theorem finite_grid_recipe (i : Fin 166) :
    let row := finiteGridParameterRecipe (finiteCellRow i.val)
    let mesh := row.2.2.1
    let a := finiteGridEndpoint100 i.val
    finiteGridEndpoint100 (i.val+1) = min row.1 (a * row.2.1 / 1000) ∧
    finiteGridParameters i.val = ⟨mesh, a * row.2.2.2.1 * 16 / (100000*mesh),
      a * row.2.2.2.2.1 * 16 / (100000*mesh), a * row.2.2.2.2.2 * 16 / (100000*mesh)⟩ := by
  revert i
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem fixed_grid_natural_checks (i : Fin 166) :
    let p := finiteGridParameters i.val
    let a := finiteGridEndpoint100 i.val
    let b := finiteGridEndpoint100 (i.val+1)
    0 < p.mesh16 ∧ 0 < p.Z ∧ p.Z < p.Y ∧ p.Y ≤ p.K ∧ 60 ≤ p.Z*p.mesh16 ∧
    200*p.K*p.mesh16 ≤ 16*a ∧ 16*b < 300*p.Y*p.mesh16 ∧ a < b := by
  revert i
  decide

/-- Exact geometric conditions used in sections 3 and 4, simultaneously on
all 166 closed cells, including the right endpoint of each cell. -/
theorem finite_grid_geometry {i : ℕ} (hi : i < 166) :
    let p := finiteGridParameters i
    0 < p.h ∧ 0 < p.Z ∧ p.Z < p.Y ∧ p.Y ≤ p.K ∧
    (3.75 : ℝ) ≤ p.Z*p.h ∧ p.K*p.h ≤ finiteCellEndpoint i/2 ∧
    finiteCellEndpoint (i+1) < 3*(p.Y*p.h) ∧ finiteCellEndpoint i < finiteCellEndpoint (i+1) := by
  obtain ⟨hm, hz, hzy, hyk, hmin, hk, hb, hab⟩ := fixed_grid_natural_checks ⟨i, hi⟩
  dsimp only
  let p := finiteGridParameters i
  change 0 < (p.mesh16 : ℝ)/16 ∧ _ ∧ _ ∧ _ ∧
    (3.75 : ℝ) ≤ p.Z*((p.mesh16 : ℝ)/16) ∧
    p.K*((p.mesh16 : ℝ)/16) ≤ (finiteGridEndpoint100 i : ℝ)/100/2 ∧
    (finiteGridEndpoint100 (i+1) : ℝ)/100 < 3*(p.Y*((p.mesh16 : ℝ)/16)) ∧
    (finiteGridEndpoint100 i : ℝ)/100 < (finiteGridEndpoint100 (i+1) : ℝ)/100
  have h0 : (0 : ℝ) < p.mesh16 := by exact_mod_cast hm
  have h1 : (60 : ℝ) ≤ (p.Z : ℝ)*p.mesh16 := by exact_mod_cast hmin
  have h2 : (200 : ℝ)*p.K*p.mesh16 ≤ 16*(finiteGridEndpoint100 i : ℝ) := by exact_mod_cast hk
  have h3 : (16 : ℝ)*(finiteGridEndpoint100 (i+1) : ℝ) < 300*p.Y*p.mesh16 := by exact_mod_cast hb
  have hab' : (finiteGridEndpoint100 i : ℝ) < (finiteGridEndpoint100 (i+1) : ℝ) := by exact_mod_cast hab
  exact ⟨by linarith, hz, hzy, hyk, by linarith, by linarith, by linarith, by linarith⟩

set_option maxRecDepth 8192 in
/-- Every logarithm in the finite range belongs to one of the fixed cells. -/
theorem finite_grid_covers {L : ℝ} (hL : 42.83 ≤ L) (hU : L ≤ 12000) :
    ∃ i < 166, finiteCellEndpoint i ≤ L ∧ L ≤ finiteCellEndpoint (i+1) := by
  have hfirst : finiteCellEndpoint 0 = 42.83 := by change (4283 : ℝ)/100 = _; norm_num
  have hlast : finiteCellEndpoint 166 = 12000 := by change (1200000 : ℝ)/100 = _; norm_num
  obtain ⟨i, hi, ha, hb⟩ := finite_adjacent_cells_cover finiteCellEndpoint 165 L
    (hfirst.symm ▸ hL) (hlast.symm ▸ hU)
  exact ⟨i, by omega, ha, hb⟩

theorem finite_grid_cuts {i : ℕ} (hi : i < 166) :
    let p := finiteGridParameters i
    1 < p.z ∧ p.z < p.y := by
  let p := finiteGridParameters i
  obtain ⟨hh, hz, hzy, _, _, _, _, _⟩ := finite_grid_geometry hi
  refine ⟨Real.one_lt_exp_iff.mpr (mul_pos (by exact_mod_cast hz) hh), ?_⟩
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by exact_mod_cast hzy) hh)

theorem finite_grid_two_le_z {i : ℕ} (hi : i < 166) : 2 ≤ (finiteGridParameters i).z := by
  let p := finiteGridParameters i
  have hz := (finite_grid_geometry hi).2.2.2.2.1
  exact le_trans (by linarith : (2 : ℝ) ≤ p.Z*p.h+1) (Real.add_one_le_exp _)

theorem finite_grid_parameter_bounds {i : ℕ} (hi : i < 166) {L : ℝ}
    (hL : L ≤ finiteCellEndpoint (i+1)) :
    let p := finiteGridParameters i
    1 < p.parameter (finiteCellEndpoint (i+1)) ∧
      p.parameter (finiteCellEndpoint (i+1)) ≤ 4 - L / Real.log p.y := by
  let p := finiteGridParameters i
  obtain ⟨hh, hz, hzy, _, _, _, hb, _⟩ := finite_grid_geometry hi
  have hy : (0 : ℝ) < p.Y := by exact_mod_cast (lt_trans hz hzy)
  have hpos := mul_pos hy hh
  have hdiv := (div_lt_iff₀ hpos).mpr hb
  change 1 < 4 - _ / ((p.Y : ℝ)*p.h) ∧ _ ≤ 4 - L / Real.log (Real.exp _)
  rw [Real.log_exp]
  exact ⟨by linarith, sub_le_sub_left (div_le_div_of_nonneg_right hL hpos.le) _⟩

theorem finite_grid_level_le_sqrt {i N : ℕ} (hi : i < 166) (hN : 0 < N)
    (hL : finiteCellEndpoint i ≤ Real.log N) :
    (finiteGridParameters i).D ≤ Real.sqrt N := by
  have hk := (finite_grid_geometry hi).2.2.2.2.2.1
  calc
    _ ≤ Real.exp (Real.log N / 2) :=
      Real.exp_le_exp.mpr (hk.trans (by linarith))
    _ = _ := by rw [Real.exp_half, Real.exp_log (by exact_mod_cast hN)]

/-- The right-closed logarithmic bin for a positive natural number. -/
theorem FiniteGridParameters.log_le_cost (p : FiniteGridParameters) (hh : 0 < p.h) (q : ℕ) :
    Real.log q ≤ p.cost q * p.h := by
  exact (div_le_iff₀ hh).mp (Nat.le_ceil (Real.log q / p.h))

theorem FiniteGridParameters.cost_mem_bins (p : FiniteGridParameters) (hh : 0 < p.h) {q : ℕ}
    (hz : p.z < q) (hy : (q : ℝ) ≤ p.y) : p.cost q ∈ p.bins := by
  have hq : 0 < (q : ℝ) := (Real.exp_pos _).trans hz
  have hlo : (p.Z : ℝ)*p.h < Real.log q := (Real.lt_log_iff_exp_lt hq).mpr hz
  have hhi : Real.log q ≤ (p.Y : ℝ)*p.h := (Real.log_le_iff_le_exp hq).mpr hy
  apply Finset.mem_Icc.mpr
  exact ⟨Nat.lt_ceil.mpr ((lt_div_iff₀ hh).mpr hlo), Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr hhi)⟩

/-- Characterization of the unique logarithmic cost, including primes
on the upper bin boundary. -/
theorem FiniteGridParameters.cost_eq_iff (p : FiniteGridParameters) (hh : 0 < p.h)
    {q j : ℕ} (hq : 0 < q) (hj : 0 < j) : p.cost q = j ↔
    Real.exp (((j : ℝ)-1)*p.h) < q ∧ (q : ℝ) ≤ Real.exp ((j : ℝ)*p.h) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hle : 1 ≤ j := hj
  rw [FiniteGridParameters.cost, Nat.ceil_eq_iff hj.ne', Nat.cast_sub hle, Nat.cast_one,
    lt_div_iff₀ hh, div_le_iff₀ hh, Real.lt_log_iff_exp_lt hq', Real.log_le_iff_le_exp hq']

theorem FiniteGridParameters.bin_weight_nonneg (p : FiniteGridParameters) {j : ℕ}
    (hj : j ∈ p.bins) : 0 ≤ p.weightBound j := by
  have hj' : (j : ℝ) ≤ p.Y := by exact_mod_cast (Finset.mem_Icc.mp hj).2
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

theorem FiniteGridParameters.bin_weight (p : FiniteGridParameters) (hh : 0 < p.h)
    (hY : 0 < p.Y) {q : ℕ} (hq : 1 ≤ q) :
    1 - Real.log q / Real.log p.y ≤ p.weightBound (p.cost q) := by
  have hy : (0 : ℝ) < p.Y := by exact_mod_cast hY
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hj : (p.cost q : ℝ) < Real.log q / p.h + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hq') hh.le)
  change 1 - Real.log q / Real.log (Real.exp _) ≤ ((p.Y : ℝ) - p.cost q + 1)/p.Y
  rw [Real.log_exp]
  field_simp [hh.ne', hy.ne']
  have hstep : ((p.cost q : ℝ) - 1) * p.h ≤ Real.log q :=
    (le_div_iff₀ hh).mp (by linarith)
  nlinarith

end OnePlusThree

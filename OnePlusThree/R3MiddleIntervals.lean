import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace OnePlusThree

/-- The computation proposes rational endpoints. Each node must furnish
the following pair of real inequalities to be accepted by Lean. -/
def R3MiddleEncloses (x : ℝ) (lo hi : ℚ) : Prop := (lo:ℝ) ≤ x ∧ x ≤ (hi:ℝ)

namespace R3MiddleEncloses

theorem add {x y : ℝ} {a b c d l u : ℚ}
    (h : R3MiddleEncloses x a b) (k : R3MiddleEncloses y c d)
    (hl : l ≤ a+c) (hu : b+d ≤ u) : R3MiddleEncloses (x+y) l u := by
  exact ⟨(by exact_mod_cast hl : (l:ℝ) ≤ a+c).trans (add_le_add h.1 k.1),
    (add_le_add h.2 k.2).trans (by exact_mod_cast hu)⟩

theorem sub {x y : ℝ} {a b c d l u : ℚ}
    (h : R3MiddleEncloses x a b) (k : R3MiddleEncloses y c d)
    (hl : l ≤ a-d) (hu : b-c ≤ u) : R3MiddleEncloses (x-y) l u := by
  exact ⟨(by exact_mod_cast hl : (l:ℝ) ≤ a-d).trans (sub_le_sub h.1 k.2),
    (sub_le_sub h.2 k.1).trans (by exact_mod_cast hu)⟩

theorem neg {x : ℝ} {a b l u : ℚ} (h : R3MiddleEncloses x a b)
    (hl : l ≤ -b) (hu : -a ≤ u) : R3MiddleEncloses (-x) l u := by
  exact ⟨(by exact_mod_cast hl : (l:ℝ) ≤ -b).trans (neg_le_neg h.2),
    (neg_le_neg h.1).trans (by exact_mod_cast hu)⟩

private theorem mul_right_bounds {x y c d l u : ℝ} (hc : c ≤ y) (hd : y ≤ d)
    (hl : l ≤ x*c) (hl' : l ≤ x*d) (hu : x*c ≤ u) (hu' : x*d ≤ u) :
    l ≤ x*y ∧ x*y ≤ u := by
  by_cases hx : 0 ≤ x
  · exact ⟨hl.trans (mul_le_mul_of_nonneg_left hc hx), (mul_le_mul_of_nonneg_left hd hx).trans hu'⟩
  · exact ⟨hl'.trans (mul_le_mul_of_nonpos_left hd (le_of_not_ge hx)),
      (mul_le_mul_of_nonpos_left hc (le_of_not_ge hx)).trans hu⟩

theorem mul {x y : ℝ} {a b c d l u : ℚ}
    (h : R3MiddleEncloses x a b) (k : R3MiddleEncloses y c d)
    (bounds : l ≤ a*c ∧ l ≤ a*d ∧ l ≤ b*c ∧ l ≤ b*d ∧
      a*c ≤ u ∧ a*d ≤ u ∧ b*c ≤ u ∧ b*d ≤ u) : R3MiddleEncloses (x*y) l u := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := bounds
  have ha := mul_right_bounds k.1 k.2 (by exact_mod_cast h1 : (l:ℝ) ≤ a*c)
    (by exact_mod_cast h2) (by exact_mod_cast h5 : (a:ℝ)*c ≤ u) (by exact_mod_cast h6)
  have hb := mul_right_bounds k.1 k.2 (by exact_mod_cast h3 : (l:ℝ) ≤ b*c)
    (by exact_mod_cast h4) (by exact_mod_cast h7 : (b:ℝ)*c ≤ u) (by exact_mod_cast h8)
  by_cases hy : 0 ≤ y
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right h.1 hy),
      (mul_le_mul_of_nonneg_right h.2 hy).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right h.2 (le_of_not_ge hy)),
      (mul_le_mul_of_nonpos_right h.1 (le_of_not_ge hy)).trans ha.2⟩

theorem div_pos {x y : ℝ} {a b c d l u : ℚ}
    (h : R3MiddleEncloses x a b) (k : R3MiddleEncloses y c d) (hc : 0 < c)
    (bounds : l ≤ a*(1/d) ∧ l ≤ a*(1/c) ∧ l ≤ b*(1/d) ∧ l ≤ b*(1/c) ∧
      a*(1/d) ≤ u ∧ a*(1/c) ≤ u ∧ b*(1/d) ≤ u ∧ b*(1/c) ≤ u) :
    R3MiddleEncloses (x/y) l u := by
  have hc' : (0:ℝ) < c := by exact_mod_cast hc
  have inv_range : R3MiddleEncloses (1/y) (1/d) (1/c) :=
    ⟨by simpa using one_div_le_one_div_of_le (hc'.trans_le k.1) k.2,
     by simpa using one_div_le_one_div_of_le hc' k.1⟩
  simpa [div_eq_mul_inv] using mul h inv_range bounds

theorem pow_nonneg {x : ℝ} {a b l u : ℚ} (n : ℕ) (h : R3MiddleEncloses x a b)
    (ha : 0 ≤ a) (hl : l ≤ a^n) (hu : b^n ≤ u) : R3MiddleEncloses (x^n) l u := by
  have ha' : (0:ℝ) ≤ a := by exact_mod_cast ha
  exact ⟨(by exact_mod_cast hl : (l:ℝ) ≤ (a:ℝ)^n).trans (pow_le_pow_left₀ ha' h.1 n),
    (pow_le_pow_left₀ (ha'.trans h.1) h.2 n).trans (by exact_mod_cast hu)⟩

theorem minimum {x y : ℝ} {a b c d l u : ℚ}
    (h : R3MiddleEncloses x a b) (k : R3MiddleEncloses y c d)
    (hl : l ≤ min a c) (hu : min b d ≤ u) : R3MiddleEncloses (min x y) l u := by
  exact ⟨(by exact_mod_cast hl : (l:ℝ) ≤ min (a:ℝ) c).trans (min_le_min h.1 k.1),
    (min_le_min h.2 k.2).trans (by exact_mod_cast hu)⟩

theorem maximum {x y : ℝ} {a b c d l u : ℚ}
    (h : R3MiddleEncloses x a b) (k : R3MiddleEncloses y c d)
    (hl : l ≤ max a c) (hu : max b d ≤ u) : R3MiddleEncloses (max x y) l u := by
  exact ⟨(by exact_mod_cast hl : (l:ℝ) ≤ max (a:ℝ) c).trans (max_le_max h.1 k.1),
    (max_le_max h.2 k.2).trans (by exact_mod_cast hu)⟩

theorem pos_branch {x y yes no : ℝ} {a b c d l u : ℚ}
    (h : R3MiddleEncloses x a b) (k : R3MiddleEncloses y c d) (hbc : b ≤ c)
    (hy : R3MiddleEncloses yes l u) : R3MiddleEncloses (if x ≤ y then yes else no) l u := by
  simpa only [ite_eq_left (h.2.trans ((by exact_mod_cast hbc : (b:ℝ) ≤ c).trans k.1))] using hy

theorem neg_branch {x y yes no : ℝ} {a b c d l u : ℚ}
    (h : R3MiddleEncloses x a b) (k : R3MiddleEncloses y c d) (hda : d < a)
    (hn : R3MiddleEncloses no l u) : R3MiddleEncloses (if x ≤ y then yes else no) l u := by
  have hlt := (k.2.trans_lt (by exact_mod_cast hda : (d:ℝ) < a)).trans_le h.1
  simpa only [ite_eq_right hlt.not_ge] using hn

theorem exp {x : ℝ} {a b l u : ℚ} (h : R3MiddleEncloses x a b)
    (hl : (l:ℝ) ≤ Real.exp (a:ℝ)) (hu : Real.exp (b:ℝ) ≤ (u:ℝ)) :
    R3MiddleEncloses (Real.exp x) l u :=
  ⟨hl.trans (Real.exp_le_exp.mpr h.1), (Real.exp_le_exp.mpr h.2).trans hu⟩

theorem log {x : ℝ} {a b l u : ℚ} (h : R3MiddleEncloses x a b) (ha : 0 < a)
    (hl : (l:ℝ) ≤ Real.log (a:ℝ)) (hu : Real.log (b:ℝ) ≤ (u:ℝ)) :
    R3MiddleEncloses (Real.log x) l u := by
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  exact ⟨hl.trans (Real.log_le_log ha' h.1), (Real.log_le_log (ha'.trans_le h.1) h.2).trans hu⟩

end R3MiddleEncloses
end OnePlusThree

import OnePlusThree.Moments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace OnePlusThree

/-- The three-term Bonferroni numerator including the repeated-pair correction. -/
noncomputable def r3BlockPolynomial (n : ℕ) (H c : ℝ) : ℝ :=
  H^n / (n.factorial : ℝ) *
    (1-H/((n:ℝ)+1)+H^2/(((n:ℝ)+1)*((n:ℝ)+2))+(n:ℝ)*c/2)

/-- The collision-corrected three-term majorant at both degrees used in the paper. -/
theorem r3_block_three_moments {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → ℝ) {c : ℝ} (hc : 0 ≤ c) (hg : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ c) :
    (rosserMoment s g 5 - rosserMoment s g 6 + rosserMoment s g 7 ≤
      r3BlockPolynomial 5 (∑ p ∈ s, g p) c) ∧
    (rosserMoment s g 6 - rosserMoment s g 7 + rosserMoment s g 8 ≤
      r3BlockPolynomial 6 (∑ p ∈ s, g p) c) := by
  have h5 := rosser_symmetric_moment_bounds s g hc hg 3
  have h6 := rosser_symmetric_moment_bounds s g hc hg 4
  have h7 := rosser_symmetric_moment_bounds s g hc hg 5
  have h8 := rosser_symmetric_moment_bounds s g hc hg 6
  norm_num [r3BlockPolynomial, Nat.factorial] at h5 h6 h7 h8 ⊢
  constructor <;> linarith

/-- Monotonicity by isolating H-H²/(n+1), an increasing and nonnegative
factor on the range 2H≤n+1. This includes all the numerical applications. -/
theorem r3_block_polynomial_mono {x y c : ℝ} (k : ℕ) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hc : 0 ≤ c) (hy : 2*y ≤ (k:ℝ)+2) :
    r3BlockPolynomial (k+1) x c ≤ r3BlockPolynomial (k+1) y c := by
  let a : ℝ := (k:ℝ)+2
  have ha : 0 < a := by dsimp [a]; positivity
  have hya : 2*y ≤ a := hy
  have hy0 : 0 ≤ y := hx.trans hxy
  have hpos : 0 ≤ x - x^2/a := by
    rw [sub_nonneg, div_le_iff₀ ha]
    nlinarith only [mul_nonneg hx (show 0 ≤ a-x by linarith)]
  have hinc : x - x^2/a ≤ y-y^2/a := by
    have h := mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ a-(x+y) by linarith)
    apply (mul_le_mul_iff_left₀ ha).mp
    field_simp [ha.ne']
    nlinarith only [h]
  have hfac : 0 < ((k+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have formula (t : ℝ) : r3BlockPolynomial (k+1) t c =
      (t^k*(t-t^2/a) + t^(k+3)/(a*(a+1)) + t^(k+1)*(((k:ℝ)+1)*c/2)) /
        ((k+1).factorial : ℝ) := by
    unfold r3BlockPolynomial
    push_cast
    simp only [pow_succ, a]
    ring
  rw [formula, formula]
  apply div_le_div_of_nonneg_right _ hfac.le
  apply add_le_add
  · apply add_le_add
    · exact mul_le_mul (pow_le_pow_left₀ hx hxy k) hinc hpos (pow_nonneg hy0 _)
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy _) (by positivity)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hxy _) (by positivity)

theorem r3_block_polynomial_nonneg {x c : ℝ} (k : ℕ) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hy : 2*x ≤ (k:ℝ)+2) : 0 ≤ r3BlockPolynomial (k+1) x c := by
  simpa [r3BlockPolynomial] using r3_block_polynomial_mono k (x := 0) le_rfl hx hc hy

/-- Numerical substitution in the three-term majorant, with positive volume. -/
theorem r3_block_deficits_at {x y c V v d e D E : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 2*y ≤ 6) (hc : 0 ≤ c) (hv : 0 < v) (hV : v ≤ V)
    (hd : d ≤ r3BlockPolynomial 5 x c / V) (he : e ≤ r3BlockPolynomial 6 x c / V)
    (hD : r3BlockPolynomial 5 y c / v < D) (hE : r3BlockPolynomial 6 y c / v < E) :
    d < D ∧ e < E := by
  have bound (k : ℕ) (h : 2*y ≤ (k:ℝ)+2) :
      r3BlockPolynomial (k+1) x c / V ≤ r3BlockPolynomial (k+1) y c / v :=
    div_le_div₀ (r3_block_polynomial_nonneg k (hx.trans hxy) hc h)
      (r3_block_polynomial_mono k hx hxy hc h) hv hV
  exact ⟨(hd.trans (bound 4 (by norm_num; linarith))).trans_lt hD,
    (he.trans (bound 5 (by norm_num; linarith))).trans_lt hE⟩

theorem r3_block_degree_four {x V d e : ℝ} (hx : 0 ≤ x) (hxy : x ≤ 1.193)
    (hV : 0.295 ≤ V) (hd : d ≤ r3BlockPolynomial 5 x (1/40) / V)
    (he : e ≤ r3BlockPolynomial 6 x (1/40) / V) : d < 0.0614 ∧ e < 0.0127 :=
  r3_block_deficits_at hx hxy (by norm_num) (by norm_num) (by norm_num) hV hd he
    (by norm_num [r3BlockPolynomial, Nat.factorial]) (by norm_num [r3BlockPolynomial, Nat.factorial])

theorem r3_block_first_large {x V d e : ℝ} (hx : 0 ≤ x) (hxy : x ≤ 1.107)
    (hV : 0.330 ≤ V) (hd : d ≤ r3BlockPolynomial 5 x 0.00025 / V)
    (he : e ≤ r3BlockPolynomial 6 x 0.00025 / V) : d < 0.0356 ∧ e < 0.0068 :=
  r3_block_deficits_at hx hxy (by norm_num) (by norm_num) (by norm_num) hV hd he
    (by norm_num [r3BlockPolynomial, Nat.factorial]) (by norm_num [r3BlockPolynomial, Nat.factorial])

theorem r3_block_second_short {x V d e : ℝ} (hx : 0 ≤ x) (hxy : x ≤ 0.96)
    (hV : 0.374 ≤ V) (hd : d ≤ r3BlockPolynomial 5 x (1/40) / V)
    (he : e ≤ r3BlockPolynomial 6 x (1/40) / V) : d < 0.020 ∧ e < 0.003 :=
  r3_block_deficits_at hx hxy (by norm_num) (by norm_num) (by norm_num) hV hd he
    (by norm_num [r3BlockPolynomial, Nat.factorial]) (by norm_num [r3BlockPolynomial, Nat.factorial])

theorem r3_block_first_below_six {x V d : ℝ} (hx : 0 ≤ x) (hxy : x ≤ 0.63)
    (hV : 0.51 ≤ V) (hd : d ≤ r3BlockPolynomial 5 x (1/40) / V) : d < 0.002 :=
  (r3_block_deficits_at hx hxy (by norm_num) (by norm_num) (by norm_num) hV hd le_rfl
    (by norm_num [r3BlockPolynomial, Nat.factorial])
    (show r3BlockPolynomial 6 0.63 (1/40) / 0.51 < 1 by norm_num [r3BlockPolynomial, Nat.factorial])).1

theorem r3_block_first_below_eight {x V d : ℝ} (hx : 0 ≤ x) (hxy : x ≤ 0.92)
    (hV : 0.385 ≤ V) (hd : d ≤ r3BlockPolynomial 5 x (1/40) / V) : d < 0.015 :=
  (r3_block_deficits_at hx hxy (by norm_num) (by norm_num) (by norm_num) hV hd le_rfl
    (by norm_num [r3BlockPolynomial, Nat.factorial])
    (show r3BlockPolynomial 6 0.92 (1/40) / 0.385 < 1 by norm_num [r3BlockPolynomial, Nat.factorial])).1

end OnePlusThree

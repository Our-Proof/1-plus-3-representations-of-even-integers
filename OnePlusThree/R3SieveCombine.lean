import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OnePlusThree

/-- In each pair the first entry is the relative upper excess and the second
is the relative lower deficit of one Bonferroni block. -/
def r3RelativeUpper : List (ℝ × ℝ) → ℝ
  | [] => 1
  | (d,_) :: bs => (1+d)*r3RelativeUpper bs

def r3RelativeLower : List (ℝ × ℝ) → ℝ
  | [] => 1
  | (d,e) :: bs => (1+d)*r3RelativeLower bs - (d+e)*r3RelativeUpper bs

def r3RelativePairs : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (d,_) :: bs => d*(bs.map Prod.fst).sum + r3RelativePairs bs

theorem r3Upper_relative_bounds (bs : List (ℝ × ℝ)) (h : ∀ b ∈ bs, 0 ≤ b.1) :
    1 ≤ r3RelativeUpper bs ∧ r3RelativeUpper bs - 1 ≤ r3RelativeUpper bs * (bs.map Prod.fst).sum := by
  induction bs with
  | nil => simp [r3RelativeUpper]
  | cons b bs ih =>
    rcases b with ⟨d,e⟩
    have hd := h (d,e) (by simp)
    change 0 ≤ d at hd
    obtain ⟨hg,hs⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [r3RelativeUpper, List.map_cons, List.sum_cons]
    constructor
    · nlinarith [mul_nonneg hd (show 0 ≤ r3RelativeUpper bs by linarith)]
    · have hmul := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 1+d)
      nlinarith [mul_nonneg hd (show 0 ≤ r3RelativeUpper bs - 1 by linarith),
        mul_nonneg (sq_nonneg d) (show 0 ≤ r3RelativeUpper bs by linarith)]

/-- The cost of the lower Bonferroni correction is bounded by the sum of
the lower deficits plus one term for each unordered pair of upper deficits. -/
theorem r3Lower_relative_bound (bs : List (ℝ × ℝ))
    (h : ∀ b ∈ bs, 0 ≤ b.1 ∧ 0 ≤ b.2) :
    1 - r3RelativeUpper bs * ((bs.map Prod.snd).sum + r3RelativePairs bs) ≤
      r3RelativeLower bs := by
  induction bs with
  | nil => simp [r3RelativeUpper, r3RelativeLower, r3RelativePairs]
  | cons b bs ih =>
    rcases b with ⟨d,e⟩
    obtain ⟨hd,he⟩ := h (d,e) (by simp)
    change 0 ≤ d at hd
    change 0 ≤ e at he
    have ht : ∀ b ∈ bs, 0 ≤ b.1 ∧ 0 ≤ b.2 := fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hold := ih ht
    obtain ⟨hg,hs⟩ := r3Upper_relative_bounds bs (fun b hb => (ht b hb).1)
    have hg₀ : 0 ≤ r3RelativeUpper bs := by linarith
    have hs₀ : 0 ≤ (bs.map Prod.fst).sum := List.sum_nonneg (by
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      exact (ht b hb).1)
    simp only [r3RelativeUpper, r3RelativeLower, r3RelativePairs, List.map_cons, List.sum_cons]
    nlinarith [mul_le_mul_of_nonneg_left hold (by linarith : 0 ≤ 1+d),
      mul_le_mul_of_nonneg_left hs hd, mul_nonneg hd (mul_nonneg he hg₀),
      mul_nonneg (sq_nonneg d) (mul_nonneg hg₀ hs₀)]

end OnePlusThree

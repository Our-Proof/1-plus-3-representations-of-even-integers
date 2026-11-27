import OnePlusThree.Moments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace OnePlusThree

/-- A factorial majorant for every other Bonferroni degree. -/
noncomputable def r3FactorialBlockTerm (H V : ℝ) (n k : ℕ) : ℝ :=
  H^(n+2*k) / ((n+2*k).factorial : ℝ) / V

private theorem r3_factorial_step (H V : ℝ) (n k : ℕ) :
    r3FactorialBlockTerm H V n (k+1) = r3FactorialBlockTerm H V n k * H^2 /
      (((n+2*k:ℕ):ℝ)+1) / (((n+2*k:ℕ):ℝ)+2) := by
  unfold r3FactorialBlockTerm
  rw [show n+2*(k+1) = (n+2*k+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ,
    div_eq_mul_inv, mul_inv_rev]
  ring

private theorem r3_factorial_ratio {H V : ℝ} (hH : 0 ≤ H) (hV : 0 < V) (n k : ℕ) :
    r3FactorialBlockTerm H V n (k+1) ≤ (H^2 / (((n:ℝ)+1)*((n:ℝ)+2))) *
      r3FactorialBlockTerm H V n k := by
  have ht : 0 ≤ r3FactorialBlockTerm H V n k := by unfold r3FactorialBlockTerm; positivity
  rw [r3_factorial_step, div_div]
  have hd : ((n:ℝ)+1)*((n:ℝ)+2) ≤ (((n+2*k:ℕ):ℝ)+1)*(((n+2*k:ℕ):ℝ)+2) := by
    gcongr <;> exact_mod_cast (show n ≤ n+2*k by omega)
  calc
    _ ≤ (r3FactorialBlockTerm H V n k * H^2) / (((n:ℝ)+1)*((n:ℝ)+2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hd
    _ = _ := by ring

private theorem r3_geometric_telescope (t : ℕ → ℝ) {r : ℝ} (hr : r < 1)
    (ht : ∀ k, 0 ≤ t k) (hstep : ∀ k, t (k+1) ≤ r*t k) (K : ℕ) :
    ∑ k ∈ Finset.range K, t k ≤ t 0 / (1-r) := by
  have aux (m : ℕ) : (1-r)*(∑ k ∈ Finset.range m, t k) + t m ≤ t 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih, hstep m]
  apply (le_div_iff₀ (by linarith : 0 < 1-r)).mpr
  linarith only [aux K, ht K]

private theorem r3_repeat_degrees (t : ℕ → ℝ) (K : ℕ) :
    ∑ j ∈ Finset.range (2*K), t (j/2) = 2 * ∑ k ∈ Finset.range K, t k := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2*(K+1)=2*K+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, show (2*K+1)/2=K by omega, show 2*K/2=K by omega]
    ring

/-- Each factorial majorant occurs at two consecutive block indices. This
bound on every finite prefix uses the sum of the full geometric majorant. -/
theorem r3_block_factorial_tail {H V : ℝ} (hH : 0 ≤ H) (hV : 0 < V) (n K : ℕ)
    (hr : H^2 / (((n:ℝ)+1)*((n:ℝ)+2)) < 1) :
    ∑ j ∈ Finset.range K, r3FactorialBlockTerm H V n (j/2) ≤
      2 * (H^n/(n.factorial:ℝ)/V) / (1-H^2/(((n:ℝ)+1)*((n:ℝ)+2))) := by
  have hn (j : ℕ) : 0 ≤ r3FactorialBlockTerm H V n j := by
    unfold r3FactorialBlockTerm
    positivity
  calc
    _ ≤ ∑ j ∈ Finset.range (2*K), r3FactorialBlockTerm H V n (j/2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun j _ _ => hn _)
    _ = 2 * ∑ k ∈ Finset.range K, r3FactorialBlockTerm H V n k := r3_repeat_degrees _ _
    _ ≤ 2 * (r3FactorialBlockTerm H V n 0 /
        (1-H^2/(((n:ℝ)+1)*((n:ℝ)+2)))) :=
      mul_le_mul_of_nonneg_left (r3_geometric_telescope _ hr hn (r3_factorial_ratio hH hV n) K)
        (by norm_num)
    _ = _ := by simp only [r3FactorialBlockTerm, Nat.mul_zero, Nat.add_zero]; ring

theorem r3_block_tail_constants (K : ℕ) :
    (∑ j ∈ Finset.range K, r3FactorialBlockTerm 1.193 0.295 7 (j/2)) < 0.005 ∧
    (∑ j ∈ Finset.range K, r3FactorialBlockTerm 1.193 0.295 8 (j/2)) < 0.00071 := by
  constructor
  · exact (r3_block_factorial_tail (by norm_num) (by norm_num) 7 K (by norm_num)).trans_lt
      (by norm_num [Nat.factorial])
  · exact (r3_block_factorial_tail (by norm_num) (by norm_num) 8 K (by norm_num)).trans_lt
      (by norm_num [Nat.factorial])

/-- The infinite majorants converge. The same strict rational bounds hold
for their sums because the geometric bound is strictly below each decimal. -/
theorem r3_block_factorial_tsum {H V : ℝ} (hH : 0 ≤ H) (hV : 0 < V) (n : ℕ)
    (hr : H^2 / (((n:ℝ)+1)*((n:ℝ)+2)) < 1) :
    Summable (fun j : ℕ => r3FactorialBlockTerm H V n (j/2)) ∧
    (∑' j : ℕ, r3FactorialBlockTerm H V n (j/2)) ≤
      2 * (H^n/(n.factorial:ℝ)/V) / (1-H^2/(((n:ℝ)+1)*((n:ℝ)+2))) := by
  have bounds := fun K => r3_block_factorial_tail hH hV n K hr
  have positive (j : ℕ) : 0 ≤ r3FactorialBlockTerm H V n (j/2) := by
    unfold r3FactorialBlockTerm
    positivity
  have convergence := summable_of_sum_range_le positive bounds
  exact ⟨convergence, convergence.tsum_le_of_sum_range_le bounds⟩

theorem r3_block_infinite_tail_constants :
    (∑' j : ℕ, r3FactorialBlockTerm 1.193 0.295 7 (j/2)) < 0.005 ∧
    (∑' j : ℕ, r3FactorialBlockTerm 1.193 0.295 8 (j/2)) < 0.00071 := by
  constructor
  · exact (r3_block_factorial_tsum (by norm_num) (by norm_num) 7 (by norm_num)).2.trans_lt
      (by norm_num [Nat.factorial])
  · exact (r3_block_factorial_tsum (by norm_num) (by norm_num) 8 (by norm_num)).2.trans_lt
      (by norm_num [Nat.factorial])

end OnePlusThree

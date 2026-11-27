import OnePlusThree.R3PrimeCount
import OnePlusThree.R3MiddleCosts

open scoped BigOperators
namespace OnePlusThree

/-- The normalized C bound simultaneously uses the wheel count and,
above logarithmic endpoint sixteen, the prime counting function. -/
theorem r3Middle_count_upper
    (theta : ∀ x : ℝ, 40 ≤ x → Chebyshev.theta x ≤ 1.2*x)
    {s b : ℝ} (hs : 0 < s) (hsb : s ≤ b)
    (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime ∧ 58 < q ∧ Real.log q ≤ s) :
    (∑ q ∈ P, (1-Real.log q/b)) / Real.exp s ≤ r3MiddleC s b := by
  have hb := hs.trans_le hsb
  have hsub : P ⊆ (primesThroughReal (Real.exp s)).filter (fun q => 58 < q) := by
    intro q hq
    obtain ⟨hp,h58,hlog⟩ := hP q hq
    exact Finset.mem_filter.mpr ⟨mem_primesThroughReal.mpr
      ⟨(Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp hlog, hp⟩,h58⟩
  have wt (q : ℕ) (h : q ∈ primesThroughReal (Real.exp s)) : 0 ≤ 1-Real.log q/b := by
    obtain ⟨hq,hp⟩ := mem_primesThroughReal.mp h
    exact sub_nonneg.mpr ((div_le_one hb).mpr
      (((Real.log_le_iff_le_exp (by exact_mod_cast hp.pos)).mpr hq).trans hsb))
  have hfirst := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun q h _ => wt q (Finset.mem_filter.mp h).1)).trans (r3_weighted_prime_count_after_58 hs.le hsb hb)
  have h₁ : (∑ q ∈ P, (1-Real.log q/b))/Real.exp s ≤
      0.164*(1+(1-s)/b)+256*Real.exp (-s) := by
    apply (div_le_div_of_nonneg_right hfirst (Real.exp_pos _).le).trans_eq
    rw [Real.exp_neg]; field_simp; ring
  unfold r3MiddleC
  split
  · rename_i hs'
    refine le_min h₁ ?_
    have hsecond := (Finset.sum_le_sum_of_subset_of_nonneg (hsub.trans (Finset.filter_subset ..))
      (fun q h _ => wt q h)).trans (r3_weighted_prime_count theta hs' hsb)
    apply (div_le_div_of_nonneg_right hsecond (Real.exp_pos _).le).trans_eq
    have hex : Real.exp (s/2) = Real.exp (-s/2)*Real.exp s := by
      rw [←Real.exp_add]; congr 1; ring
    rw [hex]; field_simp <;> ring
  · exact h₁

/-- Bound one moving trial as a product of its normalized count at A and
its rowwise upper support Q. The set may be any subset of the bin. -/
theorem r3Middle_one_trial_fee
    (theta : ∀ x : ℝ, 40 ≤ x → Chebyshev.theta x ≤ 1.2*x)
    {A L s S Q : ℝ} (hA : 70 ≤ A) (hAL : A ≤ L)
    (hs : 0 < s) (hsS : s ≤ S) (hSB : S ≤ 0.43*L)
    (hratio : s/A ≤ S/L) (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 58 < q ∧ Real.log q ≤ S)
    (c : ℕ) (hc : L^2*Real.exp (S-L/2)*(c:ℝ) ≤ Q) :
    L^2*Real.exp (-L/2)*(∑ q ∈ P, (1-Real.log q/(0.43*L)))*(c:ℝ)
      ≤ r3MiddleC s (0.43*A)*Q := by
  have hA₀ : 0 < A := by linarith
  have hL₀ : 0 < L := by linarith
  have hrat : s/(0.43*A) ≤ S/(0.43*L) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [(div_le_div_iff₀ hA₀ hL₀).mp hratio]
  have hC := (r3Middle_count_upper theta (hs.trans_le hsS) hSB P hP).trans
    (r3Middle_C_decreases hs hsS (by positivity) (by linarith) hSB hrat)
  have hw : 0 ≤ ∑ q ∈ P, (1-Real.log q/(0.43*L)) := by
    apply Finset.sum_nonneg
    intro q hq
    exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < 0.43*L)).mpr ((hP q hq).2.2.trans hSB))
  have hr := mul_le_mul hC hc (by positivity : 0 ≤ L^2*Real.exp (S-L/2)*(c:ℝ))
    ((div_nonneg hw (Real.exp_pos S).le).trans hC)
  apply le_trans _ hr
  apply le_of_eq
  rw [show S-L/2 = S+(-L/2) by ring, Real.exp_add]
  field_simp

end OnePlusThree

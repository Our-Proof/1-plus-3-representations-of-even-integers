import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import OnePlusThree.R3Scalar

open scoped BigOperators
namespace OnePlusThree

/-- Count the two possible residues in each period of six starting at 41. -/
theorem r3_tail_block_prime_count (s : Finset ℕ) {u : ℝ} (hu : 41 ≤ u)
    (hprime : ∀ p ∈ s, p.Prime ∧ 41 ≤ p ∧ (p:ℝ) ≤ u) :
    (s.card : ℝ) ≤ (u-41)/3 + 2 := by
  classical
  by_cases hs : s.Nonempty
  · let m := s.max' hs
    have hm := hprime m (s.max'_mem hs)
    let code (p : ℕ) := 2*((p-41)/6) + (p-41)%6/2
    have hres {p : ℕ} (hp : p ∈ s) : (p-41)%6 = 0 ∨ (p-41)%6 = 2 := by
      obtain ⟨hp',h41,_⟩ := hprime p hp
      obtain ⟨k,hk⟩ := hp'.odd_of_ne_two (by omega)
      have hthree : ¬3 ∣ p := by
        intro h
        rcases (Nat.dvd_prime hp').mp h with ht | ht <;> omega
      omega
    have hbound : s.card ≤ 2*((m-41)/6)+2 := by
      rw [← Finset.card_range (2*((m-41)/6)+2)]
      apply Finset.card_le_card_of_injOn code
      · intro p hp
        apply Finset.mem_range.mpr
        have hpm : p ≤ m := s.le_max' p hp
        have hpr := hres hp
        dsimp [code]
        omega
      · intro p hp q hq heq
        have hp' := hres hp
        have hq' := hres hq
        have hp41 := (hprime p hp).2.1
        have hq41 := (hprime q hq).2.1
        dsimp [code] at heq
        omega
    have hnat : 3*s.card ≤ m-41+6 := by omega
    have hreal : 3*(s.card:ℝ) ≤ (m:ℝ)-41+6 := by
      have hc : 3*(s.card:ℝ)+41 ≤ (m:ℝ)+6 := by
        exact_mod_cast (show 3*s.card+41 ≤ m+6 by omega)
      linarith
    linarith [hm.2.2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty, Nat.cast_zero]
    linarith

theorem r3_four_subset_bound (k : ℕ) :
    (∑ i ∈ Finset.range 5, (k.choose i : ℝ)) ≤ ((k:ℝ)+4)^4 / 24 := by
  apply (Finset.sum_le_sum fun i _ => Nat.choose_le_pow_div (α := ℝ) i k).trans
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k:ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 3]

theorem r3_four_block_count (s : Finset ℕ) {u : ℝ} (hu : 41 ≤ u)
    (hprime : ∀ p ∈ s, p.Prime ∧ 41 ≤ p ∧ (p:ℝ) ≤ u) :
    (∑ i ∈ Finset.range 5, (s.card.choose i : ℝ)) ≤ (u-23)^4/(24*3^4) := by
  have hk := r3_tail_block_prime_count s hu hprime
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (s.card:ℝ)+4)
    (show (s.card:ℝ)+4 ≤ (u-23)/3 by linarith) 4
  exact (r3_four_subset_bound s.card).trans (by linarith only [hh])

theorem r3_five_block_count (s : Finset ℕ) {u : ℝ} (hu : 41 ≤ u)
    (hprime : ∀ p ∈ s, p.Prime ∧ 41 ≤ p ∧ (p:ℝ) ≤ u) :
    (s.card.choose 5 : ℝ) ≤ u^5/(120*3^5) := by
  have hk := r3_tail_block_prime_count s hu hprime
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) s.card) (show (s.card:ℝ) ≤ u/3 by linarith) 5
  have h := Nat.choose_le_pow_div (α := ℝ) 5 s.card
  norm_num at h
  linarith only [h, hh]

private noncomputable def r3FirstBlockRatio (v : ℝ) : ℝ := (v-23)^4 * v^(-(51/8:ℝ))

private theorem r3_first_block_derivative {v : ℝ} (hv : 0 < v) :
    HasDerivAt r3FirstBlockRatio
      ((v-23)^3*v^(-(51/8:ℝ)-1)*(1173/8 - 19/8*v)) v := by
  have hpow : v ^ (-(51 / 8 : ℝ)) = v ^ (-(51/8:ℝ) - 1) * v := by
    nth_rw 1 [show -(51/8:ℝ) = (-(51/8:ℝ)-1)+1 by ring]
    rw [Real.rpow_add hv, Real.rpow_one]
  have hd := (((hasDerivAt_id v).sub_const 23).pow 4).mul
    (Real.hasDerivAt_rpow_const (p := -(51/8:ℝ)) (Or.inl hv.ne'))
  convert hd using 1
  · rfl
  dsimp
  rw [hpow]
  ring

theorem r3_first_block_ratio_max {v : ℝ} (hv : 41 ≤ v) :
    r3FirstBlockRatio v ≤ r3FirstBlockRatio (1173/19) := by
  by_cases h : v ≤ 1173/19
  · have hm : MonotoneOn r3FirstBlockRatio (Set.Icc 41 (1173/19)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      · intro x hx
        exact (r3_first_block_derivative (show 0 < x by linarith [hx.1])).continuousAt.continuousWithinAt
      · intro x hx
        have ht := interior_subset hx
        exact (r3_first_block_derivative (show 0 < x by linarith [ht.1])).differentiableAt.differentiableWithinAt
      · intro x hx
        have ht := interior_subset hx
        have hpos : 0 < x := by linarith [ht.1]
        rw [(r3_first_block_derivative hpos).deriv]
        exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith [ht.1]) _) (Real.rpow_nonneg hpos.le _))
          (by linarith [ht.2])
    exact hm ⟨hv,h⟩ ⟨by norm_num,le_rfl⟩ h
  · have hm : AntitoneOn r3FirstBlockRatio (Set.Ici (1173/19)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      · intro x hx
        have h₁ : 1173/19 ≤ x := hx
        exact (r3_first_block_derivative (show 0 < x by linarith)).continuousAt.continuousWithinAt
      · intro x hx
        have h₁ : 1173/19 ≤ x := interior_subset hx
        exact (r3_first_block_derivative (show 0 < x by linarith)).differentiableAt.differentiableWithinAt
      · intro x hx
        have h₁ : 1173/19 ≤ x := interior_subset hx
        have hpos : 0 < x := by linarith
        rw [(r3_first_block_derivative hpos).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hpos.le _)) (by linarith)
    exact hm (show (1173/19:ℝ) ≤ 1173/19 from le_rfl) (le_of_not_ge h) (le_of_not_ge h)

theorem r3_first_block_support_saving {v : ℝ} (hv : 41 ≤ v) :
    2^11 * ((v-23)^4/(24*3^4)) < 0.00001 * v^(51/8:ℝ) := by
  have h₀ : 0 < v := by linarith
  have h := r3_first_block_ratio_max hv
  have hpeak : (2^11/(24*3^4):ℝ) * r3FirstBlockRatio (1173/19) < 0.00001 := by
    unfold r3FirstBlockRatio
    rw [Real.rpow_def_of_pos (by norm_num)]
    r3_decimal
  have hbound := (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2^11/(24*3^4))).trans_lt hpeak
  unfold r3FirstBlockRatio at hbound
  rw [Real.rpow_neg h₀.le, ← div_eq_mul_inv, ← mul_div_assoc] at hbound
  have hresult := (div_lt_iff₀ (Real.rpow_pos_of_pos h₀ (51/8:ℝ))).mp hbound
  linarith only [hresult]

noncomputable def r3BlockDegree (j : ℕ) : ℝ := 4 + 2 * ((j/2 : ℕ):ℝ)

private noncomputable def r3ResidualDegree (j : ℕ) : ℝ :=
  51/8 + 3*((j/2:ℕ):ℝ) + (3/4)*((j%2:ℕ):ℝ)

private theorem r3_residual_step (j : ℕ) :
    r3ResidualDegree j = r3BlockDegree j + r3ResidualDegree (j+1)/3 := by
  have hdiv : (j+1)/2 = j/2+j%2 := by omega
  unfold r3ResidualDegree r3BlockDegree
  rw [hdiv, Nat.cast_add]
  rcases (show j%2=0 ∨ j%2=1 by omega) with h | h
  · rw [h, show (j+1)%2=1 by omega]; push_cast; ring
  · rw [h, show (j+1)%2=0 by omega]; push_cast; ring

theorem r3_truncated_block_degrees (J : ℕ) :
    (∑ j ∈ Finset.range J, r3BlockDegree j / 3^j) ≤ 51/8 - 6/3^J := by
  have heq (n : ℕ) : (∑ j ∈ Finset.range n, r3BlockDegree j / 3^j) =
      51/8 - r3ResidualDegree n / 3^n := by
    induction n with
    | zero => norm_num [r3ResidualDegree]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ, r3_residual_step n]
      ring
  rw [heq]
  have h6 : 6 ≤ r3ResidualDegree J := by
    unfold r3ResidualDegree
    linarith only [Nat.cast_nonneg (α := ℝ) (J/2), Nat.cast_nonneg (α := ℝ) (J%2)]
  linarith only [div_le_div_of_nonneg_right h6 (by positivity : 0 ≤ (3:ℝ)^J)]

end OnePlusThree

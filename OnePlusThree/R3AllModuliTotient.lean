import OnePlusThree.PaperInsertion
import OnePlusThree.Progression

open scoped BigOperators
namespace OnePlusThree

private theorem r3_prod_le_card_mul (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, p) ≤ (s.card + 1) * ∏ p ∈ s, (p-1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hmax ih =>
    have hp := hs p (Finset.mem_insert_self p s)
    have hs' (q) (hq : q ∈ s) := hs q (Finset.mem_insert_of_mem hq)
    have hnot : p ∉ s := fun h => (hmax p h).false
    have hsub : s ⊆ Finset.Ico 2 p := fun q hq => Finset.mem_Ico.mpr ⟨hs' q hq, hmax q hq⟩
    have hcard := Finset.card_le_card hsub
    simp only [Nat.card_Ico] at hcard
    have hle : p * (s.card+1) ≤ (s.card + 1 + 1) * (p-1) := by
      have hpred : p - 1 + 1 = p := by omega
      have : s.card + 1 ≤ p-1 := by omega
      calc
        p * (s.card+1) = (s.card+1)*(p-1) + (s.card+1) := by
          nth_rw 1 [← hpred]; ring
        _ ≤ (s.card+1)*(p-1) + (p-1) := Nat.add_le_add_left this _
        _ = _ := by ring
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot]
    calc
      _ ≤ p * ((s.card + 1) * ∏ q ∈ s, (q-1)) := Nat.mul_le_mul_left _ (ih hs')
      _ = (p * (s.card+1)) * ∏ q ∈ s, (q-1) := by ring
      _ ≤ ((s.card+1+1) * (p-1)) * ∏ q ∈ s, (q-1) := Nat.mul_le_mul_right _ hle
      _ = _ := by ring

theorem r3_le_card_mul_totient (d : ℕ) :
    d ≤ (d.primeFactors.card + 1) * d.totient := by
  let s := d.primeFactors
  have h (p) (hp : p ∈ s) : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
  have hprod : 0 < ∏ p ∈ s, (p-1) :=
    Finset.prod_pos fun p hp => by have := h p hp; omega
  apply le_of_mul_le_mul_right _ hprod
  calc
    _ = d.totient * ∏ p ∈ s, p := (Nat.totient_mul_prod_primeFactors d).symm
    _ ≤ d.totient * ((s.card+1) * ∏ p ∈ s, (p-1)) := Nat.mul_le_mul_left _ (r3_prod_le_card_mul s h)
    _ = _ := by dsimp [s]; ring

theorem r3_odd_card_le_log (d : ℕ) (ho : Odd d) :
    (d.primeFactors.card : ℝ) ≤ Real.log d := by
  rw [Real.log_nat_eq_sum_factorization d]
  simp only [Finsupp.sum, Nat.support_factorization]
  calc
    _ = ∑ _p ∈ d.primeFactors, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hprime, hdvd, hn⟩ := Nat.mem_primeFactors.mp hp
      have hodd := ho.of_dvd_nat hdvd
      have h2 := hprime.two_le
      obtain ⟨k,hk⟩ := hodd
      have h3 : 3 ≤ p := by omega
      have hlog : 1 ≤ Real.log (p : ℝ) := by
        rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
        exact Real.exp_one_lt_three.le.trans (by exact_mod_cast h3)
      have hf : (1 : ℝ) ≤ d.factorization p := by
        exact_mod_cast hprime.factorization_pos_of_dvd hn hdvd
      exact hlog.trans (by simpa using mul_le_mul_of_nonneg_right hf (by linarith : 0 ≤ Real.log p))

theorem r3_large_modulus_main {N d : ℕ} (hL : 42.83 ≤ Real.log N) (ho : Odd d)
    (hd : Real.sqrt N < (d : ℝ)) :
    (N : ℝ) / 2 / d.totient ≤ 0.27 * Real.log N * Real.sqrt N := by
  have hN : 0 < (N : ℝ) := by
    by_contra! h
    have : N = 0 := by exact_mod_cast (le_antisymm h (Nat.cast_nonneg N))
    norm_num [this] at hL
  have hu := Real.sqrt_pos.mpr hN
  have hd' : 0 < (d : ℝ) := hu.trans hd
  have hφ : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by exact_mod_cast hd')
  have hcard : (d : ℝ) ≤ (d.primeFactors.card + 1 : ℝ) * d.totient := by
    exact_mod_cast r3_le_card_mul_totient d
  have hφ' : (d : ℝ) ≤ (1 + Real.log d) * d.totient :=
    hcard.trans (mul_le_mul_of_nonneg_right (by linarith [r3_odd_card_le_log d ho]) hφ.le)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hd' hu)
  rw [Real.log_div (ne_of_gt hd') hu.ne', Real.log_sqrt hN.le] at hlog
  have hdiv : 1 ≤ (d : ℝ) / Real.sqrt N := (one_le_div hu).mpr hd.le
  have hg : (1 + Real.log d) ≤ (1 + Real.log N / 2) * ((d : ℝ)/Real.sqrt N) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdiv) (show 0 ≤ Real.log N/2 by linarith)]
  have hmajor : (N : ℝ) ≤ (1 + Real.log N/2) * Real.sqrt N * d.totient := by
    have hb : (d : ℝ) ≤ ((1 + Real.log N / 2) * ((d : ℝ)/Real.sqrt N)) * d.totient :=
      hφ'.trans (mul_le_mul_of_nonneg_right (by linarith only [hg]) hφ.le)
    field_simp [hu.ne'] at hb
    have hcancel : Real.sqrt N ≤ (1 + Real.log N / 2) * d.totient := by
      apply (mul_le_mul_iff_right₀ hd').mp
      nlinarith only [hb]
    nlinarith only [mul_le_mul_of_nonneg_right hcancel hu.le, Real.sq_sqrt hN.le]
  apply (div_le_iff₀ hφ).mpr
  nlinarith only [hmajor, mul_nonneg (show 0 ≤ 0.27 * Real.log N - (1 + Real.log N/2)/2 by linarith)
    (mul_nonneg hu.le hφ.le)]

end OnePlusThree

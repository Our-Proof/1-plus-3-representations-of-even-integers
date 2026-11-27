import OnePlusThree.R3LowTrials
import OnePlusThree.R3PrimeCount

open scoped BigOperators

namespace OnePlusThree

theorem r3Low_middle_main {L : ℝ} (hL : L ∈ Set.Icc 42.83 70) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ 58 ≤ (q:ℝ) ∧ (q:ℝ) ≤ Real.exp (0.43*L))
    (hprime : ∀ a, Real.log 40 ≤ a → a < 0.43*L → ∀ T : Finset ℕ, T ⊆ r3PrimeBin a (0.43*L) →
      (∑ q ∈ T, (1-Real.log q/(0.43*L))/((q:ℝ)-1)) ≤ r3PrimeW a (0.43*L))
    (htangent : r3PrimeW (Real.log 58) (0.43*L) ≤ 0.213+0.01423*L) :
    (∑ q ∈ S, ((1-Real.log q/(0.43*L))/((q:ℝ)-1)) *
      tailSieveVolume (r3LowCutoff L (Real.log q)))/(72/43) ≤ r3LowMain L := by
  have h6 : Real.log 58 < 6 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    have h := pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num : (0:ℝ) ≤ 2) (by decide : 6 ≠ 0)
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have h40 : Real.log (40:ℝ) ≤ Real.log 58 := Real.log_le_log (by norm_num) (by norm_num)
  have ht (a : ℝ) (ha : Real.log 40 ≤ a) (hb : a < 0.43*L) :
      (∑ q ∈ S.filter (fun q : ℕ => a < Real.log q), (1-Real.log q/(0.43*L))/((q:ℝ)-1)) ≤
      r3PrimeW a (0.43*L) := by
    apply hprime a ha hb
    intro q hq
    obtain ⟨hm,hq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hpr,_,hu⟩ := hS q hm
    exact mem_r3PrimeBin.mpr ⟨hpr,((Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr hpr.pos)).mp hq).le,hu⟩
  apply r3Low_weighted_trials
  · apply le_trans _ htangent
    apply hprime (Real.log 58) h40 (by linarith [hL.1])
    intro q hq
    obtain ⟨hp,hl,hu⟩ := hS q hq
    exact mem_r3PrimeBin.mpr ⟨hp,by rw [Real.exp_log (by norm_num : (0:ℝ)<58)]; exact hl,hu⟩
  · exact ht _ (by linarith [hL.1]) (by linarith [hL.2])
  · exact ht _ (by linarith [hL.1]) (by linarith [hL.2])

theorem r3Low_middle_count {L : ℝ} (hL : L ∈ Set.Icc 42.83 70) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime ∧ 58 ≤ (q:ℝ) ∧ (q:ℝ) ≤ Real.exp (0.43*L)) :
    (∑ q ∈ S, (1-Real.log q/(0.43*L)) *
      (2:ℝ)^(oddPrimesBefore (r3LowCutoff L (Real.log q))).card) ≤
      2016*r3LowPrimeCount (L/2-14) (0.43*L) +
      30*r3LowPrimeCount (L/2-9) (0.43*L) + 2*r3LowPrimeCount (0.43*L) (0.43*L) := by
  classical
  have hb : 0 < 0.43*L := by linarith [hL.1]
  have strict58 (q : ℕ) (hq : q ∈ S) : 58 < q := by
    have h : 58 ≤ q := by exact_mod_cast (hS q hq).2.1
    have hn : q ≠ 58 := fun h => (by decide : ¬Nat.Prime 58) (h ▸ (hS q hq).1)
    omega
  have mass (T : Finset ℕ) (s : ℝ) (hsub : T ⊆ S) (ht : ∀ q ∈ T, (q:ℝ) ≤ Real.exp s)
      (hs : 0 ≤ s) (hsb : s ≤ 0.43*L) :
      (∑ q ∈ T, (1-Real.log q/(0.43*L))) ≤ r3LowPrimeCount s (0.43*L) := by
    apply le_trans _ (r3_weighted_prime_count_after_58 hs hsb hb)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      exact Finset.mem_filter.mpr ⟨mem_primesThroughReal.mpr ⟨ht q hq,(hS q (hsub hq)).1⟩,
        strict58 q (hsub hq)⟩
    · intro q hq _
      obtain ⟨hu,hp⟩ := mem_primesThroughReal.mp (Finset.mem_filter.mp hq).1
      exact sub_nonneg.mpr ((div_le_one hb).mpr (((Real.log_le_iff_le_exp
        (Nat.cast_pos.mpr hp.pos)).mpr hu).trans hsb))
  have truncated (s : ℝ) (hs : 0 ≤ s) (hsb : s ≤ 0.43*L) :
      (∑ q ∈ S.filter (fun q : ℕ => Real.log q ≤ s), (1-Real.log q/(0.43*L))) ≤
        r3LowPrimeCount s (0.43*L) := by
    apply mass _ s (Finset.filter_subset ..) _ hs hsb
    intro q hq
    obtain ⟨h,hq⟩ := Finset.mem_filter.mp hq
    exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (hS q h).1.pos)).mp hq
  apply r3Low_support_trials
  · exact truncated _ (by linarith [hL.1]) (by linarith [hL.2])
  · exact truncated _ (by linarith [hL.1]) (by linarith [hL.2])
  · exact mass S _ (fun _ h => h) (fun q hq => (hS q hq).2.2) hb.le le_rfl

end OnePlusThree

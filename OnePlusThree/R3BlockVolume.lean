import OnePlusThree.R3BlockEnvelope
import OnePlusThree.Product

open scoped BigOperators
namespace OnePlusThree

private def r3OddPrimesNat (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun p => p.Prime ∧ 3 ≤ p

private theorem r3Volume_primes (n : ℕ) : oddPrimesBefore (n:ℝ) = r3OddPrimesNat n := by
  ext p
  simp only [mem_oddPrimesBefore, r3OddPrimesNat, Finset.mem_filter, Finset.mem_range, Nat.cast_lt]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem r3_small_volume_anchors :
    (0.19746 < tailSieveVolume 41) ∧ (0.133 < tailSieveVolume 240) ∧
    tailSieveVolume 14 = 0.2578125 ∧ tailSieveVolume 6 = 0.375 := by
  have p41 : r3OddPrimesNat 41 = {37,31,29,23,19,17,13,11,7,5,3} := by decide
  have p240 : r3OddPrimesNat 240 = {239,233,229,227,223,211,199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3} := by decide
  have p14 : r3OddPrimesNat 14 = {13,11,7,5,3} := by decide
  have p6 : r3OddPrimesNat 6 = {5,3} := by decide
  refine ⟨?_,?_,?_,?_⟩
  · change 0.19746 < tailSieveVolume ((41:ℕ):ℝ)
    rw [tailSieveVolume_eq_prod, r3Volume_primes, p41]
    norm_num [Finset.prod_insert]
  · change 0.133 < tailSieveVolume ((240:ℕ):ℝ)
    rw [tailSieveVolume_eq_prod, r3Volume_primes, p240]
    norm_num [Finset.prod_insert]
  · change tailSieveVolume ((14:ℕ):ℝ) = 0.2578125
    rw [tailSieveVolume_eq_prod, r3Volume_primes, p14]
    norm_num [Finset.prod_insert]
  · change tailSieveVolume ((6:ℕ):ℝ) = 0.375
    rw [tailSieveVolume_eq_prod, r3Volume_primes, p6]
    norm_num [Finset.prod_insert]

/-- The product at 240 and the prime-product bound give a scale-independent
lower bound for the odd-prime sieve volume. -/
theorem r3_tail_volume_gt_070 {b : ℝ} (hb : 12 ≤ b)
    (ratio : tailSieveVolume 240 / tailSieveVolume (Real.exp b) ≤
      r3PrimeVolumeBound (Real.log 240) b) :
    0.70 < tailSieveVolume (Real.exp b)*b := by
  have hlog : (5.48:ℝ) < Real.log 240 := by r3_decimal
  have heta := r3_block_eta_antitone (by norm_num : (0:ℝ)<5.48) (by norm_num : (0:ℝ)<12)
    hlog.le hb
  have hfix : r3PrimeEta 5.48 12 + 2/238 < 0.038 := by unfold r3PrimeEta; r3_decimal <;> ring
  have he : Real.exp (r3PrimeEta (Real.log 240) b + 2 / (Real.exp (Real.log 240)-2)) ≤
      Real.exp 0.038 := by
    rw [Real.exp_log (by norm_num)]
    apply Real.exp_le_exp.mpr
    norm_num only at *
    linarith
  have hlog0 : 0 < Real.log (240:ℝ) := by linarith
  have hV := tailSieveVolume_pos (Real.exp b)
  have hratio := (div_le_iff₀ hV).mp (ratio.trans (mul_le_mul_of_nonneg_left he
    (div_nonneg (by linarith) hlog0.le)))
  have hpre : 0.133 * 5.48 < tailSieveVolume 240 * Real.log 240 :=
    mul_lt_mul_of_pos_right r3_small_volume_anchors.2.1 hlog0 |>.trans'
      (mul_lt_mul_of_pos_left hlog (by norm_num))
  have hh : tailSieveVolume 240 * Real.log 240 ≤
      (tailSieveVolume (Real.exp b)*b) * Real.exp 0.038 := by
    calc
      _ ≤ ((b / Real.log 240 * Real.exp 0.038) * tailSieveVolume (Real.exp b)) * Real.log 240 :=
        mul_le_mul_of_nonneg_right hratio hlog0.le
      _ = _ := by field_simp [hlog0.ne']
  have hybrid : (0.70:ℝ) * Real.exp 0.038 < 0.133*5.48 := by r3_decimal
  exact (mul_lt_mul_iff_left₀ (Real.exp_pos _)).mp (hybrid.trans (hpre.trans_le hh))

end OnePlusThree

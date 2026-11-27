import OnePlusThree.R3LowCosts
import OnePlusThree.R3LowTangency
import OnePlusThree.R3Scalar

namespace OnePlusThree

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem r3Low_tangent_constants :
    8.777 < r3LowTangentConstant ∧ r3LowTangentConstant < 8.779 := by
  unfold r3LowTangentConstant
  constructor <;> r3_decimal <;> simp only [div_eq_mul_inv,inv_pow] <;> ring_nf

theorem r3Low_tangent_value : r3PrimeW (Real.log 58) 25.8 < 1.066607 := by
  unfold r3PrimeW
  rw [Real.exp_log (by norm_num : (0:ℝ)<58)]
  r3_decimal <;> simp only [div_eq_mul_inv,inv_pow] <;> ring_nf

theorem r3Low_tangent_uniform {L : ℝ} (hL : L ∈ Set.Icc 42.83 70) :
    r3PrimeW (Real.log 58) (0.43*L) ≤ 0.213+0.01423*L :=
  r3Low_fixed_tangent hL r3Low_tangent_constants r3Low_tangent_value

theorem r3Low_weight_endpoints :
    r3PrimeW (42.83/2-14) (0.43*42.83) < 0.31961 ∧
    r3PrimeW (42.83/2-9) (0.43*42.83) < 0.06908 ∧
    r3PrimeW (70/2-14) (0.43*70) < 0.05772 ∧
    r3PrimeW (70/2-9) (0.43*70) < 0.01022 := by
  unfold r3PrimeW
  refine ⟨?_,?_,?_,?_⟩ <;> r3_decimal <;> simp only [div_eq_mul_inv,inv_pow] <;> ring_nf

theorem r3Low_main_endpoints : r3LowMain 42.83 < 0.11851 ∧ r3LowMain 70 < 0.14616 := by
  unfold r3LowMain r3PrimeW
  constructor <;> r3_decimal <;> simp only [div_eq_mul_inv,inv_pow] <;> ring_nf

theorem r3Low_progression_endpoints :
    r3LowProgression 42.83 < 0.02308 ∧ r3LowProgression 70 < 0.00624 := by
  rw [r3Low_progression_expand (by norm_num : (0:ℝ) < 42.83),
    r3Low_progression_expand (by norm_num : (0:ℝ) < 70)]
  unfold r3LowProgressionExpanded
  constructor <;> r3_decimal

theorem r3Low_fee_endpoints :
    2.55*42.83*Real.exp (-42.83/4) < 0.00245 ∧
    2.55*70*Real.exp (-70/4) < 0.000005 := by
  constructor <;> r3_decimal

theorem r3Low_excess_endpoints : 0.004 < r3LowExcess 42.83 ∧ 0.004 < r3LowExcess 70 := by
  obtain ⟨ha,hb⟩ := r3Low_main_endpoints
  obtain ⟨hc,hd⟩ := r3Low_progression_endpoints
  obtain ⟨he,hf⟩ := r3Low_fee_endpoints
  unfold r3LowExcess
  constructor <;> linarith

end OnePlusThree

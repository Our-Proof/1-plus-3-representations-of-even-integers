import OnePlusThree.R3MiddleCosts
import OnePlusThree.R3LowSquare
import OnePlusThree.R3SquareFees

open scoped BigOperators
namespace OnePlusThree

theorem r3Middle_volume_positive (A : ℝ) : 0 < r3MiddleVolume A := by
  unfold r3MiddleVolume
  have ht : 0 < Real.log 41 := Real.log_pos (by norm_num)
  dsimp only
  split
  · exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  · positivity

private theorem middle_residue_fee_decreases {A L : ℝ} (hA : 70 ≤ A) (hAL : A ≤ L) :
    L/(Real.exp (0.06*L)-2) ≤ A/(Real.exp (0.06*A)-2) := by
  have ha : 0 < A := by linarith
  have eA := Real.exp_pos (0.06*A)
  have hh : 2 < Real.exp (0.06*A) := by linarith [Real.add_one_le_exp (0.06*A)]
  have eAL : Real.exp (0.06*A) ≤ Real.exp (0.06*L) := Real.exp_le_exp.mpr (by linarith)
  have hx : Real.exp (0.06*A)*(0.06*(L-A)+1) ≤ Real.exp (0.06*L) := by
    calc
      _ ≤ Real.exp (0.06*A)*Real.exp (0.06*(L-A)) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) eA.le
      _ = _ := by rw [←Real.exp_add]; congr 1; ring
  have hscale : Real.exp (0.06*A)-2 ≤ (0.06*A)*Real.exp (0.06*A) := by
    nlinarith [mul_nonneg (show 0 ≤ 0.06*A-1 by linarith) eA.le]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hx ha.le,
    mul_le_mul_of_nonneg_left hscale (sub_nonneg.mpr hAL)]

theorem r3Middle_square_fees {A L V : ℝ} (hA : 70 ≤ A) (hAL : A ≤ L)
    (hV : 0 < V) (hvolume : r3MiddleVolume A ≤ L*V)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ Real.exp (0.06*L) ≤ (p:ℝ)) :
    ((∑ q ∈ S, 1/((q:ℝ)*(q-1))) + weightedReductionError L)/V ≤ r3MiddleSquare A := by
  have hA₀ : 0 < A := by linarith
  have hL₀ : 0 < L := by linarith
  have h58 : (58:ℝ) < Real.exp (0.06*A) :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mp (by linarith [r3Middle_log_constants.2.2])
  have eAL : Real.exp (0.06*A) ≤ Real.exp (0.06*L) := Real.exp_le_exp.mpr (by linarith)
  have ha : 0 < Real.exp (0.06*A)-2 := by linarith
  have hl : 0 < Real.exp (0.06*L)-2 := by linarith
  have vpos := r3Middle_volume_positive A
  have h₁ := r3_square_loss_from (h58.le.trans eAL) S hS
  have h₂ := r3_endpoint_fee_nine (by linarith : 42.83 ≤ L)
  let fee := 1/(3*(Real.exp (0.06*L)-2))+2/(Real.exp (0.06*L)-2)^2+9*L*Real.exp (-L/4)
  have hfee : 0 ≤ fee := by dsimp [fee]; positivity
  have hmul : (1:ℝ)/V ≤ L/r3MiddleVolume A :=
    (div_le_div_iff₀ hV vpos).mpr (by linarith)
  have dec := middle_residue_fee_decreases hA hAL
  have dec₂ := mul_le_mul dec (one_div_le_one_div_of_le ha (by linarith : Real.exp (0.06*A)-2 ≤ Real.exp (0.06*L)-2))
    (by positivity : 0 ≤ 1/(Real.exp (0.06*L)-2)) (by positivity)
  have dec₃ := r3Middle_exp_square_anti hA₀.le hAL (by norm_num : (0:ℝ) ≤ 1/4) (by linarith)
  rw [show -(1/4:ℝ)*L = -L/4 by ring, show -(1/4:ℝ)*A = -A/4 by ring] at dec₃
  have full : L*fee ≤ A*(1/(3*(Real.exp (0.06*A)-2))+
        2/(Real.exp (0.06*A)-2)^2+9*A*Real.exp (-A/4)) := by
    let d := fun l : ℝ => Real.exp (0.06*l)-2
    calc
      _ = (L/d L)/3 + 2*((L/d L)*(1/d L)) + 9*(L^2*Real.exp (-L/4)) := by
        unfold fee d
        field_simp [hl.ne'] <;> ring
      _ ≤ (A/d A)/3 + 2*((A/d A)*(1/d A)) + 9*(A^2*Real.exp (-A/4)) := by
        dsimp [d]
        linarith only [dec,dec₂,dec₃]
      _ = _ := by dsimp [d]; field_simp [ha.ne'] <;> ring
  calc
    _ ≤ fee/V := div_le_div_of_nonneg_right (add_le_add h₁ h₂) hV.le
    _ ≤ L*fee/r3MiddleVolume A := by
      calc _ = (1/V)*fee := by ring
           _ ≤ (L/r3MiddleVolume A)*fee := mul_le_mul_of_nonneg_right hmul hfee
           _ = _ := by ring
    _ ≤ _ := by
      unfold r3MiddleSquare
      convert div_le_div_of_nonneg_right full vpos.le using 1 <;> ring

end OnePlusThree

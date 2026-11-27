import OnePlusThree.R3BlockConstants
import OnePlusThree.R3SieveBonferroni

open scoped BigOperators
namespace OnePlusThree

theorem r3_block_actual_nonneg (s : Finset ℕ) (g : ℕ → ℝ) (t : ℕ)
    (h : ∀ p ∈ s, 0 ≤ g p ∧ g p < 1) :
    0 ≤ r3UpperDeficit s g t ∧ 0 ≤ r3LowerDeficit s g t := by
  have hv : 0 < r3SieveVolume s g := Finset.prod_pos fun p hp => sub_pos.mpr (h p hp).2
  obtain ⟨hl,hu⟩ := r3Bonferroni_sandwich s g (fun p hp => ⟨(h p hp).1,(h p hp).2.le⟩) t
  exact ⟨sub_nonneg.mpr ((one_le_div hv).mpr hu), sub_nonneg.mpr ((div_le_one hv).mpr hl)⟩

theorem r3_block_degree_four_polynomial (s : Finset ℕ) (g : ℕ → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hc1 : c < 1) (h : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ c) :
    r3UpperDeficit s g 2 ≤ r3BlockPolynomial 5 (∑ p ∈ s, g p) c / r3SieveVolume s g ∧
    r3LowerDeficit s g 2 ≤ r3BlockPolynomial 6 (∑ p ∈ s, g p) c / r3SieveVolume s g := by
  have hv : 0 < r3SieveVolume s g :=
    Finset.prod_pos fun p hp => sub_pos.mpr ((h p hp).2.trans_lt hc1)
  have errors := r3Bonferroni_errors s g (fun p hp => ⟨(h p hp).1,(h p hp).2.trans hc1.le⟩) 2
  obtain ⟨hd,he⟩ := r3_block_three_moments s g hc h
  have d := errors.2.2.1.trans hd
  have e := errors.2.2.2.trans he
  unfold r3UpperDeficit r3LowerDeficit
  rw [← div_self hv.ne', ← sub_div, ← sub_div]
  exact ⟨div_le_div_of_nonneg_right d hv.le,div_le_div_of_nonneg_right e hv.le⟩

theorem r3_block_degree_four_actual (s : Finset ℕ) (g : ℕ → ℝ)
    (h : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1/40)
    (hH : (∑ p ∈ s, g p) ≤ 1.193) (hV : 0.295 ≤ r3SieveVolume s g) :
    r3UpperDeficit s g 2 < 0.0614 ∧ r3LowerDeficit s g 2 < 0.0127 := by
  have hd := r3_block_degree_four_polynomial s g (by norm_num) (by norm_num) h
  exact r3_block_degree_four (Finset.sum_nonneg fun p hp => (h p hp).1) hH hV hd.1 hd.2

/-- The uniform first-moment majorants at the two degrees of every block. -/
theorem r3_block_factorials_actual (s : Finset ℕ) (g : ℕ → ℝ) (k : ℕ) {H V c : ℝ}
    (h : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ c) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hH : (∑ p ∈ s, g p) ≤ H) (hV0 : 0 < V) (hV : V ≤ r3SieveVolume s g) :
    r3UpperDeficit s g (k+2) ≤ H^(2*k+5)/((2*k+5).factorial:ℝ)/V ∧
    r3LowerDeficit s g (k+2) ≤ H^(2*k+6)/((2*k+6).factorial:ℝ)/V := by
  have hv := hV0.trans_le hV
  have hbase : 0 ≤ ∑ p ∈ s, g p := Finset.sum_nonneg fun p hp => (h p hp).1
  have errors := r3Bonferroni_errors s g (fun p hp => ⟨(h p hp).1,(h p hp).2.trans hc1.le⟩) (k+2)
  have mom (m : ℕ) : rosserMoment s g (m+2) ≤ H^(m+2)/((m+2).factorial:ℝ) :=
    (rosser_moments_from_mass_interval s g hc0 h le_rfl hbase hH m).2
  have ed := errors.1
  have ee := errors.2.1
  rw [show 2*(k+2)+1=(2*k+3)+2 by omega] at ed
  rw [show 2*(k+2)+2=(2*k+4)+2 by omega] at ee
  have hd := ed.trans (mom (2*k+3))
  have he := ee.trans (mom (2*k+4))
  have hH0 := hbase.trans hH
  unfold r3UpperDeficit r3LowerDeficit
  rw [← div_self hv.ne', ← sub_div, ← sub_div]
  constructor
  · exact div_le_div₀ (by positivity) hd hV0 hV
  · exact div_le_div₀ (by positivity) he hV0 hV

end OnePlusThree

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators Interval
open MeasureTheory

namespace OnePlusThree

/-- Finite partial summation with a uniform error in prefix masses.
Including the last atom handles an atom at the left endpoint. -/
theorem r3_partial_summation (s : Finset ℕ) (x g : ℕ → ℝ) {a δ : ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ) {b : ℝ} (F : ℝ → ℝ) (hab : a ≤ b)
    (hmem : ∀ p ∈ s, x p ∈ Set.Icc a b)
    (hprefix : ∀ t ⊆ s, ∀ u ∈ Set.Icc a b, (∀ p ∈ t, x p ≤ u) →
      (∑ p ∈ t, g p) ≤ Real.log (u / a) + δ)
    (hc : ContinuousOn F (Set.Icc a b)) (hanti : AntitoneOn F (Set.Icc a b))
    (hnonneg : ∀ u ∈ Set.Icc a b, 0 ≤ F u) :
    (∑ p ∈ s, F (x p) * g p) ≤ (∫ u in a..b, F u / u) + δ * F a := by
  classical
  induction s using Finset.strongInductionOn generalizing b F with
  | _ s ih =>
    have hint {c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
        IntervalIntegrable (fun t => F t / t) volume a c :=
      ContinuousOn.intervalIntegrable_of_Icc hac
        ((hc.mono (Set.Icc_subset_Icc le_rfl hcb)).div continuous_id.continuousOn
         (fun t ht => by dsimp; linarith [ht.1]))
    by_cases hs : s.Nonempty
    · obtain ⟨p, hp, hmax⟩ := s.exists_max_image x hs
      have hm := hmem p hp
      have hFm := hnonneg _ hm
      have hsub : Set.Icc a (x p) ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl hm.2
      have hrec := ih (s.erase p) (Finset.erase_ssubset hp)
        (fun u => F u - F (x p)) hm.1
        (fun q hq => ⟨(hmem q (Finset.mem_of_mem_erase hq)).1, hmax q (Finset.mem_of_mem_erase hq)⟩)
        (fun t ht u hu => hprefix t (ht.trans (Finset.erase_subset _ _)) u (hsub hu))
        ((hc.mono hsub).sub continuousOn_const)
        (fun u hu v hv huv => sub_le_sub_right (hanti (hsub hu) (hsub hv) huv) _)
        (fun u hu => sub_nonneg.mpr (hanti (hsub hu) hm hu.2))
      have hmasses := mul_le_mul_of_nonneg_left
        (hprefix s (by rfl) (x p) hm hmax) hFm
      have hsplit : (∑ q ∈ s.erase p, (F (x q) - F (x p)) * g q) =
          (∑ q ∈ s, F (x q) * g q) - F (x p) * ∑ q ∈ s, g q := by
        calc
          _ = ∑ q ∈ s, (F (x q) - F (x p)) * g q := by
            rw [← Finset.sum_erase_add _ _ hp]; simp
          _ = _ := by simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, Finset.mul_sum]
      have hInv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume a (x p) := by
        apply ContinuousOn.intervalIntegrable_of_Icc hm.1
        exact continuousOn_inv₀.mono (fun u hu => by change u ≠ 0; linarith [hu.1])
      have hintegral : (∫ t in a..x p, (F t - F (x p)) / t) =
          (∫ t in a..x p, F t / t) - F (x p) * Real.log (x p / a) := by
        simp_rw [sub_div, div_eq_mul_inv]
        rw [intervalIntegral.integral_sub (by simpa only [div_eq_mul_inv] using hint hm.1 hm.2)
          (hInv.const_mul _), intervalIntegral.integral_const_mul,
          integral_inv (by rw [Set.uIcc_of_le hm.1]; intro h; linarith [h.1])]
        simp only [div_eq_mul_inv]
      have hlast : 0 ≤ ∫ u in x p..b, F u / u := by
        apply intervalIntegral.integral_nonneg hm.2
        intro t ht
        exact div_nonneg (hnonneg t ⟨hm.1.trans ht.1, ht.2⟩) ((ha.trans_le hm.1).trans_le ht.1).le
      have hlastInt : IntervalIntegrable (fun t => F t / t) volume (x p) b := by
        apply ContinuousOn.intervalIntegrable_of_Icc hm.2
        exact (hc.mono (Set.Icc_subset_Icc hm.1 le_rfl)).div continuous_id.continuousOn
          (fun t ht => by dsimp; linarith [ht.1, hm.1])
      have hboth := intervalIntegral.integral_add_adjacent_intervals (hint hm.1 hm.2) hlastInt
      rw [hsplit, hintegral] at hrec
      nlinarith only [hrec, hmasses, hlast, hboth]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
      apply add_nonneg _ (mul_nonneg hδ (hnonneg a ⟨le_rfl,hab⟩))
      apply intervalIntegral.integral_nonneg hab
      intro u hu
      exact div_nonneg (hnonneg u hu) (ha.trans_le hu.1).le

end OnePlusThree

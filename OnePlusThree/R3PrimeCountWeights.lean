import OnePlusThree.PrimeBins
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set
open scoped BigOperators Interval
namespace OnePlusThree

noncomputable def r3CountByLog (P : Finset ℕ) (u : ℝ) : ℝ :=
  ((P.filter (fun p : ℕ => Real.log p ≤ u)).card : ℝ)

private theorem r3_jump_integrable (t a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable ((Ici t).indicator (fun _ => (1:ℝ))) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn]
  exact (intervalIntegrable_const (c := (1:ℝ)) (a := a) (b := b) (μ := volume)).1.indicator
    measurableSet_Ici

private theorem r3_jump_integral {t s : ℝ} (ht : 0 ≤ t) (hs : t ≤ s) :
    (∫ u in (0:ℝ)..s, (Ici t).indicator (fun _ => (1:ℝ)) u) = s-t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (r3_jump_integrable _ _ _ ht) (r3_jump_integrable _ _ _ hs)]
  have hl : (∫ x in (0:ℝ)..t, (Ici t).indicator (fun _ => (1:ℝ)) x) = ∫ _ in (0:ℝ)..t, (0:ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro x hx
    exact Set.indicator_of_notMem (not_le.mpr hx.2) _
  have hr : (∫ x in t..s, (Ici t).indicator (fun _ => (1:ℝ)) x) = ∫ _ in t..s, (1:ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hs
    intro x hx
    exact Set.indicator_of_mem hx.1.le _
  simp [hl,hr]

private theorem r3_count_by_log_expansion (P : Finset ℕ) :
    r3CountByLog P = fun u => ∑ p ∈ P, (Ici (Real.log p)).indicator (fun _ => (1:ℝ)) u := by
  funext u
  simp only [r3CountByLog, Set.indicator_apply, Set.mem_Ici, ← Finset.sum_filter]
  simp

theorem r3_count_by_log_integrable (P : Finset ℕ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (r3CountByLog P) volume a b := by
  rw [r3_count_by_log_expansion]
  induction P using Finset.induction_on with
  | empty => simpa using (intervalIntegrable_const (c := (0:ℝ)) (a := a) (b := b) (μ := volume))
  | @insert p P hp ih =>
    simpa [Finset.sum_insert hp] using (r3_jump_integrable (Real.log p) a b hab).add ih

/-- Partial summation in the logarithmic variable, with the right endpoint
included. The formula is exact for every finite set of positive integers. -/
theorem r3_weighted_count_identity {P : Finset ℕ} {s b : ℝ} (hs : 0 ≤ s) (hb : 0 < b)
    (hP : ∀ p ∈ P, 0 ≤ Real.log p ∧ Real.log p ≤ s) :
    (∑ p ∈ P, (1 - Real.log p / b)) =
      (1-s/b)*P.card + (∫ u in (0:ℝ)..s, r3CountByLog P u)/b := by
  have hint : (∫ u in (0:ℝ)..s, r3CountByLog P u) = ∑ p ∈ P, (s-Real.log p) := by
    rw [r3_count_by_log_expansion, intervalIntegral.integral_finsetSum
      (fun p (_ : p ∈ P) => r3_jump_integrable _ _ _ hs)]
    exact Finset.sum_congr rfl fun p h => r3_jump_integral (hP p h).1 (hP p h).2
  rw [hint, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
  simp
  ring

theorem r3_count_by_log_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (u : ℝ) :
    r3CountByLog P u ≤ ((primesThroughReal (Real.exp u)).card : ℝ) := by
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hp,hu⟩ := Finset.mem_filter.mp hp
  exact mem_primesThroughReal.mpr ⟨(Real.log_le_iff_le_exp (by exact_mod_cast (hP p hp).pos)).mp hu, hP p hp⟩

theorem r3_count_by_log_gt58 {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 58 < p) (u : ℝ) :
    r3CountByLog P u ≤ (((primesThroughReal (Real.exp u)).filter (fun p => 58 < p)).card : ℝ) := by
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hp,hu⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨mem_primesThroughReal.mpr
    ⟨(Real.log_le_iff_le_exp (by exact_mod_cast (hP p hp).1.pos)).mp hu, (hP p hp).1⟩, (hP p hp).2⟩

end OnePlusThree

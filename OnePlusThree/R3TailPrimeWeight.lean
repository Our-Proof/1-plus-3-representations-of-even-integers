import OnePlusThree.R3TailAbel
import OnePlusThree.R3TailRichert
import OnePlusThree.R3TailCosts
import OnePlusThree.R3PrimeMassDefs

open scoped BigOperators Interval
namespace OnePlusThree

noncomputable abbrev r3TailDensity (p : ℕ) : ℝ := 1/((p:ℝ)-1)

abbrev R3TailPrimeMass := ∀ (a b : ℝ) (s : Finset ℕ), Real.log 40 ≤ a → a < b → s ⊆ r3PrimeBin a b →
  (∑ p ∈ s, 1/(p:ℝ)) ≤ Real.log (b/a)+r3PrimeEta a b

/-- Cumulative density on the closed interval, including a possible atom
at the lower endpoint where the positive-length estimate does not apply. -/
theorem r3_tail_prime_prefix (input : R3TailPrimeMass) {A B : ℝ}
    (hA : 12 ≤ A) (hAB : A ≤ B) (s : Finset ℕ) (hs : s ⊆ r3PrimeBin A B) :
    (∑ p ∈ s, r3TailDensity p) ≤ Real.log (B/A) + 0.0043 := by
  have hApos : 0 < A := by linarith
  have h40 : Real.log (40:ℝ) ≤ A := (by r3_decimal : Real.log (40:ℝ) ≤ 12).trans hA
  have hex : 0 < Real.exp (12:ℝ)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have hden := one_div_le_one_div_of_le hex (sub_le_sub_right (Real.exp_le_exp.mpr hA) 1)
  have heta : r3PrimeEta A B ≤ r3PrimeEta 12 12 := by
    have hBpos : 0 < B := hApos.trans_le hAB
    unfold r3PrimeEta
    gcongr <;> first | positivity | linarith
  have he : r3PrimeEta 12 12 + 1/(Real.exp 12-1) < 0.0043 := by
    unfold r3PrimeEta
    convert r3_tail_partial_summation_cost using 1 <;> norm_num <;> ring
  rcases hAB.eq_or_lt with rfl | hab
  · rw [div_self hApos.ne', Real.log_one, zero_add]
    by_cases hem : s.Nonempty
    · obtain ⟨p,hp⟩ := hem
      have hall (q : ℕ) (hq : q ∈ s) : (q:ℝ) = Real.exp A :=
        le_antisymm (mem_r3PrimeBin.mp (hs hq)).2.2 (mem_r3PrimeBin.mp (hs hq)).2.1
      have hsingle : s = {p} := by
        ext q
        rw [Finset.mem_singleton]
        exact ⟨fun hq => by exact_mod_cast (hall q hq).trans (hall p hp).symm, fun e => e ▸ hp⟩
      rw [hsingle, Finset.sum_singleton]
      change 1/((p:ℝ)-1) ≤ 0.0043
      rw [hall p hp]
      have h₀ : 0 ≤ r3PrimeEta 12 12 := by unfold r3PrimeEta; positivity
      linarith
    · simp [Finset.not_nonempty_iff_eq_empty.mp hem]
      norm_num
  · have hm := r3PrimeG_of_mass s hs h40 (input A B s h40 hab hs)
    linarith

theorem r3_tail_weighted_by_integral (input : R3TailPrimeMass) {L a : ℝ}
    (hL : 200 ≤ L) (ha : 0.06 ≤ a) (hb : a ≤ 0.43) (s : Finset ℕ)
    (hs : s ⊆ r3PrimeBin (a*L) (0.43*L)) (F : ℝ → ℝ)
    (hc : ContinuousOn F (Set.Icc a 0.43)) (hm : AntitoneOn F (Set.Icc a 0.43))
    (hn : ∀ x ∈ Set.Icc a 0.43, 0 ≤ F x) (h1 : F a ≤ 1) :
    (∑ p ∈ s, F (Real.log p/L)*r3TailDensity p) ≤
      (∫ x in a..0.43, F x/x) + 0.0043 := by
  have hLp : 0 < L := by linarith
  have hAp : 0 < a := by linarith
  have hA : 12 ≤ a*L := by nlinarith [mul_le_mul_of_nonneg_right ha hLp.le]
  have hx (p : ℕ) (hp : p ∈ s) : Real.log p/L ∈ Set.Icc a 0.43 := by
    obtain ⟨hprime,hl,hr⟩ := mem_r3PrimeBin.mp (hs hp)
    have hpos : 0 < (p:ℝ) := (Real.exp_pos _).trans_le hl
    exact ⟨(le_div_iff₀ hLp).mpr ((Real.le_log_iff_exp_le hpos).mpr hl),
      (div_le_iff₀ hLp).mpr ((Real.log_le_iff_le_exp hpos).mpr hr)⟩
  apply (r3_partial_summation s (fun p => Real.log p/L) r3TailDensity hAp
    (by norm_num : (0:ℝ)≤0.0043) F hb hx ?_ hc hm hn).trans
  · linarith
  intro t ht u hu htu
  have h := r3_tail_prime_prefix input hA (mul_le_mul_of_nonneg_right hu.1 hLp.le) t (by
    intro q hq
    obtain ⟨hq',hl,_⟩ := mem_r3PrimeBin.mp (hs (ht hq))
    exact mem_r3PrimeBin.mpr ⟨hq',hl,(Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le hl)).mp
      ((div_le_iff₀ hLp).mp (htu q hq))⟩)
  rwa [show u*L/(a*L) = u/a by field_simp] at h

theorem r3_tail_richert_subtraction (input : R3TailPrimeMass) {L : ℝ} (hL : 200 ≤ L)
    (s t : Finset ℕ) (hs : s ⊆ r3PrimeBin (0.06*L) (0.43*L))
    (ht : t ⊆ r3PrimeBin (239/800*L) (0.43*L)) :
    (43/72) * (1.105 * (∑ p ∈ s, r3RichertKernel (Real.log p/L)*r3TailDensity p) +
      0.025 * (∑ p ∈ t, r3RichertKernel (Real.log p/L)*r3TailDensity p)) < 0.899 := by
  have hsum {a : ℝ} (ha : 0.06 ≤ a) (hb : a ≤ 0.43) (v : Finset ℕ)
      (hv : v ⊆ r3PrimeBin (a*L) (0.43*L)) :=
    r3_tail_weighted_by_integral input hL ha hb v hv r3RichertKernel
      (r3_richert_continuous.mono (Set.Icc_subset_Icc ha le_rfl))
      (r3_richert_antitone.mono (Set.Icc_subset_Icc ha le_rfl))
      (fun x hx => r3_richert_nonneg hx.2) (r3_richert_le_one ⟨ha,hb⟩)
  apply r3_tail_subtraction_cost
  · exact (hsum le_rfl (by norm_num) s hs).trans (by linarith only [r3_richert_integrals.1])
  · exact (hsum (by norm_num) (by norm_num) t ht).trans (by linarith only [r3_richert_integrals.2])

end OnePlusThree

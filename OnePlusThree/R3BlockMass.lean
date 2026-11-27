import OnePlusThree.R3BlockGeometry
import OnePlusThree.R3BlockEnvelope
import OnePlusThree.R3BlockBonferroni
import OnePlusThree.FiniteBinInputs

open scoped BigOperators
namespace OnePlusThree

noncomputable abbrev r3BlockDensity := finiteBinDensity
theorem r3BlockDensity_eq {p : ℕ} (hp : 1 ≤ p) :
    r3BlockDensity p = 1/((p:ℝ)-1) := by simp [r3BlockDensity,finiteBinDensity,Nat.cast_sub hp,one_div]
noncomputable abbrev r3BlockH (s : ℝ) (j : ℕ) : ℝ :=
  ∑ p ∈ r3GeometricBlock s j, r3BlockDensity p
noncomputable abbrev r3BlockV (s : ℝ) (j : ℕ) : ℝ := r3SieveVolume (r3GeometricBlock s j) r3BlockDensity

/-- The two corrected reciprocal-prime estimates of Section 3 as used on
subsets of closed prime intervals (in particular the paper's half-open blocks). -/
structure R3BlockPrimeInput : Prop where
  mass : ∀ (a b : ℝ) (S : Finset ℕ), Real.log 40 ≤ a → a < b → S ⊆ r3PrimeBin a b →
    (∑ p ∈ S, r3BlockDensity p) ≤ Real.log (b/a) + r3PrimeEta a b + 1/(Real.exp a-1)
  logMass : ∀ (a b : ℝ) (S : Finset ℕ), Real.log 40 ≤ a → a < b → S ⊆ r3PrimeBin a b →
    (∑ p ∈ S, -Real.log (1-r3BlockDensity p)) ≤
      Real.log (b/a) + r3PrimeEta a b + 2/(Real.exp a-2)

theorem R3BlockPrimeInput.ofMass
    (ordinary : ∀ (a b : ℝ) (S : Finset ℕ), Real.log 40 ≤ a → a < b → S ⊆ r3PrimeBin a b →
      (∑ p ∈ S, 1/(p:ℝ)) ≤ Real.log (b/a)+r3PrimeEta a b) : R3BlockPrimeInput where
  mass a b S ha hab hs := by
    rw [Finset.sum_congr rfl (fun p hp => r3BlockDensity_eq (mem_r3PrimeBin.mp (hs hp)).1.one_le)]
    exact r3PrimeG_of_mass S hs ha (ordinary a b S ha hab hs)
  logMass a b S ha hab hs := by
    have conv (p : ℕ) (hp : p ∈ S) :
        -Real.log (1-r3BlockDensity p) = -Real.log (1-1/((p:ℝ)-1)) := by
      rw [r3BlockDensity_eq (mem_r3PrimeBin.mp (hs hp)).1.one_le]
    rw [Finset.sum_congr rfl conv]
    exact r3PrimeLog_of_mass S hs ha (ordinary a b S ha hab hs)

theorem r3_block_weights (s : ℝ) (j : ℕ) :
    ∀ p ∈ r3GeometricBlock s j, 0 ≤ r3BlockDensity p ∧ r3BlockDensity p ≤ 1/40 := by
  intro p hp
  have hp41 : (41:ℝ) ≤ p := by exact_mod_cast r3GeometricBlock_prime_bound hp
  rw [r3BlockDensity_eq (mem_r3GeometricBlock.mp hp).1.one_le]
  exact ⟨one_div_nonneg.mpr (by linarith),one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem r3_block_H_nonneg (s : ℝ) (j : ℕ) : 0 ≤ r3BlockH s j :=
  Finset.sum_nonneg fun p hp => (r3_block_weights s j p hp).1

theorem r3_block_mass_volume (input : R3BlockPrimeInput) (s : ℝ) (j : ℕ) {A R h v : ℝ}
    (hA : 3 ≤ A) (ha : A ≤ r3BlockLeft s j) (hb : r3BlockRight s j ≤ R*r3BlockLeft s j)
    (hR : 1 ≤ R) (hh : r3BlockMassCap A R < h) (hv : v < Real.exp (-r3BlockLogCap A R))
    (hh0 : 0 < h) (hv1 : v < 1) :
    r3BlockH s j < h ∧ v < r3BlockV s j := by
  by_cases hempty : r3GeometricBlock s j = ∅
  · simpa [r3BlockH, r3BlockV, r3SieveVolume, hempty] using And.intro hh0 hv1
  obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have ab : r3BlockLeft s j < r3BlockRight s j :=
    Real.exp_lt_exp.mp ((mem_r3GeometricBlock.mp hp).2.2.1.trans_lt (mem_r3GeometricBlock.mp hp).2.2.2)
  have a40 : Real.log (40:ℝ) ≤ r3BlockLeft s j :=
    (Real.log_le_log (by norm_num) (by norm_num : (40:ℝ)≤41)).trans (le_max_left _ _)
  have sub : r3GeometricBlock s j ⊆ r3PrimeBin (r3BlockLeft s j) (r3BlockRight s j) := by
    intro q hq
    obtain ⟨hq',_,hL,hR'⟩ := mem_r3GeometricBlock.mp hq
    exact mem_r3PrimeBin.mpr ⟨hq',hL,hR'.le⟩
  have g₀ := input.mass _ _ _ a40 ab sub
  have g₁ := input.logMass _ _ _ a40 ab sub
  have g := g₀.trans (r3_block_interval_envelope hA ha ab.le hb hR (by norm_num) (by norm_num))
  have l := g₁.trans (r3_block_interval_envelope hA ha ab.le hb hR (by norm_num) (by norm_num))
  have factors {q : ℕ} (hq : q ∈ r3GeometricBlock s j) : 0 < 1-r3BlockDensity q := by
    linarith [(r3_block_weights s j q hq).2]
  have vol : 0 < r3BlockV s j := Finset.prod_pos (fun _ hq => factors hq)
  have logV : Real.log (r3BlockV s j) =
      ∑ q ∈ r3GeometricBlock s j, Real.log (1-r3BlockDensity q) := by
    exact Real.log_prod (fun q hq => (factors hq).ne')
  rw [Finset.sum_neg_distrib, ← logV] at l
  refine ⟨g.trans_lt hh, hv.trans_le ?_⟩
  rw [← Real.exp_log vol]
  exact Real.exp_le_exp.mpr (neg_le_of_neg_le l)

theorem r3_block_general_estimates (input : R3BlockPrimeInput) (s : ℝ) (j : ℕ) :
    r3BlockH s j < 1.193 ∧ 0.295 < r3BlockV s j := by
  have h41 : (3.7:ℝ) ≤ Real.log 41 := by r3_decimal
  exact r3_block_mass_volume input s j (by norm_num) (h41.trans (le_max_left _ _))
    (r3BlockRight_le_three_left s j) (by norm_num) r3_block_endpoint_general.1
    r3_block_endpoint_general.2 (by norm_num) (by norm_num)

theorem r3_block_large_first_estimates (input : R3BlockPrimeInput) {s : ℝ} (hs : 25 ≤ s) :
    r3BlockH s 0 < 1.107 ∧ 0.330 < r3BlockV s 0 ∧
    ∀ p ∈ r3GeometricBlock s 0, 0 ≤ r3BlockDensity p ∧ r3BlockDensity p ≤ 0.00025 := by
  have hA : (25:ℝ)/3 ≤ r3BlockLeft s 0 :=
    (by simpa [r3BlockRight] using (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ)≤3)) :
      (25:ℝ)/3 ≤ r3BlockRight s 1).trans (le_max_right _ _)
  have h₀ := r3_block_mass_volume input s 0 (by norm_num) hA (r3BlockRight_le_three_left s 0)
    (by norm_num) r3_block_endpoint_large.1 r3_block_endpoint_large.2.1 (by norm_num) (by norm_num)
  refine ⟨h₀.1,h₀.2,?_⟩
  intro p hp
  have h := (Real.exp_le_exp.mpr hA).trans (mem_r3GeometricBlock.mp hp).2.2.1
  have hex : 0 < Real.exp (25/3:ℝ)-1 := by r3_decimal
  refine ⟨(r3_block_weights s 0 p hp).1,?_⟩
  rw [r3BlockDensity_eq (mem_r3GeometricBlock.mp hp).1.one_le]
  exact (one_div_le_one_div_of_le hex (sub_le_sub_right h 1)).trans r3_block_endpoint_large.2.2.le

theorem r3_block_short_estimates (input : R3BlockPrimeInput) {s M : ℝ} (j : ℕ) {h v : ℝ}
    (hs : r3BlockRight s j ≤ M) (hM : 3.7 ≤ M)
    (hh : r3BlockMassCap 3.7 (M/3.7) < h) (hv : v < Real.exp (-r3BlockLogCap 3.7 (M/3.7)))
    (hh0 : 0 < h) (hv1 : v < 1) :
    r3BlockH s j < h ∧ v < r3BlockV s j := by
  have h41 : (3.7:ℝ) ≤ Real.log 41 := by r3_decimal
  have hA := h41.trans (le_max_left (Real.log 41) (r3BlockRight s (j+1)))
  have hR : 1 ≤ M/3.7 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hprod := mul_le_mul_of_nonneg_left hA (zero_le_one.trans hR)
  apply r3_block_mass_volume input s j (by norm_num) hA _ hR hh hv hh0 hv1
  rw [div_mul_cancel₀ M (by norm_num : (3.7:ℝ) ≠ 0)] at hprod
  exact hs.trans hprod

end OnePlusThree

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace OnePlusThree

/-- The strict upper endpoint gives the value just before a prime jump. -/
noncomputable def tailPrimesBefore (x : ℝ) : Finset ℕ :=
  (Finset.range ⌈x⌉₊).filter fun p => 320 ≤ p ∧ p.Prime

theorem mem_tailPrimesBefore {p : ℕ} {x : ℝ} :
    p ∈ tailPrimesBefore x ↔ (p : ℝ) < x ∧ 320 ≤ p ∧ p.Prime := by
  simp [tailPrimesBefore, Nat.lt_ceil]

noncomputable def tailPrimeSlice (u v : ℝ) : Finset ℕ :=
  tailPrimesBefore v \ tailPrimesBefore u

theorem mem_tailPrimeSlice {p : ℕ} {u v : ℝ} :
    p ∈ tailPrimeSlice u v ↔ 320 ≤ p ∧ p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < v := by
  simp only [tailPrimeSlice, Finset.mem_sdiff, mem_tailPrimesBefore]
  constructor
  · rintro ⟨⟨hv, hp, hprime⟩, h⟩
    exact ⟨hp, hprime, le_of_not_gt (fun hu => h ⟨hu, hp, hprime⟩), hv⟩
  · rintro ⟨hp, hprime, hu, hv⟩
    exact ⟨⟨hv, hp, hprime⟩, fun h => hu.not_gt h.1⟩

/-- The factor (1-g(p))⁻¹ on the tail of the sieve. -/
noncomputable def tailSieveFactor (p : ℕ) : ℝ := ((p : ℝ) - 1) / ((p : ℝ) - 2)

theorem tailSieveFactor_pos {p : ℕ} (hp : 320 ≤ p) : 0 < tailSieveFactor p := by
  have h : (320 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  exact div_pos (by linarith) (by linarith)

theorem tailSieveFactor_eq_inverse {p : ℕ} (hp : 320 ≤ p) :
    tailSieveFactor p = (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
  have h : (320 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h₁ : (p : ℝ) - 1 ≠ 0 := by linarith
  have heq : 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
    field_simp [h₁]
    ring
  rw [heq, inv_div]
  rfl

/-- Mertens' ordinary prime factor is changed to the sieve factor in (5.3). -/
theorem tailMertensFactor {p : ℕ} (hp : 320 ≤ p) :
    tailSieveFactor p = (1 - 1 / (p : ℝ))⁻¹ * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
  have h : (320 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp₀ : (p : ℝ) ≠ 0 := by linarith
  have hp₁ : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp₂ : (p : ℝ) - 2 ≠ 0 := by linarith
  have heq : 1 - 1 / (p : ℝ) = ((p : ℝ)-1) / (p : ℝ) := by
    field_simp [hp₀]
  rw [heq, inv_div]
  unfold tailSieveFactor
  field_simp [hp₀, hp₁, hp₂]
  ring

theorem tailLogCorrection {p : ℕ} (hp : 3 ≤ p) :
    0 ≤ Real.log (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ∧
    Real.log (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤
      1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1) := by
  have h : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hp₁ : 0 < (p : ℝ) - 1 := by linarith
  have hp₂ : 0 < (p : ℝ) - 2 := by linarith
  have hpositive := one_div_pos.mpr (mul_pos hp₀ hp₂)
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  calc
    _ ≤ _ := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))
    _ = 1 / ((p : ℝ) * ((p : ℝ) - 2)) := by ring
    _ ≤ 1 / (((p : ℝ) - 1) * ((p : ℝ) - 2)) := by
      exact one_div_le_one_div_of_le (mul_pos hp₁ hp₂)
        (mul_le_mul_of_nonneg_right (by linarith) hp₂.le)
    _ = _ := by field_simp [hp₁.ne', hp₂.ne']; ring

/-- The unenumerated logarithmic correction is bounded by a telescoping
sum over all integers above B, uniformly in the real upper cutoff. -/
theorem tailLogCorrectionSum {B K : ℕ} (hB : 2 ≤ B) (hBK : B + 1 ≤ K)
    (s : Finset ℕ) (hs : s ⊆ Finset.Ico (B + 1) K) :
    (∑ p ∈ s, Real.log (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) ≤
      1 / ((B : ℝ) - 1) := by
  have diff (p : ℕ) :
      (- (1 / (((p + 1 : ℕ) : ℝ) - 2))) - (- (1 / ((p : ℝ) - 2))) =
        1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1) := by
    rw [show ((p + 1 : ℕ) : ℝ) - 2 = (p : ℝ) - 1 by push_cast; ring]
    ring
  calc
    _ ≤ ∑ p ∈ s, ((- (1 / (((p + 1 : ℕ) : ℝ) - 2))) - (- (1 / ((p : ℝ) - 2)))) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [diff]
      exact (tailLogCorrection (by have := (Finset.mem_Ico.mp (hs hp)).1; omega)).2
    _ ≤ ∑ p ∈ Finset.Ico (B + 1) K,
        ((- (1 / (((p + 1 : ℕ) : ℝ) - 2))) - (- (1 / ((p : ℝ) - 2)))) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hs
      intro p hp _
      rw [diff]
      have h := tailLogCorrection (p := p) (by have := (Finset.mem_Ico.mp hp).1; omega)
      exact h.1.trans h.2
    _ = (- (1 / ((K : ℝ) - 2))) - (- (1 / (((B + 1 : ℕ) : ℝ) - 2))) :=
      Finset.sum_Ico_sub (fun p : ℕ => - (1 / ((p : ℝ) - 2))) hBK
    _ ≤ _ := by
      rw [show ((B + 1 : ℕ) : ℝ) - 2 = (B : ℝ) - 1 by push_cast; ring]
      have hK : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 3 ≤ K by omega)
      have := one_div_pos.mpr (by linarith : 0 < (K : ℝ) - 2)
      linarith

/-- This finite expression includes exactly the primes strictly below x. -/
@[expose] noncomputable def tailHLeft (x : ℝ) : ℝ :=
  (∑ p ∈ tailPrimesBefore x, Real.log (tailSieveFactor p)) - Real.log (Real.log x)

theorem tailHLeft_eq_sum (x : ℝ) : tailHLeft x =
    (∑ p ∈ tailPrimesBefore x, Real.log (tailSieveFactor p)) - Real.log (Real.log x) := rfl

noncomputable def allPrimesBefore (x : ℝ) : Finset ℕ :=
  (Finset.range ⌈x⌉₊).filter Nat.Prime

theorem mem_allPrimesBefore {p : ℕ} {x : ℝ} :
    p ∈ allPrimesBefore x ↔ (p : ℝ) < x ∧ p.Prime := by
  simp [allPrimesBefore, Nat.lt_ceil]

@[expose] noncomputable def mertensLogFactor (p : ℕ) : ℝ := Real.log ((1 - 1 / (p : ℝ))⁻¹)

theorem mertensLogFactor_eq_log (p : ℕ) :
    mertensLogFactor p = Real.log ((1 - 1 / (p : ℝ))⁻¹) := rfl

@[expose] noncomputable def mertensLogCorrection (p : ℕ) : ℝ :=
  Real.log (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))

noncomputable def tailPrimesThrough (B : ℕ) : Finset ℕ :=
  (Finset.range (B + 1)).filter fun p => 320 ≤ p ∧ p.Prime

theorem mem_tailPrimesThrough {p B : ℕ} :
    p ∈ tailPrimesThrough B ↔ p ≤ B ∧ 320 ≤ p ∧ p.Prime := by
  simp [tailPrimesThrough, Nat.lt_succ_iff]

/-- Conversion of the logarithmic inverse Mertens estimate for all primes
to (5.3), with the finite correction through B separated for the certificate. -/
theorem tailMertensExpansion {B : ℕ} {x γ δ : ℝ} (hB : 320 ≤ B) (hx : (B : ℝ) < x)
    (hmertens : (∑ p ∈ allPrimesBefore x, mertensLogFactor p) - Real.log (Real.log x) =
      γ + Real.log (1 + δ)) :
    tailHLeft x =
      (γ - (∑ p ∈ allPrimesBefore 320, mertensLogFactor p) +
        ∑ p ∈ tailPrimesThrough B, mertensLogCorrection p) +
      (∑ p ∈ (tailPrimesBefore x).filter (fun p => B < p), mertensLogCorrection p) +
      Real.log (1 + δ) := by
  have hx320 : (320 : ℝ) ≤ x := le_trans (by exact_mod_cast hB) hx.le
  have small : allPrimesBefore 320 ⊆ allPrimesBefore x := by
    intro p hp
    rcases mem_allPrimesBefore.mp hp with ⟨hlt, hprime⟩
    exact mem_allPrimesBefore.mpr ⟨hlt.trans_le hx320, hprime⟩
  have hset : tailPrimesBefore x = allPrimesBefore x \ allPrimesBefore 320 := by
    ext p
    simp only [mem_tailPrimesBefore, Finset.mem_sdiff, mem_allPrimesBefore]
    constructor
    · rintro ⟨hlt, hlo, hp⟩
      exact ⟨⟨hlt, hp⟩, fun h => (show (320 : ℝ) ≤ (p : ℝ) by exact_mod_cast hlo).not_gt h.1⟩
    · rintro ⟨⟨hlt, hp⟩, h⟩
      have hlo : (320 : ℝ) ≤ (p : ℝ) := le_of_not_gt (fun h' => h ⟨h', hp⟩)
      exact ⟨hlt, by exact_mod_cast hlo, hp⟩
  have pref : tailPrimesThrough B ⊆ tailPrimesBefore x := by
    intro p hp
    simp only [tailPrimesThrough, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] at hp
    exact mem_tailPrimesBefore.mpr ⟨lt_of_le_of_lt (by exact_mod_cast hp.1) hx, hp.2⟩
  have rest : (tailPrimesBefore x).filter (fun p => B < p) =
      tailPrimesBefore x \ tailPrimesThrough B := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, tailPrimesThrough, Finset.mem_range,
      Nat.lt_succ_iff, mem_tailPrimesBefore]
    constructor
    · rintro ⟨h, hB'⟩
      exact ⟨h, fun h' => hB'.not_ge h'.1⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, lt_of_not_ge (fun hle => h' ⟨hle, h.2⟩)⟩
  have logfactor (p : ℕ) (hp : p ∈ tailPrimesBefore x) :
      Real.log (tailSieveFactor p) = mertensLogFactor p + mertensLogCorrection p := by
    have hp' := (mem_tailPrimesBefore.mp hp).2.1
    have hpℝ : (320 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'
    have hp₀ : 0 < (p : ℝ) := by linarith
    have hp₂ : 0 < (p : ℝ) - 2 := by linarith
    have h₁ : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_one hp₀).mpr (by linarith))
    have h₂ := one_div_pos.mpr (mul_pos hp₀ hp₂)
    rw [tailMertensFactor hp', Real.log_mul (inv_pos.mpr h₁).ne' (by linarith)]
    rfl
  have hsum := Finset.sum_congr rfl logfactor
  unfold tailHLeft
  rw [hsum, Finset.sum_add_distrib, rest, Finset.sum_sdiff_eq_sub pref]
  rw [show (∑ p ∈ tailPrimesBefore x, mertensLogFactor p) =
      (∑ p ∈ allPrimesBefore x, mertensLogFactor p) -
      (∑ p ∈ allPrimesBefore 320, mertensLogFactor p) by rw [hset, Finset.sum_sdiff_eq_sub small]]
  linarith

/-- Between successive prime jumps the cumulative logarithmic sum is constant.
This monotonicity extends the two endpoint checks across an entire cell. -/
theorem tailHLeft_antitone_of_same_primes {u v : ℝ} (hu : 1 < u) (huv : u ≤ v)
    (hprimes : tailPrimesBefore u = tailPrimesBefore v) :
    tailHLeft v ≤ tailHLeft u := by
  unfold tailHLeft
  rw [hprimes]
  exact sub_le_sub_left (Real.log_le_log (Real.log_pos hu)
    (Real.log_le_log (by linarith : 0 < u) huv)) _

/-- Enclose H on the entire half-line using the checked finite range and
the left-endpoint version of the Mertens formula (5.3). The constant
includes gamma and all corrections through B. -/
theorem tailHLeft_enclosure {B : ℕ} (hB : 320 ≤ B)
    {constant ρ lower upper : ℝ} (hρ : ρ < 1)
    (hfinite : ∀ x : ℝ, 320 ≤ x → x ≤ B → lower ≤ tailHLeft x ∧ tailHLeft x ≤ upper)
    (hmertens : ∀ x : ℝ, (B : ℝ) < x → ∃ δ : ℝ, |δ| ≤ ρ ∧
      tailHLeft x = constant +
        (∑ p ∈ (tailPrimesBefore x).filter (fun p => B < p),
          Real.log (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) + Real.log (1 + δ))
    (hlower : lower ≤ constant + Real.log (1 - ρ))
    (hupper : constant + 1 / ((B : ℝ) - 1) + Real.log (1 + ρ) ≤ upper)
    (x : ℝ) (hx : 320 ≤ x) : lower ≤ tailHLeft x ∧ tailHLeft x ≤ upper := by
  by_cases h : x ≤ B
  · exact hfinite x hx h
  have hBx : (B : ℝ) < x := lt_of_not_ge h
  obtain ⟨δ, hδ, heq⟩ := hmertens x hBx
  have hδ' := abs_le.mp hδ
  have hl := Real.log_le_log (by linarith : 0 < 1 - ρ) (by linarith : 1 - ρ ≤ 1 + δ)
  have hu := Real.log_le_log (by linarith : 0 < 1 + δ) (by linarith : 1 + δ ≤ 1 + ρ)
  have hs : (tailPrimesBefore x).filter (fun p => B < p) ⊆ Finset.Ico (B + 1) ⌈x⌉₊ := by
    intro p hp
    obtain ⟨hx', hBp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Ico.mpr ⟨hBp, Nat.lt_ceil.mpr (mem_tailPrimesBefore.mp hx').1⟩
  have hnonneg : 0 ≤ ∑ p ∈ (tailPrimesBefore x).filter (fun p => B < p),
      Real.log (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    apply Finset.sum_nonneg
    intro p hp
    exact (tailLogCorrection (p := p) (by have := (Finset.mem_filter.mp hp).2; omega)).1
  have hsum := tailLogCorrectionSum (B := B) (K := ⌈x⌉₊) (by omega) (Nat.lt_ceil.mpr hBx) _ hs
  rw [heq]
  constructor <;> linarith

theorem tailPrimeSlice_product_eq {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) :
    (∏ p ∈ tailPrimeSlice u v, tailSieveFactor p) =
      Real.exp (tailHLeft v - tailHLeft u) * (Real.log v / Real.log u) := by
  have hpos : ∀ p ∈ tailPrimeSlice u v, 0 < tailSieveFactor p := by
    intro p hp
    exact tailSieveFactor_pos (mem_tailPrimeSlice.mp hp).1
  have hsub : tailPrimesBefore u ⊆ tailPrimesBefore v := by
    intro p hp
    rcases mem_tailPrimesBefore.mp hp with ⟨hx, hp, hprime⟩
    exact mem_tailPrimesBefore.mpr ⟨hx.trans_le huv, hp, hprime⟩
  have hlu := Real.log_pos hu
  have hlv := Real.log_pos (hu.trans_le huv)
  calc
    _ = Real.exp (Real.log (∏ p ∈ tailPrimeSlice u v, tailSieveFactor p)) :=
      (Real.exp_log (Finset.prod_pos hpos)).symm
    _ = Real.exp ((tailHLeft v - tailHLeft u) + Real.log (Real.log v / Real.log u)) := by
      congr 1
      rw [Real.log_prod (fun p hp => (hpos p hp).ne'), Real.log_div hlv.ne' hlu.ne']
      unfold tailPrimeSlice
      rw [Finset.sum_sdiff_eq_sub hsub]
      unfold tailHLeft
      ring
    _ = _ := by rw [Real.exp_add, Real.exp_log (div_pos hlv hlu)]

/-- Uniform strict product premise (5.2), with half-open prime endpoints and
the directed decimal oscillation bound from the numerical certificate. -/
theorem tailProductUniform {lower upper : ℝ}
    (henclosure : ∀ x : ℝ, 320 ≤ x → lower ≤ tailHLeft x ∧ tailHLeft x ≤ upper)
    (hwidth : Real.exp (upper - lower) - 1 ≤ 0.012869396)
    {u v : ℝ} (hu : 1 < u) (huv : u < v) :
    (∏ p ∈ tailPrimeSlice u v, tailSieveFactor p) <
      (1 + 1 / 76 : ℝ) * (Real.log v / Real.log u) := by
  have hlogu := Real.log_pos hu
  have hlogv := Real.log_pos (hu.trans huv)
  have hratio : 1 < Real.log v / Real.log u := by
    apply (lt_div_iff₀ hlogu).mpr
    simpa using Real.log_lt_log (by linarith : 0 < u) huv
  by_cases hvt : v ≤ 320
  · have hempty : tailPrimeSlice u v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      rcases mem_tailPrimeSlice.mp hp with ⟨h, _, _, hv⟩
      have h' : (320 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
      linarith
    rw [hempty, Finset.prod_empty]
    linarith
  have htv : (320 : ℝ) ≤ v := (lt_of_not_ge hvt).le
  have hcut : max u 320 ≤ v := max_le huv.le htv
  have hsame : tailPrimeSlice u v = tailPrimeSlice (max u 320) v := by
    ext p
    simp only [mem_tailPrimeSlice, max_le_iff]
    constructor
    · rintro ⟨h, hp, hut, hv⟩
      exact ⟨h, hp, ⟨hut, by exact_mod_cast h⟩, hv⟩
    · rintro ⟨h, hp, ⟨hut, _⟩, hv⟩
      exact ⟨h, hp, hut, hv⟩
  have hu' : 1 < max u 320 := hu.trans_le (le_max_left _ _)
  have hratio' : Real.log v / Real.log (max u 320) ≤ Real.log v / Real.log u :=
    div_le_div_of_nonneg_left hlogv.le hlogu
      (Real.log_le_log (by linarith : 0 < u) (le_max_left _ _))
  rw [hsame, tailPrimeSlice_product_eq hu' hcut]
  calc
    _ ≤ Real.exp (upper - lower) * (Real.log v / Real.log (max u 320)) :=
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (sub_le_sub (henclosure v htv).2
          (henclosure _ (le_max_right u 320)).1))
        (div_pos hlogv (Real.log_pos hu')).le
    _ < (1 + 1 / 76 : ℝ) * (Real.log v / Real.log (max u 320)) := by
      apply mul_lt_mul_of_pos_right _ (div_pos hlogv (Real.log_pos hu'))
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio' (by norm_num)

@[expose] noncomputable def tailMertensConstant (B : ℕ) (γ : ℝ) : ℝ :=
  γ - (∑ p ∈ allPrimesBefore 320, mertensLogFactor p) +
    ∑ p ∈ tailPrimesThrough B, mertensLogCorrection p

/-- The entire (5.2) deduction from the finite H certificate, the
inverse Mertens formula and the certified scalar bounds. -/
theorem tailProduct_of_inverseMertens {B : ℕ} (hB : 320 ≤ B)
    {γ ρ lower upper : ℝ} (hρ : ρ < 1)
    (hfinite : ∀ x : ℝ, 320 ≤ x → x ≤ B → lower ≤ tailHLeft x ∧ tailHLeft x ≤ upper)
    (hmertens : ∀ x : ℝ, (B : ℝ) < x → ∃ δ : ℝ, |δ| ≤ ρ ∧
      (∑ p ∈ allPrimesBefore x, mertensLogFactor p) - Real.log (Real.log x) =
        γ + Real.log (1 + δ))
    (hlower : lower ≤ tailMertensConstant B γ + Real.log (1 - ρ))
    (hupper : tailMertensConstant B γ + 1 / ((B : ℝ) - 1) + Real.log (1 + ρ) ≤ upper)
    (hwidth : Real.exp (upper - lower) - 1 ≤ 0.012869396)
    {u v : ℝ} (hu : 1 < u) (huv : u < v) :
    (∏ p ∈ tailPrimeSlice u v, tailSieveFactor p) <
      (1 + 1 / 76 : ℝ) * (Real.log v / Real.log u) := by
  apply tailProductUniform _ hwidth hu huv
  apply tailHLeft_enclosure hB hρ hfinite _ hlower hupper
  intro x hx
  obtain ⟨δ, hδ, h⟩ := hmertens x hx
  exact ⟨δ, hδ, tailMertensExpansion hB hx h⟩

noncomputable def oddPrimesBefore (x : ℝ) : Finset ℕ :=
  (allPrimesBefore x).filter fun p => 3 ≤ p

theorem mem_oddPrimesBefore {p : ℕ} {x : ℝ} :
    p ∈ oddPrimesBefore x ↔ (p : ℝ) < x ∧ p.Prime ∧ 3 ≤ p := by
  simp only [oddPrimesBefore, Finset.mem_filter, mem_allPrimesBefore, and_assoc]

/-- The full volume V(x) in §5 omits the prime 2. -/
@[expose] noncomputable def tailSieveVolume (x : ℝ) : ℝ :=
  ∏ p ∈ oddPrimesBefore x, (1 - 1 / ((p : ℝ) - 1))

theorem tailSieveVolume_eq_prod (x : ℝ) :
    tailSieveVolume x = ∏ p ∈ oddPrimesBefore x, (1 - 1 / ((p : ℝ) - 1)) := rfl

theorem tailSieveVolume_pos (x : ℝ) : 0 < tailSieveVolume x := by
  apply Finset.prod_pos
  intro p hp
  have hp' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_oddPrimesBefore.mp hp).2.2
  apply sub_pos.mpr
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Cancelling primes below the smaller cutoff gives the half-open product
to which the uniform sieve premise applies, including equal cutoffs. -/
theorem tailSieveVolumeRatio_eq {u v : ℝ} (hu : 320 ≤ u) (huv : u ≤ v) :
    tailSieveVolume u / tailSieveVolume v = ∏ p ∈ tailPrimeSlice u v, tailSieveFactor p := by
  have hsub : oddPrimesBefore u ⊆ oddPrimesBefore v := by
    intro p hp
    rcases mem_oddPrimesBefore.mp hp with ⟨hlt, h⟩
    exact mem_oddPrimesBefore.mpr ⟨hlt.trans_le huv, h⟩
  have hset : oddPrimesBefore v \ oddPrimesBefore u = tailPrimeSlice u v := by
    ext p
    simp only [Finset.mem_sdiff, mem_oddPrimesBefore, mem_tailPrimeSlice]
    constructor
    · rintro ⟨⟨hpv, hp, h₃⟩, hnot⟩
      have hpu : u ≤ (p : ℝ) := le_of_not_gt (fun hlt => hnot ⟨hlt, hp, h₃⟩)
      exact ⟨by exact_mod_cast (hu.trans hpu), hp, hpu, hpv⟩
    · rintro ⟨h, hp, hpu, hpv⟩
      exact ⟨⟨hpv, hp, by omega⟩, fun hlt => hpu.not_gt hlt.1⟩
  have hsplit : (∏ p ∈ tailPrimeSlice u v, (1 - 1 / ((p : ℝ) - 1))) *
      tailSieveVolume u = tailSieveVolume v := by
    rw [← hset]
    exact Finset.prod_sdiff hsub
  have hprod : 0 < ∏ p ∈ tailPrimeSlice u v, (1 - 1 / ((p : ℝ) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    have hp' : (320 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_tailPrimeSlice.mp hp).1
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  calc
    _ = (∏ p ∈ tailPrimeSlice u v, (1 - 1 / ((p : ℝ) - 1)))⁻¹ := by
      rw [← hsplit]
      field_simp [hprod.ne', (tailSieveVolume_pos u).ne']
    _ = ∏ p ∈ tailPrimeSlice u v, (1 - 1 / ((p : ℝ) - 1))⁻¹ :=
      (Finset.prod_inv_distrib _).symm
    _ = _ := Finset.prod_congr rfl fun p hp =>
      (tailSieveFactor_eq_inverse (mem_tailPrimeSlice.mp hp).1).symm

theorem tailSieveVolumeRatio_le {lower upper : ℝ}
    (henclosure : ∀ x : ℝ, 320 ≤ x → lower ≤ tailHLeft x ∧ tailHLeft x ≤ upper)
    (hwidth : Real.exp (upper - lower) - 1 ≤ 0.012869396)
    {u v : ℝ} (hu : 320 ≤ u) (huv : u ≤ v) :
    tailSieveVolume u / tailSieveVolume v ≤
      (1 + 1 / 76 : ℝ) * (Real.log v / Real.log u) := by
  rcases huv.eq_or_lt with rfl | h
  · rw [div_self (tailSieveVolume_pos _).ne', div_self (Real.log_pos (by linarith)).ne']
    norm_num
  · rw [tailSieveVolumeRatio_eq hu huv]
    exact (tailProductUniform henclosure hwidth (by linarith) h).le

end OnePlusThree

module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace OnePlusThree

/-- Transfer the cited critical-line theorem for primitive Dirichlet factors to
the cyclotomic Dedekind zeta function using its finite product factorization. -/
theorem critical_line_of_dirichlet_factors {χ : Type*} (characters : Finset χ)
    (zeta : ℂ → ℂ) (dirichletL : χ → ℂ → ℂ)
    (hfactor : ∀ s : ℂ, 0 < s.re → s.re < 1 →
      zeta s = ∏ c ∈ characters, dirichletL c s)
    (hGRH : ∀ c ∈ characters, ∀ s : ℂ, 0 < s.re → s.re < 1 →
      dirichletL c s = 0 → s.re = 1 / 2)
    {s : ℂ} (hpos : 0 < s.re) (hlt : s.re < 1) (hzero : zeta s = 0) :
    s.re = 1 / 2 := by
  classical
  rw [hfactor s hpos hlt, Finset.prod_eq_zero_iff] at hzero
  obtain ⟨c, hc, hz⟩ := hzero
  exact hGRH c hc s hpos hlt hz

/-- The conductor-discriminant product and the bound on each conductor give
the logarithmic discriminant estimate used in the specialization of Lemma 3.10. -/
theorem log_discriminant_le_of_conductors {χ : Type*} (characters : Finset χ)
    (conductor : χ → ℕ) {absoluteDisc d : ℕ}
    (hcard : characters.card = d.totient)
    (hdisc : absoluteDisc = ∏ c ∈ characters, conductor c)
    (hconductors : ∀ c ∈ characters, 0 < conductor c ∧ conductor c ≤ d) :
    Real.log (absoluteDisc : ℝ) ≤ (d.totient : ℝ) * Real.log (d : ℝ) := by
  rw [hdisc, Nat.cast_prod, Real.log_prod (fun c hc => by
    exact_mod_cast (hconductors c hc).1.ne')]
  calc
    _ ≤ ∑ _c ∈ characters, Real.log (d : ℝ) := by
      apply Finset.sum_le_sum
      intro c hc
      exact Real.log_le_log (by exact_mod_cast (hconductors c hc).1)
        (by exact_mod_cast (hconductors c hc).2)
    _ = _ := by simp [hcard, nsmul_eq_mul]

/-- The odd exceptional moduli in the small-degree case of Lemma 2 are at most five.
For an odd modulus at least nine, the six residues ±1, ±2 and ±4 are distinct units. -/
theorem small_odd_cyclotomic_modulus {d : ℕ} (hodd : Odd d) (hdegree : d.totient < 6) :
    d ≤ 5 := by
  by_contra! hd
  by_cases hlarge : 9 ≤ d
  · have htwo : d.Coprime 2 := Nat.coprime_two_right.mpr hodd
    have hfour : d.Coprime 4 := by simpa using htwo.pow_right 2
    have hone' : d.Coprime (d - 1) :=
      (Nat.coprime_self_sub_right (by omega)).mpr (by simp)
    have htwo' : d.Coprime (d - 2) := (Nat.coprime_self_sub_right (by omega)).mpr htwo
    have hfour' : d.Coprime (d - 4) := (Nat.coprime_self_sub_right (by omega)).mpr hfour
    have hsubset : ({1, 2, 4, d - 4, d - 2, d - 1} : Finset ℕ) ⊆
        (Finset.range d).filter (fun a => d.Coprime a) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
        apply Finset.mem_filter.mpr <;> constructor
      all_goals first | exact Finset.mem_range.mpr (by omega) | assumption | simp
    have hcard : ({1, 2, 4, d - 4, d - 2, d - 1} : Finset ℕ).card = 6 := by
      simp (disch := simp only [Finset.mem_insert, Finset.mem_singleton]; omega) only
        [Finset.card_insert_of_notMem, Finset.card_singleton]
    have hle := Finset.card_le_card hsubset
    rw [hcard, ← Nat.totient_eq_card_coprime] at hle
    omega
  · have hseven : d = 7 := by obtain ⟨k, hk⟩ := hodd; omega
    subst d
    exact (by decide : ¬ Nat.totient 7 < 6) hdegree

/-- Uniform coefficient for the normalized zero mass in Lemma 2.
The last hypothesis is Grenié–Molteni's Lemma 3.10 after the conductor-discriminant
upper bound has been inserted. -/
theorem zero_mass_uniform {d : ℕ} {L B : ℝ} (hodd : Odd d) (hL : 42.83 ≤ L)
    (hlog : Real.log (d : ℝ) ≤ L / 2)
    (hGM : B ≤ 0.5375 * Real.log (d : ℝ) - 1.0355 + 5.3879 / (d.totient : ℝ)) :
    B ≤ 0.26875 * L := by
  have hd : 0 < d := by obtain ⟨k, hk⟩ := hodd; omega
  have hdegree : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  by_cases h : 6 ≤ d.totient
  · have hlarge : (6 : ℝ) ≤ d.totient := by exact_mod_cast h
    have hcorr : (5.3879 : ℝ) / d.totient ≤ 1.0355 :=
      (div_le_iff₀ hdegree).mpr (by linarith)
    linarith
  · have hsmall := small_odd_cyclotomic_modulus hodd (by omega : d.totient < 6)
    have hlogsmall : Real.log (d : ℝ) ≤ 5 :=
      (Real.log_le_self (Nat.cast_nonneg d)).trans (by exact_mod_cast hsmall)
    have hone : (1 : ℝ) ≤ d.totient := by
      exact_mod_cast (show 1 ≤ d.totient from Nat.totient_pos.mpr hd)
    have hcorr : (5.3879 : ℝ) / d.totient ≤ 5.3879 :=
      (div_le_iff₀ hdegree).mpr (by linarith)
    linarith

/-- On the critical line, a unit-modulus coefficient contributes precisely
`sqrt N` times the reciprocal norm in the zero mass. The index type may list
zeros with their multiplicities. -/
theorem critical_line_zero_sum {ι : Type*} {N : ℝ} (hN : 0 < N)
    (zeros coefficients : ι → ℂ) (hGRH : ∀ i, (zeros i).re = 1 / 2)
    (hunit : ∀ i, ‖coefficients i‖ = 1)
    (hsum : Summable fun i => 1 / ‖zeros i * (zeros i + 1)‖) :
    ‖∑' i, coefficients i * (N : ℂ) ^ zeros i / (zeros i * (zeros i + 1))‖ ≤
      Real.sqrt N * ∑' i, 1 / ‖zeros i * (zeros i + 1)‖ := by
  have hterm (i : ι) :
      ‖coefficients i * (N : ℂ) ^ zeros i / (zeros i * (zeros i + 1))‖ =
        Real.sqrt N * (1 / ‖zeros i * (zeros i + 1)‖) := by
    rw [norm_div, norm_mul, hunit, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hN, hGRH,
      ← Real.sqrt_eq_rpow]
    ring
  calc
    _ ≤ ∑' i, ‖coefficients i * (N : ℂ) ^ zeros i / (zeros i * (zeros i + 1))‖ :=
      norm_tsum_le_tsum_norm (by simpa only [hterm] using hsum.mul_left (Real.sqrt N))
    _ = _ := by simp only [hterm, tsum_mul_left]

/-- Dividing the integrated zero term by the height removes one complex power. -/
theorem integrated_zero_power_normalization {N : ℝ} (hN : 0 < N)
    (zero coefficient : ℂ) :
    coefficient * (N : ℂ) ^ (zero + 1) / (zero * (zero + 1)) / N =
      coefficient * (N : ℂ) ^ zero / (zero * (zero + 1)) := by
  have hne : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Complex.cpow_add _ _ hne, Complex.cpow_one]
  by_cases hden : zero * (zero + 1) = 0
  · simp [hden]
  · field_simp [hne, hden]

/-- The integrated main term after division by the degree and by the height. -/
theorem integrated_main_term_normalization {N : ℝ} {n : ℕ} (hN : 0 < N) (hn : 0 < n) :
    (N ^ 2 / 2) / ((n : ℝ) * N) = (N / 2) / (n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hN.ne', hn']

/-- The paper's square-root restriction on the modulus supplies the logarithmic
restriction in `zero_mass_uniform`. -/
theorem modulus_log_le_half_log {N : ℝ} {d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (hmod : (d : ℝ) ≤ Real.sqrt N) : Real.log (d : ℝ) ≤ Real.log N / 2 := by
  rw [← Real.log_sqrt hN.le]
  exact Real.log_le_log (by exact_mod_cast hd) hmod

/-- Specialize Grenié–Molteni, arXiv:1709.07609v3, Lemma 3.10, from its original
discriminant, degree and number of real places to a cyclotomic modulus. -/
theorem cyclotomic_zero_mass_from_discriminant {d realPlaces : ℕ} {mass logDisc : ℝ}
    (hd : 0 < d) (hdisc : logDisc ≤ (d.totient : ℝ) * Real.log (d : ℝ))
    (hGM : mass ≤ 0.5375 * logDisc - 1.0355 * (d.totient : ℝ) +
      5.3879 - 0.2635 * (realPlaces : ℝ)) :
    mass / (d.totient : ℝ) ≤
      0.5375 * Real.log (d : ℝ) - 1.0355 + 5.3879 / (d.totient : ℝ) := by
  have hdegree : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  apply (div_le_iff₀ hdegree).mpr
  rw [add_mul, div_mul_cancel₀ _ hdegree.ne']
  nlinarith only [hGM, hdisc, Nat.cast_nonneg (α := ℝ) realPlaces]

/-- The zero term after dividing the integrated formula by the cyclotomic degree,
with the constant appearing in the proof of Lemma 2. -/
theorem normalized_zero_contribution {ι : Type*} {N L logDisc : ℝ} {d realPlaces : ℕ}
    (hN : 0 < N)
    (hodd : Odd d) (hL : 42.83 ≤ L) (hlog : Real.log (d : ℝ) ≤ L / 2)
    (zeros coefficients : ι → ℂ) (hGRH : ∀ i, (zeros i).re = 1 / 2)
    (hunit : ∀ i, ‖coefficients i‖ = 1)
    (hsum : Summable fun i => 1 / ‖zeros i * (zeros i + 1)‖)
    (hdisc : logDisc ≤ (d.totient : ℝ) * Real.log (d : ℝ))
    (hGM : (∑' i, 1 / ‖zeros i * (zeros i + 1)‖) ≤
      0.5375 * logDisc - 1.0355 * (d.totient : ℝ) + 5.3879 -
        0.2635 * (realPlaces : ℝ)) :
    ‖∑' i, coefficients i * (N : ℂ) ^ zeros i / (zeros i * (zeros i + 1))‖ /
        (d.totient : ℝ) ≤ 0.26875 * L * Real.sqrt N := by
  calc
    _ ≤ (Real.sqrt N * ∑' i, 1 / ‖zeros i * (zeros i + 1)‖) / (d.totient : ℝ) :=
      div_le_div_of_nonneg_right (critical_line_zero_sum hN zeros coefficients hGRH hunit hsum)
        (Nat.cast_nonneg _)
    _ = ((∑' i, 1 / ‖zeros i * (zeros i + 1)‖) / (d.totient : ℝ)) * Real.sqrt N := by ring
    _ ≤ _ := by
      have hd : 0 < d := by obtain ⟨k, hk⟩ := hodd; omega
      exact mul_le_mul_of_nonneg_right (zero_mass_uniform hodd hL hlog
        (cyclotomic_zero_mass_from_discriminant hd hdisc hGM)) (Real.sqrt_nonneg _)

end OnePlusThree

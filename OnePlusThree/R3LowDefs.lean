import OnePlusThree.R3PrimeMassDefs
import Mathlib.Analysis.Convex.Function

namespace OnePlusThree

noncomputable abbrev r3LowPrimeCount (s b : ℝ) : ℝ :=
  0.164 * Real.exp s * (1+b-s)/b + 256

/-- Three exact trial cutoffs retain the odd primes through 37, 13 and 3. -/
noncomputable abbrev r3LowMain (L : ℝ) : ℝ :=
  ((51765/262144)*(0.213+0.01423*L) +
    (33/128-51765/262144)*r3PrimeW (L/2-14) (0.43*L) +
    (1/2-33/128)*r3PrimeW (L/2-9) (0.43*L)) / (72/43)

noncomputable abbrev r3LowProgression (L : ℝ) : ℝ :=
  0.54*L*Real.exp (-L/2) * (131072 +
    (2016*r3LowPrimeCount (L/2-14) (0.43*L) +
      30*r3LowPrimeCount (L/2-9) (0.43*L) + 2*r3LowPrimeCount (0.43*L) (0.43*L))/(72/43))

noncomputable abbrev r3LowExcess (L : ℝ) : ℝ :=
  0.174262-0.006342-r3LowMain L-r3LowProgression L-2.55*L*Real.exp (-L/4)-0.8/L

theorem r3Low_concave_min {f : ℝ → ℝ} {c L : ℝ} (hf : ConcaveOn ℝ (Set.Icc 42.83 70) f)
    (hleft : c < f 42.83) (hright : c < f 70) (hL : L ∈ Set.Icc 42.83 70) : c < f L := by
  have ha : 0 ≤ (70-L)/(70-42.83) := div_nonneg (sub_nonneg.mpr hL.2) (by norm_num)
  have hb : 0 ≤ (L-42.83)/(70-42.83) := div_nonneg (sub_nonneg.mpr hL.1) (by norm_num)
  have hab : (70-L)/(70-42.83)+(L-42.83)/(70-42.83)=1 := by ring
  have h := hf.2 (show (42.83:ℝ) ∈ Set.Icc 42.83 70 by constructor <;> norm_num)
    (show (70:ℝ) ∈ Set.Icc 42.83 70 by constructor <;> norm_num) ha hb hab
  simp only [smul_eq_mul] at h
  have he : (70-L)/(70-42.83)*42.83 + (L-42.83)/(70-42.83)*70=L := by ring
  rw [he] at h
  let m := min (f 42.83) (f 70)
  have hm : c < m := lt_min hleft hright
  calc c < m := hm
    _ = ((70-L)/(70-42.83))*m + ((L-42.83)/(70-42.83))*m := by rw [← add_mul, hab,one_mul]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)).trans h

/-- Conversion from the normalized score, with X=N/2. -/
theorem r3Low_representation {L N R : ℝ} (hL : 42.83 ≤ L) (hN : 0 < N)
    (hscore : 0.8/L+0.004 < L*R/(N/2)) : 0.485 < R*L^2/N := by
  have hpos : 0 < L := by linarith
  have h := (lt_div_iff₀ (show 0 < N/2 by positivity)).mp hscore
  have h' := mul_lt_mul_of_pos_right h hpos
  field_simp [ne_of_gt hpos] at h'
  apply (lt_div_iff₀ hN).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hL) hN.le, mul_pos hpos hN]

end OnePlusThree

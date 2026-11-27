module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OnePlusThree.Moduli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace OnePlusThree

/-- Combine the individual upper-sieve estimates using the nonnegative
Richert weights, retaining the actual sum of absolute error coefficients. -/
theorem finite_weighted_upper_sieve {ι : Type*} (primes : Finset ι)
    (weight sift main cost : ι → ℝ) (X E : ℝ)
    (hweight : ∀ p ∈ primes, 0 ≤ weight p)
    (hsift : ∀ p ∈ primes, sift p ≤ X * main p + E * cost p) :
    (∑ p ∈ primes, weight p * sift p) ≤ X * (∑ p ∈ primes, weight p * main p) +
      E * (∑ p ∈ primes, weight p * cost p) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  calc
    weight p * sift p ≤ weight p * (X * main p + E * cost p) :=
      mul_le_mul_of_nonneg_left (hsift p hp) (hweight p hp)
    _ = _ := by ring

/-- Insert the one-sided lower and weighted upper sieve estimates in the
Richert expression and use the total coefficient bound from (4.3). -/
theorem finite_sieve_normalized {X E parameter lowerSift weightedUpperSifts
    lowerMain weightedUpperMain lowerCost weightedUpperCost cost : ℝ}
    (hX : 0 < X) (hE : 0 ≤ E) (hparameter : 0 < parameter)
    (hlower : X * lowerMain - E * lowerCost ≤ lowerSift)
    (hupper : weightedUpperSifts ≤ X * weightedUpperMain + E * weightedUpperCost)
    (hcost : lowerCost + weightedUpperCost / parameter ≤ cost) :
    lowerMain - weightedUpperMain / parameter - E / X * cost ≤
      (lowerSift - weightedUpperSifts / parameter) / X := by
  have hu := div_le_div_of_nonneg_right hupper hparameter.le
  have hcost' := mul_le_mul_of_nonneg_left hcost hE
  apply (le_div_iff₀ hX).mpr
  calc
    _ = X * (lowerMain - weightedUpperMain / parameter) - E * cost := by
      field_simp [hX.ne', hparameter.ne']
    _ ≤ X * (lowerMain - weightedUpperMain / parameter) -
        E * (lowerCost + weightedUpperCost / parameter) := sub_le_sub_left hcost' _
    _ = (X * lowerMain - E * lowerCost) -
        (X * weightedUpperMain + E * weightedUpperCost) / parameter := by
      simp only [div_eq_mul_inv]; ring
    _ ≤ _ := sub_le_sub hlower hu

/-- Divide the actual Richert inequality (3.3) by its positive mass scale. -/
theorem finite_richert_normalized {L representations X weighted squareLoss J : ℝ}
    (hX : 0 < X)
    (hscore : weighted - X * (squareLoss + J) ≤ L * representations) :
    weighted / X - squareLoss - J ≤ L * representations / X := by
  apply (le_div_iff₀ hX).mpr
  calc
    _ = weighted - X * (squareLoss + J) := by field_simp [hX.ne']; ring
    _ ≤ _ := hscore

/-- The weight upper bound and the bound for the mass of a bin give the
upper bound used in (4.9), before multiplication by the sieve volume. -/
theorem finite_bin_weighted_mass_le {ι : Type*} (primes : Finset ι)
    (weight mass : ι → ℝ) {weightBound massBound : ℝ}
    (hweight : ∀ p ∈ primes, weight p ≤ weightBound)
    (hmass : ∀ p ∈ primes, 0 ≤ mass p) (hweightBound : 0 ≤ weightBound)
    (hmassBound : ∑ p ∈ primes, mass p ≤ massBound) :
    ∑ p ∈ primes, weight p * mass p ≤ weightBound * massBound := by
  calc
    _ ≤ ∑ p ∈ primes, weightBound * mass p :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hweight p hp) (hmass p hp)
    _ = weightBound * ∑ p ∈ primes, mass p := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hmassBound hweightBound

/-- The signed finite main term dominates the true volume times the
certificate bracket of (4.9). The gaps supplied by the recursion are
normalized by the true volume. -/
theorem finite_cell_main_term_bound {ι : Type*} (bins : Finset ι)
    {volume parameter lowerGap lowerEnvelope : ℝ}
    (weightedMass weightBound massBound upperGap upperEnvelope : ι → ℝ)
    (hvolume : 0 < volume) (hparameter : 0 < parameter)
    (hlower : lowerGap / volume ≤ lowerEnvelope)
    (hweightedNonneg : ∀ j ∈ bins, 0 ≤ weightedMass j)
    (hweighted : ∀ j ∈ bins, weightedMass j ≤ weightBound j * massBound j)
    (hupperNonneg : ∀ j ∈ bins, 0 ≤ upperEnvelope j)
    (hupper : ∀ j ∈ bins, upperGap j / volume ≤ upperEnvelope j) :
    volume * (1 - lowerEnvelope -
      (∑ j ∈ bins, weightBound j * massBound j * (1 + upperEnvelope j)) / parameter) ≤
    volume - lowerGap - (∑ j ∈ bins, weightedMass j * (volume + upperGap j)) / parameter := by
  have hsum : (∑ j ∈ bins, weightedMass j * (volume + upperGap j)) ≤
      volume * ∑ j ∈ bins, weightBound j * massBound j * (1 + upperEnvelope j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hgap := (div_le_iff₀ hvolume).mp (hupper j hj)
    have htotal := add_nonneg hvolume.le (mul_nonneg (hupperNonneg j hj) hvolume.le)
    calc
      _ ≤ weightedMass j * (volume + upperEnvelope j * volume) :=
        mul_le_mul_of_nonneg_left (by linarith) (hweightedNonneg j hj)
      _ ≤ (weightBound j * massBound j) * (volume + upperEnvelope j * volume) :=
        mul_le_mul_of_nonneg_right (hweighted j hj) htotal
      _ = _ := by ring
  have hcost := div_le_div_of_nonneg_right hsum hparameter.le
  have hlow := (div_le_iff₀ hvolume).mp hlower
  calc
    _ = volume - lowerEnvelope * volume -
          (volume * ∑ j ∈ bins, weightBound j * massBound j * (1 + upperEnvelope j)) /
          parameter := by simp only [div_eq_mul_inv]; ring
    _ ≤ _ := by linarith

/-- The normalized form of the progression error with X = N/2. -/
theorem finite_normalized_progression_error {N : ℝ} (hN : 0 < N) :
    (0.27 * Real.log N * Real.sqrt N) / (N / 2) =
      0.54 * Real.log N * Real.exp (-Real.log N / 2) := by
  rw [neg_div, Real.exp_neg, Real.exp_half, Real.exp_log hN]
  calc
    _ = (0.27 * Real.log N * Real.sqrt N) / (Real.sqrt N ^ 2 / 2) := by
      rw [Real.sq_sqrt hN.le]
    _ = _ := by field_simp [(Real.sqrt_pos.2 hN).ne']; ring

/-- The endpoint value bounds the normalized progression error everywhere in the cell. -/
theorem finite_progression_error_antitone {a L : ℝ} (ha : 2 ≤ a) (hL : a ≤ L) :
    0.54 * L * Real.exp (-L / 2) ≤ 0.54 * a * Real.exp (-a / 2) := by
  have hexp := Real.add_one_le_exp ((L - a) / 2)
  have hscaled : L ≤ a * Real.exp ((L - a) / 2) := by
    calc
      L ≤ a * ((L - a) / 2 + 1) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hL)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by linarith)
  have hproduct := mul_le_mul_of_nonneg_right hscaled (Real.exp_pos (-L / 2)).le
  rw [mul_assoc, ← Real.exp_add, show (L - a) / 2 + -L / 2 = -a / 2 by ring] at hproduct
  linarith

/-- Equation (4.10), with the normalized sieve and Richert inequalities as
inputs. Bracket positivity is used at the replacement of the true volume. -/
theorem finite_closed_cell_bound {L a representations X weighted mainTerm volume volumeLower
    bracket squareLoss squareBound JValue JLeft cost : ℝ}
    (ha : 2 ≤ a) (hL : a ≤ L) (hvolume : volumeLower ≤ volume)
    (hbracket : 0 ≤ bracket) (hmain : volume * bracket ≤ mainTerm)
    (hsieve : mainTerm - 0.54 * L * Real.exp (-L / 2) * cost ≤ weighted / X)
    (hcost : 0 ≤ cost) (hsquare : squareLoss ≤ squareBound) (hJ : JValue ≤ JLeft)
    (hscore : weighted / X - squareLoss - JValue ≤ L * representations / X) :
    volumeLower * bracket - squareBound - JLeft - 0.54 * a * Real.exp (-a / 2) * cost ≤
      L * representations / X := by
  have hvol := mul_le_mul_of_nonneg_right hvolume hbracket
  have herr := mul_le_mul_of_nonneg_right (finite_progression_error_antitone ha hL) hcost
  linarith

/-- Equation (4.10) directly from the unnormalized upper and lower sieves,
the Richert inequality (3.3), the relative gap bounds from the recursions,
and the numerical bounds on one cell. -/
theorem finite_closed_cell_from_raw_sifts {ι : Type*} (bins : Finset ι)
    (weightedMass weightBound massBound upperGap upperEnvelope : ι → ℝ)
    {a N representations parameter volume volumeLower lowerGap lowerEnvelope
      lowerSift weightedUpperSift lowerCost weightedUpperCost cost
      squareLoss squareBound JValue JLeft : ℝ}
    (hN : 0 < N) (ha : 2 ≤ a) (hL : a ≤ Real.log N)
    (hparameter : 0 < parameter) (hvolume : 0 < volume) (hvolumeLower : volumeLower ≤ volume)
    (hlowerGap : lowerGap / volume ≤ lowerEnvelope)
    (hweightedNonneg : ∀ j ∈ bins, 0 ≤ weightedMass j)
    (hweighted : ∀ j ∈ bins, weightedMass j ≤ weightBound j * massBound j)
    (hupperNonneg : ∀ j ∈ bins, 0 ≤ upperEnvelope j)
    (hupperGap : ∀ j ∈ bins, upperGap j / volume ≤ upperEnvelope j)
    (hlower : N / 2 * (volume - lowerGap) -
      (0.27 * Real.log N * Real.sqrt N) * lowerCost ≤ lowerSift)
    (hupper : weightedUpperSift ≤ N / 2 *
      (∑ j ∈ bins, weightedMass j * (volume + upperGap j)) +
      (0.27 * Real.log N * Real.sqrt N) * weightedUpperCost)
    (htotalCost : lowerCost + weightedUpperCost / parameter ≤ cost) (hcost : 0 ≤ cost)
    (hbracket : 0 ≤ 1 - lowerEnvelope -
      (∑ j ∈ bins, weightBound j * massBound j * (1 + upperEnvelope j)) / parameter)
    (hsquare : squareLoss ≤ squareBound) (hJ : JValue ≤ JLeft)
    (hscore : lowerSift - weightedUpperSift / parameter - N / 2 * (squareLoss + JValue)
      ≤ Real.log N * representations) :
    volumeLower * (1 - lowerEnvelope -
      (∑ j ∈ bins, weightBound j * massBound j * (1 + upperEnvelope j)) / parameter) -
      squareBound - JLeft - 0.54 * a * Real.exp (-a / 2) * cost ≤
      Real.log N * representations / (N / 2) := by
  have hmass : 0 < N / 2 := by linarith
  have hE : 0 ≤ 0.27 * Real.log N * Real.sqrt N :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg N)
  have hsift := finite_sieve_normalized hmass hE hparameter hlower hupper htotalCost
  rw [finite_normalized_progression_error hN] at hsift
  have hmain := finite_cell_main_term_bound bins weightedMass weightBound massBound
    upperGap upperEnvelope hvolume hparameter hlowerGap hweightedNonneg hweighted
    hupperNonneg hupperGap
  exact finite_closed_cell_bound ha hL hvolumeLower hbracket hmain hsift hcost hsquare hJ
    (finite_richert_normalized hmass hscore)

/-- Consecutive closed cells cover their total interval, including common endpoints. -/
theorem finite_adjacent_cells_cover (endpoint : ℕ → ℝ) (n : ℕ) (L : ℝ)
    (hfirst : endpoint 0 ≤ L) (hlast : L ≤ endpoint (n + 1)) :
    ∃ i ≤ n, endpoint i ≤ L ∧ L ≤ endpoint (i + 1) := by
  induction n with
  | zero => exact ⟨0, le_rfl, hfirst, hlast⟩
  | succ n ih =>
    by_cases h : L ≤ endpoint (n + 1)
    · obtain ⟨i, hi, hlo, hhi⟩ := ih h
      exact ⟨i, Nat.le_succ_of_le hi, hlo, hhi⟩
    · exact ⟨n + 1, le_rfl, (lt_of_not_ge h).le, hlast⟩

/-- The row left endpoint and the printed lower bound in Table 1. -/
def finiteCertificateRow : Fin 8 → ℝ × ℝ
  | 0 => (42.83, 0.058278598)
  | 1 => (60, 0.027098546)
  | 2 => (130, 0.014201086)
  | 3 => (220, 0.005282095)
  | 4 => (440, 0.002173301)
  | 5 => (1000, 0.000846726)
  | 6 => (2500, 0.000343590)
  | _ => (6000, 0.000155156)

theorem finite_table_coefficient (row : Fin 8) :
    0 ≤ (finiteCertificateRow row).2 ∧
    (0.423363 : ℝ) ≤ (finiteCertificateRow row).2 * (finiteCertificateRow row).1 / 2 := by
  fin_cases row <;> norm_num [finiteCertificateRow]

/-- Apply (4.10) to one of the 166 closed cells and convert the corresponding
numerical lower bound into a bound for the representation count. -/
theorem finite_166_representation_bound (endpoint : ℕ → ℝ) (row : ℕ → Fin 8)
    (net : ℕ → ℝ) {L N representations : ℝ}
    (hN : 0 < N) (hL : 42.83 ≤ L) (hU : L ≤ 12000)
    (hfirst : endpoint 0 = 42.83) (hlast : endpoint 166 = 12000)
    (hrow : ∀ i < 166, (finiteCertificateRow (row i)).1 ≤ endpoint i)
    (hnumeric : ∀ i < 166, (finiteCertificateRow (row i)).2 ≤ net i)
    (hanalytic : ∀ i < 166, endpoint i ≤ L → L ≤ endpoint (i + 1) →
      net i ≤ L * representations / (N / 2)) :
    0.423363 * N / L ^ 2 ≤ representations := by
  have hzero : endpoint 0 ≤ L := by simpa only [hfirst] using hL
  have hend : L ≤ endpoint 166 := by simpa only [hlast] using hU
  obtain ⟨i, hi, hlo, hhi⟩ := finite_adjacent_cells_cover endpoint 165 L hzero hend
  have hi' : i < 166 := Nat.lt_succ_of_le hi
  have hpositive : 0 < L := by linarith
  obtain ⟨hnonneg, hcoef⟩ := finite_table_coefficient (row i)
  have hleft := mul_le_mul_of_nonneg_left ((hrow i hi').trans hlo) hnonneg
  have hrepresented := (le_div_iff₀ (show 0 < N / 2 by linarith)).mp
    ((hnumeric i hi').trans (hanalytic i hi' hlo hhi))
  apply (div_le_iff₀ (sq_pos_of_pos hpositive)).mpr
  calc
    0.423363 * N ≤ ((finiteCertificateRow (row i)).2 * L / 2) * N :=
      mul_le_mul_of_nonneg_right (by linarith) hN.le
    _ = ((finiteCertificateRow (row i)).2 * (N / 2)) * L := by ring
    _ ≤ (L * representations) * L := mul_le_mul_of_nonneg_right hrepresented hpositive.le
    _ = _ := by ring

/-- Endpoints printed by the author's finite certificate, in hundredths. -/
@[expose] def finiteCellHundredths : Array ℕ :=
  #[
    4283, 4360, 4438, 4517, 4598, 4680, 4764, 4849, 4936, 5024, 5114, 5206,
    5299, 5394, 5491, 5589, 5689, 5791, 5895, 6000, 6150, 6303, 6460, 6621,
    6786, 6955, 7128, 7306, 7488, 7675, 7866, 8062, 8263, 8469, 8680, 8897,
    9119, 9346, 9579, 9818, 10063, 10314, 10571, 10835, 11105, 11382, 11666, 11957,
    12255, 12561, 12875, 13000, 13351, 13711, 14081, 14461, 14851, 15251, 15662, 16084,
    16518, 16963, 17421, 17891, 18374, 18870, 19379, 19902, 20439, 20990, 21556, 22000,
    22660, 23339, 24039, 24760, 25502, 26267, 27055, 27866, 28701, 29562, 30448, 31361,
    32301, 33270, 34268, 35296, 36354, 37444, 38567, 39724, 40915, 42142, 43406, 44000,
    45980, 48049, 50211, 52470, 54831, 57298, 59876, 62570, 65385, 68327, 71401, 74614,
    77971, 81479, 85145, 88976, 92979, 97163, 100000, 105000, 110250, 115762, 121550, 127627,
    134008, 140708, 147743, 155130, 162886, 171030, 179581, 188560, 197988, 207887, 218281, 229195,
    240654, 250000, 262500, 275625, 289406, 303876, 319069, 335022, 351773, 369361, 387829, 407220,
    427581, 448960, 471408, 494978, 519726, 545712, 572997, 600000, 630000, 661500, 694575, 729303,
    765768, 804056, 844258, 886470, 930793, 977332, 1026198, 1077507, 1131382, 1187951, 1200000]

@[expose] noncomputable def finiteCellEndpoint (i : ℕ) : ℝ :=
  (((finiteCellHundredths[i]?).getD 0 : ℕ) : ℝ) / 100

/-- The row assignment from the eight cell counts in Table 1. -/
@[expose] def finiteCellRow (i : ℕ) : Fin 8 :=
  if i < 19 then 0 else if i < 51 then 1 else if i < 71 then 2 else
  if i < 95 then 3 else if i < 114 then 4 else if i < 133 then 5 else
  if i < 151 then 6 else 7

private def finiteRowLeftHundredths (r : Fin 8) : ℕ :=
  ((#[4283, 6000, 13000, 22000, 44000, 100000, 250000, 600000] : Array ℕ)[r.val]?).getD 0

private theorem finite_row_left_eq (r : Fin 8) :
    (finiteCertificateRow r).1 = (finiteRowLeftHundredths r : ℝ) / 100 := by
  fin_cases r <;> norm_num [finiteCertificateRow, finiteRowLeftHundredths]

set_option maxRecDepth 4096 in
private theorem finite_cell_left_verified (i : Fin 166) :
    finiteRowLeftHundredths (finiteCellRow i.val) ≤ (finiteCellHundredths[i.val]?).getD 0 := by
  have check : ∀ j : Fin 166, finiteRowLeftHundredths (finiteCellRow j.val) ≤
      (finiteCellHundredths[j.val]?).getD 0 := by decide
  exact check i

set_option maxRecDepth 4096 in
/-- The fixed certificate grid covers the entire finite range. The numerical
input is the printed row bound for the right side of (4.10); the analytic
input is (4.10) on the corresponding cell, as proved by
`finite_closed_cell_bound`. -/
theorem finite_grid_representation_bound (net : ℕ → ℝ) {L N representations : ℝ}
    (hN : 0 < N) (hL : 42.83 ≤ L) (hU : L ≤ 12000)
    (hnumeric : ∀ i < 166, (finiteCertificateRow (finiteCellRow i)).2 ≤ net i)
    (hanalytic : ∀ i < 166, finiteCellEndpoint i ≤ L → L ≤ finiteCellEndpoint (i + 1) →
      net i ≤ L * representations / (N / 2)) :
    0.423363 * N / L ^ 2 ≤ representations := by
  apply finite_166_representation_bound finiteCellEndpoint finiteCellRow net hN hL hU
  · change (4283 : ℝ) / 100 = 42.83
    norm_num
  · change (1200000 : ℝ) / 100 = 12000
    norm_num
  · intro i hi
    rw [finite_row_left_eq]
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 100)
    exact_mod_cast finite_cell_left_verified ⟨i, hi⟩
  · exact hnumeric
  · exact hanalytic

/-- The quantities used in one application of the finite sieve. Fields for
the actual sequence (sift, volume, gaps and masses) and for their enclosures
are kept separate. -/
structure FiniteSieveCell (ι : Type*) where
  bins : Finset ι
  weightedMass : ι → ℝ
  weightBound : ι → ℝ
  massBound : ι → ℝ
  upperGap : ι → ℝ
  upperEnvelope : ι → ℝ
  parameter : ℝ
  volume : ℝ
  volumeLower : ℝ
  lowerGap : ℝ
  lowerEnvelope : ℝ
  lowerSift : ℝ
  weightedUpperSift : ℝ
  lowerCost : ℝ
  weightedUpperCost : ℝ
  cost : ℝ
  squareLoss : ℝ
  squareBound : ℝ
  JValue : ℝ
  JLeft : ℝ

@[expose] noncomputable def FiniteSieveCell.bracket {ι : Type*} (c : FiniteSieveCell ι) : ℝ :=
  1 - c.lowerEnvelope -
    (∑ j ∈ c.bins, c.weightBound j * c.massBound j * (1 + c.upperEnvelope j)) / c.parameter

@[expose] noncomputable def FiniteSieveCell.net {ι : Type*} (c : FiniteSieveCell ι) (a : ℝ) : ℝ :=
  c.volumeLower * c.bracket - c.squareBound - c.JLeft - 0.54 * a * Real.exp (-a / 2) * c.cost

/-- The one-sided estimates the other parts of the sieve must provide for
the actual sequence in a cell. These conditions are quantified only at a
value of N whose logarithm belongs to that cell. -/
structure FiniteSieveCell.SiftEstimates {ι : Type*} (c : FiniteSieveCell ι)
    (N representations : ℝ) : Prop where
  parameter_pos : 0 < c.parameter
  volume_pos : 0 < c.volume
  volume_lower : c.volumeLower ≤ c.volume
  lower_gap : c.lowerGap / c.volume ≤ c.lowerEnvelope
  weighted_mass_nonneg : ∀ j ∈ c.bins, 0 ≤ c.weightedMass j
  weighted_mass_le : ∀ j ∈ c.bins, c.weightedMass j ≤ c.weightBound j * c.massBound j
  upper_envelope_nonneg : ∀ j ∈ c.bins, 0 ≤ c.upperEnvelope j
  upper_gap : ∀ j ∈ c.bins, c.upperGap j / c.volume ≤ c.upperEnvelope j
  lower_sieve : N / 2 * (c.volume - c.lowerGap) -
    (0.27 * Real.log N * Real.sqrt N) * c.lowerCost ≤ c.lowerSift
  upper_sieve : c.weightedUpperSift ≤ N / 2 *
    (∑ j ∈ c.bins, c.weightedMass j * (c.volume + c.upperGap j)) +
    (0.27 * Real.log N * Real.sqrt N) * c.weightedUpperCost
  cost_nonneg : 0 ≤ c.cost
  square_loss : c.squareLoss ≤ c.squareBound
  endpoint_loss : c.JValue ≤ c.JLeft
  richert : c.lowerSift - c.weightedUpperSift / c.parameter -
    N / 2 * (c.squareLoss + c.JValue) ≤ Real.log N * representations

structure FiniteSieveCell.Estimates {ι : Type*} (c : FiniteSieveCell ι)
    (N representations : ℝ) : Prop extends c.SiftEstimates N representations where
  total_cost : c.lowerCost + c.weightedUpperCost / c.parameter ≤ c.cost

/-- Actual supports in (4.3), their modulus ranges, and the per-bin
certificate enclosures. The normalized total-cost inequality follows below
from the disjointness and counting of the modulus families. -/
structure FiniteSieveCell.SupportCounts (c : FiniteSieveCell ℕ) where
  smallProduct : ℕ
  middle : Finset ℕ
  lower : Finset ℕ
  upper : ℕ → Finset ℕ
  weight : ℕ → ℝ
  bin : ℕ → ℕ
  primeCount : ℕ → ℕ
  supportBound : ℕ → ℕ
  modulusCap : ℕ
  level : ℝ
  cap_le_level : (modulusCap : ℝ) ≤ level
  prime : ∀ q ∈ middle, Nat.Prime q
  separated : ∀ q ∈ middle, ¬ q ∣ smallProduct
  lower_divides : ∀ d ∈ lower, d ∣ smallProduct
  upper_divides : ∀ q ∈ middle, ∀ d ∈ upper q, d ∣ smallProduct
  lower_range : ∀ d ∈ lower, d ∈ Finset.Icc 1 modulusCap
  upper_range : ∀ q ∈ middle, ∀ d ∈ upper q, q * d ∈ Finset.Icc 1 modulusCap
  weight_le_parameter : ∀ q ∈ middle, weight q ≤ c.parameter
  in_bins : ∀ q ∈ middle, bin q ∈ c.bins
  weight_le_bin : ∀ q ∈ middle, weight q ≤ c.weightBound (bin q)
  bin_nonneg : ∀ j ∈ c.bins, 0 ≤ c.weightBound j
  upper_card : ∀ q ∈ middle, (upper q).card ≤ supportBound (bin q)
  bin_count : ∀ j ∈ c.bins, (middle.filter (fun q => bin q = j)).card ≤ primeCount j
  lower_cost_eq : c.lowerCost = lower.card
  upper_cost_eq : c.weightedUpperCost = ∑ q ∈ middle, weight q * ((upper q).card : ℝ)
  certificate_cost : min level ((lower.card : ℝ) +
    (∑ j ∈ c.bins, (primeCount j : ℝ) * (c.weightBound j * supportBound j)) / c.parameter) ≤ c.cost

theorem FiniteSieveCell.SupportCounts.total_cost {c : FiniteSieveCell ℕ}
    (s : c.SupportCounts) (hp : 0 < c.parameter) :
    c.lowerCost + c.weightedUpperCost / c.parameter ≤ c.cost := by
  have hcount := sieve_moduli_count_le s.smallProduct s.modulusCap s.middle s.lower s.upper
    s.prime s.separated s.lower_divides s.upper_divides s.lower_range s.upper_range
  have hcap : (s.lower.card : ℝ) + ∑ q ∈ s.middle, ((s.upper q).card : ℝ) ≤ s.modulusCap := by
    exact_mod_cast hcount
  rw [s.lower_cost_eq, s.upper_cost_eq]
  exact (sieve_cost_raw_min s.middle c.bins s.lower s.bin s.upper s.weight c.weightBound
    s.primeCount s.supportBound hp s.weight_le_parameter (hcap.trans s.cap_le_level)
    s.in_bins s.weight_le_bin s.bin_nonneg s.upper_card s.bin_count).trans s.certificate_cost

set_option maxRecDepth 4096 in
theorem finite_cell_endpoint_start {i : ℕ} (hi : i < 166) :
    (42.83 : ℝ) ≤ finiteCellEndpoint i := by
  have rowCheck : ∀ r : Fin 8, 4283 ≤ finiteRowLeftHundredths r := by decide
  have h := (rowCheck (finiteCellRow i)).trans (finite_cell_left_verified ⟨i, hi⟩)
  unfold finiteCellEndpoint
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).mpr
  calc
    (42.83 : ℝ) * 100 = 4283 := by norm_num
    _ ≤ _ := by exact_mod_cast h

/-- On the fixed 166-cell grid, obtain (4.10) from the two raw sieves in
each cell. The two numerical inputs are exactly the nonnegative bracket and
the table's printed lower bound for the right-hand side of (4.10). -/
theorem finite_grid_from_raw_sifts {ι : Type*} (cells : ℕ → FiniteSieveCell ι)
    {N representations : ℝ} (hN : 0 < N)
    (hL : 42.83 ≤ Real.log N) (hU : Real.log N ≤ 12000)
    (hbracket : ∀ i < 166, 0 ≤ (cells i).bracket)
    (htable : ∀ i < 166, (finiteCertificateRow (finiteCellRow i)).2 ≤
      (cells i).net (finiteCellEndpoint i))
    (hestimates : ∀ i < 166, finiteCellEndpoint i ≤ Real.log N →
      Real.log N ≤ finiteCellEndpoint (i + 1) → (cells i).Estimates N representations) :
    0.423363 * N / Real.log N ^ 2 ≤ representations := by
  apply finite_grid_representation_bound (fun i => (cells i).net (finiteCellEndpoint i))
    hN hL hU htable
  intro i hi hlo hhi
  have h := hestimates i hi hlo hhi
  exact finite_closed_cell_from_raw_sifts (cells i).bins (cells i).weightedMass
    (cells i).weightBound (cells i).massBound (cells i).upperGap (cells i).upperEnvelope
    hN (le_trans (by norm_num) (finite_cell_endpoint_start hi)) hlo h.parameter_pos h.volume_pos h.volume_lower
    h.lower_gap h.weighted_mass_nonneg h.weighted_mass_le h.upper_envelope_nonneg h.upper_gap
    h.lower_sieve h.upper_sieve h.total_cost h.cost_nonneg (hbracket i hi)
    h.square_loss h.endpoint_loss h.richert

/-- Instantiate the finite grid with the actual support families in (4.3),
simultaneously using the modulus cap and the certified bucket bound. -/
theorem finite_grid_from_support_counts (cells : ℕ → FiniteSieveCell ℕ)
    {N representations : ℝ} (hN : 0 < N)
    (hL : 42.83 ≤ Real.log N) (hU : Real.log N ≤ 12000)
    (hbracket : ∀ i < 166, 0 ≤ (cells i).bracket)
    (htable : ∀ i < 166, (finiteCertificateRow (finiteCellRow i)).2 ≤
      (cells i).net (finiteCellEndpoint i))
    (hcounts : ∀ i < 166, (cells i).SupportCounts)
    (hsifts : ∀ i < 166, finiteCellEndpoint i ≤ Real.log N →
      Real.log N ≤ finiteCellEndpoint (i + 1) → (cells i).SiftEstimates N representations) :
    0.423363 * N / Real.log N ^ 2 ≤ representations := by
  apply finite_grid_from_raw_sifts cells hN hL hU hbracket htable
  intro i hi hlo hhi
  have h := hsifts i hi hlo hhi
  exact { toSiftEstimates := h, total_cost := (hcounts i hi).total_cost h.parameter_pos }

end OnePlusThree

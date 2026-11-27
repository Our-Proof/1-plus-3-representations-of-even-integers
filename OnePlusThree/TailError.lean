module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import OnePlusThree.Moduli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace OnePlusThree

/-- For either the original sequence (base 1) or the sequence indexed by q,
normalizing by its actual mass replaces r_(base*d) by r_(base*d) - g(d) r_base. -/
theorem tail_normalized_remainder_eq (mass density : ℕ → ℝ) (X : ℝ) (base d : ℕ)
    (hmul : density (base * d) = density base * density d) :
    mass (base * d) - density d * mass base =
      (mass (base * d) - X * density (base * d)) -
        density d * (mass base - X * density base) := by
  rw [hmul]
  ring

theorem tail_normalized_remainder_le (mass density : ℕ → ℝ) (X E : ℝ) (base d : ℕ)
    (hmul : density (base * d) = density base * density d)
    (hd : 0 ≤ density d) (hd' : density d ≤ 1)
    (hbase : |mass base - X * density base| ≤ E)
    (hmod : |mass (base * d) - X * density (base * d)| ≤ E) :
    |mass (base * d) - density d * mass base| ≤ 2 * E := by
  rw [tail_normalized_remainder_eq mass density X base d hmul]
  have hscaled : |density d * (mass base - X * density base)| ≤ E := by
    rw [abs_mul, abs_of_nonneg hd]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd').trans hbase
  calc
    _ ≤ |mass (base * d) - X * density (base * d)| +
        |density d * (mass base - X * density base)| := abs_sub _ _
    _ ≤ 2 * E := by linarith

/-- The first term pays for replacing the total mass in the main term.
The sum pays for the remainders in the explicit sieve theorem. -/
def tailSieveError (mass density : ℕ → ℝ) (X coefficient : ℝ)
    (base : ℕ) (divisors : Finset ℕ) : ℝ :=
  |coefficient * (mass base - X * density base)| +
    ∑ d ∈ divisors, |mass (base * d) - density d * mass base|

theorem tail_sieve_error_nonneg (mass density : ℕ → ℝ) (X coefficient : ℝ)
    (base : ℕ) (divisors : Finset ℕ) :
    0 ≤ tailSieveError mass density X coefficient base divisors :=
  add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Presence of 1 in the remainder sum pays the one-off cost of the mass replacement. -/
theorem tail_sieve_error_le (mass density : ℕ → ℝ) (X E coefficient : ℝ)
    (base : ℕ) (divisors : Finset ℕ) (hone : 1 ∈ divisors)
    (hcoef : |coefficient| ≤ 2) (hbase : |mass base - X * density base| ≤ E)
    (hmod : ∀ d ∈ divisors, |mass (base * d) - X * density (base * d)| ≤ E)
    (hdens : ∀ d ∈ divisors, 0 ≤ density d ∧ density d ≤ 1)
    (hmul : ∀ d ∈ divisors, density (base * d) = density base * density d) :
    tailSieveError mass density X coefficient base divisors ≤ 4 * E * divisors.card := by
  have hmain : |coefficient * (mass base - X * density base)| ≤ 2 * E := by
    rw [abs_mul]
    exact mul_le_mul hcoef hbase (abs_nonneg _) (by norm_num)
  have hsum := Finset.sum_le_sum (s := divisors) fun d hd =>
    tail_normalized_remainder_le mass density X E base d (hmul d hd)
      (hdens d hd).1 (hdens d hd).2 hbase (hmod d hd)
  have hcard : (1 : ℝ) ≤ divisors.card := by
    exact_mod_cast Finset.card_pos.mpr (show divisors.Nonempty from ⟨1, hone⟩)
  have hE := (abs_nonneg _).trans hbase
  unfold tailSieveError
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  nlinarith [mul_nonneg hE (sub_nonneg.mpr hcard)]

/-- Apply this with the lower moduli d and all upper moduli q*d. Their
disjointness supplies the bound on the sum of their cardinalities. -/
theorem tail_total_error_le (mass density : ℕ → ℝ) (X E Q₀ D lowerCoefficient : ℝ)
    (upperCoefficient weight : ℕ → ℝ) (lower middle : Finset ℕ) (upper : ℕ → Finset ℕ)
    (hE : 0 ≤ E) (hweight : ∀ q ∈ middle, weight q ≤ 1)
    (hlower : tailSieveError mass density X lowerCoefficient 1 lower ≤ 4 * E * lower.card)
    (hupper : ∀ q ∈ middle, tailSieveError mass density X (upperCoefficient q) q (upper q) ≤
      4 * E * (upper q).card)
    (hcount : (lower.card : ℝ) + ∑ q ∈ middle, ((upper q).card : ℝ) ≤ Q₀ * D) :
    tailSieveError mass density X lowerCoefficient 1 lower +
      (∑ q ∈ middle, weight q * tailSieveError mass density X (upperCoefficient q) q (upper q))
      ≤ 4 * E * Q₀ * D := by
  have hsum : (∑ q ∈ middle,
      weight q * tailSieveError mass density X (upperCoefficient q) q (upper q))
      ≤ (4 * E) * ∑ q ∈ middle, ((upper q).card : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    exact (mul_le_of_le_one_left
      (tail_sieve_error_nonneg mass density X (upperCoefficient q) q (upper q))
      (hweight q hq)).trans (hupper q hq)
  calc
    _ ≤ 4 * E * lower.card + (4 * E) * ∑ q ∈ middle, ((upper q).card : ℝ) :=
      add_le_add hlower hsum
    _ = (4 * E) * ((lower.card : ℝ) + ∑ q ∈ middle, ((upper q).card : ℝ)) := by rw [mul_add]
    _ ≤ (4 * E) * (Q₀ * D) := mul_le_mul_of_nonneg_left hcount (by linarith)
    _ = _ := by ring

/-- The natural-number count is exactly the output of `sieve_moduli_count_le`.
For the paper one takes cap to be the natural floor of Q₀ D. -/
theorem tail_total_error_of_progressions (mass density : ℕ → ℝ) (X E Q₀ D : ℝ)
    (coefficient weight : ℕ → ℝ) (middle : Finset ℕ) (divisors : ℕ → Finset ℕ) (cap : ℕ)
    (hweight : ∀ q ∈ middle, weight q ≤ 1)
    (hone : ∀ b ∈ insert 1 middle, 1 ∈ divisors b)
    (hcoef : ∀ b ∈ insert 1 middle, |coefficient b| ≤ 2)
    (hbase : ∀ b ∈ insert 1 middle, |mass b - X * density b| ≤ E)
    (hmod : ∀ b ∈ insert 1 middle, ∀ d ∈ divisors b,
      |mass (b * d) - X * density (b * d)| ≤ E)
    (hdens : ∀ b ∈ insert 1 middle, ∀ d ∈ divisors b, 0 ≤ density d ∧ density d ≤ 1)
    (hmul : ∀ b ∈ insert 1 middle, ∀ d ∈ divisors b, density (b*d) = density b * density d)
    (hcount : (divisors 1).card + ∑ q ∈ middle, (divisors q).card ≤ cap)
    (hcap : (cap : ℝ) ≤ Q₀ * D) :
    tailSieveError mass density X (coefficient 1) 1 (divisors 1) +
      (∑ q ∈ middle, weight q * tailSieveError mass density X (coefficient q) q (divisors q))
      ≤ 4 * E * Q₀ * D := by
  have hfamily : ∀ b ∈ insert 1 middle,
      tailSieveError mass density X (coefficient b) b (divisors b) ≤
        4 * E * (divisors b).card := fun b hb =>
    tail_sieve_error_le mass density X E (coefficient b) b (divisors b)
      (hone b hb) (hcoef b hb) (hbase b hb) (hmod b hb) (hdens b hb) (hmul b hb)
  have hreal : ((divisors 1).card : ℝ) +
      ∑ q ∈ middle, ((divisors q).card : ℝ) ≤ (cap : ℝ) := by
    exact_mod_cast hcount
  exact tail_total_error_le mass density X E Q₀ D (coefficient 1) coefficient weight
    (divisors 1) middle divisors ((abs_nonneg _).trans (hbase 1 (Finset.mem_insert_self 1 middle)))
    hweight (hfamily 1 (Finset.mem_insert_self 1 middle))
    (fun q hq => hfamily q (Finset.mem_insert_of_mem hq)) (hreal.trans hcap)

/-- The actual lower moduli d divide the small-prime product P. In each upper
family the modulus q*d has a middle prime q not dividing P. Their separation
and their common size bound give the total cost 4 E Q₀ D. -/
theorem tail_total_error_of_prime_supports (mass density : ℕ → ℝ) (X E Q₀ D : ℝ)
    (coefficient weight : ℕ → ℝ) (middle : Finset ℕ) (divisors : ℕ → Finset ℕ)
    (P cap : ℕ) (hcap : (cap : ℝ) ≤ Q₀ * D)
    (hprime : ∀ q ∈ middle, Nat.Prime q) (hsep : ∀ q ∈ middle, ¬ q ∣ P)
    (hdiv : ∀ b ∈ insert 1 middle, ∀ d ∈ divisors b, d ∣ P)
    (hrange : ∀ b ∈ insert 1 middle, ∀ d ∈ divisors b, b*d ∈ Finset.Icc 1 cap)
    (hweight : ∀ q ∈ middle, weight q ≤ 1)
    (hone : ∀ b ∈ insert 1 middle, 1 ∈ divisors b)
    (hcoef : ∀ b ∈ insert 1 middle, |coefficient b| ≤ 2)
    (hbase : ∀ b ∈ insert 1 middle, |mass b - X * density b| ≤ E)
    (hmod : ∀ b ∈ insert 1 middle, ∀ d ∈ divisors b,
      |mass (b * d) - X * density (b * d)| ≤ E)
    (hdens : ∀ b ∈ insert 1 middle, ∀ d ∈ divisors b, 0 ≤ density d ∧ density d ≤ 1)
    (hmul : ∀ b ∈ insert 1 middle, ∀ d ∈ divisors b, density (b*d) = density b * density d) :
    tailSieveError mass density X (coefficient 1) 1 (divisors 1) +
      (∑ q ∈ middle, weight q * tailSieveError mass density X (coefficient q) q (divisors q))
      ≤ 4 * E * Q₀ * D := by
  apply tail_total_error_of_progressions mass density X E Q₀ D coefficient weight
    middle divisors cap hweight hone hcoef hbase hmod hdens hmul _ hcap
  exact sieve_moduli_count_le P cap middle (divisors 1) divisors hprime hsep
    (hdiv 1 (Finset.mem_insert_self 1 middle))
    (fun q hq => hdiv q (Finset.mem_insert_of_mem hq))
    (fun d hd => by simpa using hrange 1 (Finset.mem_insert_self 1 middle) d hd)
    (fun q hq => hrange q (Finset.mem_insert_of_mem hq))

/-- From the lower sieve for A and the upper sieves for A_q, subtract
the combined absolute error from the ideal main terms in the Richert expression. -/
theorem tail_weighted_sieve_lower (mass density : ℕ → ℝ)
    (X lowerCoefficient lowerSift budget : ℝ) (upperCoefficient upperSift weight : ℕ → ℝ)
    (lower middle : Finset ℕ) (upper : ℕ → Finset ℕ)
    (hweight : ∀ q ∈ middle, 0 ≤ weight q)
    (hlower : lowerCoefficient * mass 1 -
      (∑ d ∈ lower, |mass (1 * d) - density d * mass 1|) ≤ lowerSift)
    (hupper : ∀ q ∈ middle, upperSift q ≤ upperCoefficient q * mass q +
      ∑ d ∈ upper q, |mass (q * d) - density d * mass q|)
    (hbudget : tailSieveError mass density X lowerCoefficient 1 lower +
      (∑ q ∈ middle, weight q * tailSieveError mass density X (upperCoefficient q) q (upper q))
      ≤ budget) :
    lowerCoefficient * (X * density 1) -
      (∑ q ∈ middle, weight q * (upperCoefficient q * (X * density q))) - budget ≤
        lowerSift - ∑ q ∈ middle, weight q * upperSift q := by
  have hl : lowerCoefficient * (X * density 1) -
      tailSieveError mass density X lowerCoefficient 1 lower ≤ lowerSift := by
    unfold tailSieveError
    nlinarith only [hlower, neg_abs_le (lowerCoefficient * (mass 1 - X * density 1))]
  have hu : (∑ q ∈ middle, weight q * upperSift q) ≤
      ∑ q ∈ middle, (weight q * (upperCoefficient q * (X * density q)) +
        weight q * tailSieveError mass density X (upperCoefficient q) q (upper q)) := by
    apply Finset.sum_le_sum
    intro q hq
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hweight q hq)
    unfold tailSieveError
    nlinarith only [hupper q hq, le_abs_self (upperCoefficient q * (mass q - X * density q))]
  rw [Finset.sum_add_distrib] at hu
  linarith only [hl, hu, hbudget]

end OnePlusThree

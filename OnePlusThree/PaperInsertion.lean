import OnePlusThree.FiniteSifts

open scoped BigOperators

namespace OnePlusThree

/-- Sifting with the empty prime product leaves exactly the mass of the
completed sequence divisible by the prescribed modulus. -/
theorem completedSiftMass_one_eq_divisible (N d : ℕ) (support eligible : Finset ℕ)
    (g : ℕ → ℝ) :
    completedSiftMass N 1 d support eligible g = completedDivisibleMass N d support eligible g := by
  simp [completedSiftMass, completedDivisibleMass]

/-- Equation (3.1), in the notation of the sift used in both ranges, with
the multiplicative density of a squarefree modulus written as the inverse totient. -/
theorem paper_sift_one_progression {N d : ℕ} (y : ℝ) (hN : N ≠ 0)
    (hAP : PaperProgressionEstimate N) (hsq : Squarefree d) (ho : Odd d)
    (hle : (d : ℝ) ≤ Real.sqrt N) (hf : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ y) :
    |paperSiftMass N 1 d y - (N : ℝ) / 2 * (1 / (d.totient : ℝ))| ≤
      0.27 * Real.log N * Real.sqrt N := by
  rw [paperSiftMass, completedSiftMass_one_eq_divisible]
  simpa only [div_eq_mul_inv, one_mul] using
    paper_completed_divisible_error y hN hAP hsq ho hle hf

private theorem paper_insertion_probability_le_one {N p : ℕ} {y : ℝ}
    (hp : p ∈ paperInsertionPrimes N y) : (((p-1 : ℕ) : ℝ))⁻¹ ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact_mod_cast Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.one_lt

/-- Every sift of the paper's completed sequence has nonnegative mass. -/
theorem paperSiftMass_nonneg (N P d : ℕ) (y : ℝ) : 0 ≤ paperSiftMass N P d y := by
  unfold paperSiftMass completedSiftMass
  apply Finset.sum_nonneg
  intro pair hpair
  obtain ⟨ht, hchosen⟩ := Finset.mem_product.mp hpair
  split
  · exact mul_nonneg (Finset.mem_filter.mp ht).2.le
      (insertionWeight_nonneg (Finset.mem_powerset.mp hchosen) _
        (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg _))
        (fun _ h => paper_insertion_probability_le_one h))
  · exact le_rfl

/-- Replacing the sifting divisor by a multiple can only lower the weighted mass. -/
theorem paperSiftMass_antitone_dvd (N d : ℕ) (y : ℝ) {P₁ P₂ : ℕ} (hP : P₁ ∣ P₂) :
    paperSiftMass N P₂ d y ≤ paperSiftMass N P₁ d y :=
  completedSiftMass_antitone_dvd hP _ _ _ (fun _ ht => (Finset.mem_filter.mp ht).2.le)
    (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) (fun _ h => paper_insertion_probability_le_one h)

end OnePlusThree

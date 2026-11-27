import OnePlusThree.R3SieveFamilies
import OnePlusThree.PaperInsertion
import OnePlusThree.FiniteBinInputs

open scoped BigOperators
namespace OnePlusThree

noncomputable def r3OutcomeMass (N : ℕ) (y : ℝ) (a : ℕ × Finset ℕ) : ℝ :=
  triangularPrimeWeight N a.1 * insertionWeight (paperInsertionPrimes N y) a.2 finiteBinDensity

private def r3OutcomeValue (N : ℕ) (a : ℕ × Finset ℕ) := insertedComplement N a.1 a.2
private noncomputable def r3OutcomeSupport (N : ℕ) (y : ℝ) :=
  paperPositiveSupport N ×ˢ (paperInsertionPrimes N y).powerset

private noncomputable def r3Restricted (N b : ℕ) (y : ℝ) (a : ℕ × Finset ℕ) : ℝ :=
  if b ∣ r3OutcomeValue N a then r3OutcomeMass N y a else 0

private theorem r3Restricted_nonneg {N b : ℕ} {y : ℝ} {a : ℕ × Finset ℕ}
    (ha : a ∈ r3OutcomeSupport N y) : 0 ≤ r3Restricted N b y a := by
  obtain ⟨ht,hs⟩ := Finset.mem_product.mp ha
  unfold r3Restricted
  split
  · apply mul_nonneg (Finset.mem_filter.mp ht).2.le
    apply insertionWeight_nonneg (Finset.mem_powerset.mp hs) _
      (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    intro p h
    apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).1.one_lt
  · exact le_rfl

noncomputable def r3WeightedFamily (N b : ℕ) (y : ℝ) (f : List (List ℕ)) : ℝ :=
  ∑ a ∈ r3OutcomeSupport N y, r3Restricted N b y a * r3Value (rosserDivides (r3OutcomeValue N a)) f

private theorem r3Weighted_sift (N b P : ℕ) (y : ℝ) :
    ∑ a ∈ r3OutcomeSupport N y, r3Restricted N b y a *
      (if P.Coprime (r3OutcomeValue N a) then 1 else 0) = paperSiftMass N P b y := by
  unfold paperSiftMass completedSiftMass r3OutcomeSupport
  apply Finset.sum_congr rfl
  intro a _
  change r3Restricted N b y a * (if P.Coprime (r3OutcomeValue N a) then 1 else 0) =
    if P.Coprime (r3OutcomeValue N a) ∧ b ∣ r3OutcomeValue N a then r3OutcomeMass N y a else 0
  by_cases h : P.Coprime (r3OutcomeValue N a) <;> by_cases h' : b ∣ r3OutcomeValue N a <;>
    simp [r3Restricted, h, h']

theorem r3WeightedFamily_expand (N b : ℕ) (y : ℝ) (f : List (List ℕ))
    (hn : ∀ s ∈ f, s.Nodup) (hp : ∀ s ∈ f, ∀ p ∈ s, Nat.Prime p)
    (hc : ∀ s ∈ f, b.Coprime s.prod) :
    r3WeightedFamily N b y f =
      (f.map (fun s => (-1:ℝ)^s.length * paperSiftMass N 1 (b*s.prod) y)).sum := by
  induction f with
  | nil => simp [r3WeightedFamily, r3Value]
  | cons s f ih =>
    have ht := ih (fun z hz => hn z (List.mem_cons_of_mem _ hz))
      (fun z hz => hp z (List.mem_cons_of_mem _ hz)) (fun z hz => hc z (List.mem_cons_of_mem _ hz))
    have hs : s ∈ s::f := by simp
    change (∑ a ∈ r3OutcomeSupport N y, r3Restricted N b y a *
      (r3Term (rosserDivides (r3OutcomeValue N a)) s +
      r3Value (rosserDivides (r3OutcomeValue N a)) f)) = _
    simp only [mul_add, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    change _ + r3WeightedFamily N b y f = _
    rw [ht]; congr 1
    rw [← r3Weighted_sift, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have eqv : b*s.prod ∣ r3OutcomeValue N a ↔ b ∣ r3OutcomeValue N a ∧ s.prod ∣ r3OutcomeValue N a :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun h => (hc s hs).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    rw [r3Term, rosserDivides_prod _ s (hn s hs) (hp s hs)]
    by_cases h : b ∣ r3OutcomeValue N a <;> by_cases h' : s.prod ∣ r3OutcomeValue N a <;>
      simp [r3Restricted, rosserDivides, eqv, h, h', mul_comm]

private theorem r3sum_error (f : List (List ℕ)) (g : ℕ → ℝ) (A : List ℕ → ℝ)
    (X E : ℝ) (he : ∀ s ∈ f, |A s-X*(s.map g).prod| ≤ E) :
    |(f.map (fun s => (-1:ℝ)^s.length*A s)).sum-X*r3Value g f| ≤ E*f.length := by
  induction f with
  | nil => simp [r3Value]
  | cons s f ih =>
    have ht := ih (fun z hz => he z (List.mem_cons_of_mem _ hz))
    have hs : |(-1:ℝ)^s.length*(A s-X*(s.map g).prod)| ≤ E := by simpa [abs_mul] using he s (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    change |_ + _ - X * (r3Term g s + r3Value g f)| ≤ _
    calc
      _ = |(-1:ℝ)^s.length*(A s-X*(s.map g).prod) +
          ((f.map (fun z => (-1:ℝ)^z.length*A z)).sum-X*r3Value g f)| := by
          congr 1; unfold r3Term; ring
      _ ≤ _ := (abs_add_le ..).trans (by linarith [add_le_add hs ht])

/-- The two signed sieve values on the actual sequence bracket its coprime mass. -/
theorem r3_sift_bracket (N b : ℕ) (y : ℝ) (small : List ℕ) (bs : List (List ℕ × ℕ))
    (hb : ∀ z ∈ bs, z.1.Nodup) (hp : ∀ p ∈ r3PrimeList small bs, Nat.Prime p) :
    r3WeightedFamily N b y (r3LowerFamily small bs) ≤
      paperSiftMass N (r3PrimeList small bs).prod b y ∧
    paperSiftMass N (r3PrimeList small bs).prod b y ≤ r3WeightedFamily N b y (r3UpperFamily small bs) := by
  rw [← r3Weighted_sift]
  have h (a : ℕ × Finset ℕ) := r3Families_sandwich small bs (rosserDivides (r3OutcomeValue N a)) hb
    (fun q _ => by unfold rosserDivides; split <;> norm_num)
  simp_rw [rosserVolume_divides _ _ hp] at h
  constructor
  · exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a).1 (r3Restricted_nonneg ha)
  · exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a).2 (r3Restricted_nonneg ha)

/-- All coefficients in the explicit expansion have absolute value one. -/
theorem r3_weighted_error (N b : ℕ) (y : ℝ) (f : List (List ℕ)) (g : ℕ → ℝ)
    (X E : ℝ) (hn : ∀ s ∈ f, s.Nodup) (hp : ∀ s ∈ f, ∀ p ∈ s, Nat.Prime p)
    (hc : ∀ s ∈ f, b.Coprime s.prod)
    (hAP : ∀ s ∈ f, |paperSiftMass N 1 (b*s.prod) y-X*(s.map g).prod| ≤ E) :
    |r3WeightedFamily N b y f - X*r3Value g f| ≤ E * f.length := by
  rw [r3WeightedFamily_expand _ _ _ _ hn hp hc]
  exact r3sum_error _ _ _ _ _ hAP

end OnePlusThree

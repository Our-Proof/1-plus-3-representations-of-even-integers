import OnePlusThree.Recursion
import OnePlusThree.Moduli
import OnePlusThree.Insertion
import OnePlusThree.Expectation
import OnePlusThree.WeightedAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace OnePlusThree

/-- Divisibility mass of the actual artificially completed sequence. -/
noncomputable def completedDivisibleMass (N d : ℕ) (support eligible : Finset ℕ)
    (g : ℕ → ℝ) : ℝ :=
  ∑ pair ∈ support ×ˢ eligible.powerset,
    if d ∣ insertedComplement N pair.1 pair.2 then
      triangularPrimeWeight N pair.1 * insertionWeight eligible pair.2 g else 0

theorem completedDivisibleMass_eq (N d : ℕ) (support eligible : Finset ℕ)
    (g : ℕ → ℝ) :
    completedDivisibleMass N d support eligible g =
      ∑ t ∈ support, triangularPrimeWeight N t * ∑ chosen ∈ eligible.powerset,
        if d ∣ (N-t) * ∏ p ∈ chosen, p then insertionWeight eligible chosen g else 0 := by
  unfold completedDivisibleMass
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro chosen _
  by_cases hd : d ∣ (N-t) * ∏ p ∈ chosen, p <;> simp [insertedComplement, hd]

/-- Equation (3.1) for the named divisibility mass of the completed sequence. -/
theorem completedDivisibleMass_error {N d : ℕ} (hd : Squarefree d) (hN : N ≠ 0)
    (support eligible : Finset ℕ) (X E : ℝ) (helig : eligible ⊆ N.primeFactors)
    (hreq : (d.gcd N).primeFactors ⊆ eligible) (ht : ∀ t ∈ support, t < N)
    (hcop : ∀ t ∈ support, (N-t).Coprime N)
    (herr : |(∑ t ∈ support, if d / d.gcd N ∣ N-t then triangularPrimeWeight N t else 0) -
      X / ((d / d.gcd N).totient : ℝ)| ≤ E) :
    |completedDivisibleMass N d support eligible (fun p => (((p-1 : ℕ) : ℝ))⁻¹) -
      X / (d.totient : ℝ)| ≤ E := by
  rw [completedDivisibleMass_eq]
  exact completed_progression hd hN eligible support (triangularPrimeWeight N) (fun t => N-t)
    X E helig hreq (fun t h => Nat.sub_ne_zero_of_lt (ht t h)) hcop herr

private theorem rosser_coefficient_abs_le_one (cost : ℕ → ℕ) (upper : Bool)
    (k : ℕ) (s : List ℕ) : |(rosserCoefficient cost upper k s : ℝ)| ≤ 1 := by
  induction s generalizing upper k with
  | nil => simp [rosserCoefficient]
  | cons p ps ih =>
    by_cases h : upper = true ∧ k ≤ 3 * cost p
    · simp [rosserCoefficient, h]
    · simpa [rosserCoefficient, h] using ih (!upper) (k - cost p)

private theorem signed_selections_error (cost : ℕ → ℕ) (upper : Bool) (k : ℕ)
    (density : ℕ → ℝ) (mass : List ℕ → ℝ) (X E : ℝ) (ss : List (List ℕ))
    (h : ∀ s ∈ ss, rosserCoefficient cost upper k s ≠ 0 →
      |mass s - X * (s.map density).prod| ≤ E) :
    |(ss.map (fun s => (rosserCoefficient cost upper k s : ℝ) * mass s)).sum -
      X * (ss.map (rosserTerm cost density upper k)).sum| ≤
      E * ((ss.map (rosserSupportTerm cost upper k)).sum : ℕ) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have htail := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hone : |(rosserCoefficient cost upper k s : ℝ) *
        (mass s - X * (s.map density).prod)| ≤ E * rosserSupportTerm cost upper k s := by
      by_cases hz : rosserCoefficient cost upper k s = 0
      · simp [hz, rosserSupportTerm]
      · rw [abs_mul]
        simpa [rosserSupportTerm, hz] using mul_le_mul (rosser_coefficient_abs_le_one cost upper k s)
          (h s (by simp) hz) (abs_nonneg _) zero_le_one
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    unfold rosserTerm at *
    calc
      _ = |(rosserCoefficient cost upper k s : ℝ) * (mass s - X * (s.map density).prod) +
          ((ss.map (fun z => (rosserCoefficient cost upper k z : ℝ) * mass z)).sum -
          X * (ss.map (fun z => (rosserCoefficient cost upper k z : ℝ) *
            (z.map density).prod)).sum)| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add hone htail)

/-- Derive either signed sift from the progression errors on its retained
moduli. The restriction b=1 supplies the lower sift; b=q supplies each upper sift. -/
theorem completed_sift_estimate (N b : ℕ) (support eligible : Finset ℕ)
    (g density : ℕ → ℝ) (cost : ℕ → ℕ) (upper : Bool) (k : ℕ) (ps : List ℕ)
    (X E : ℝ) (hN : ∀ t ∈ support, t < N) (h0 : ∀ p ∈ eligible, 0 ≤ g p)
    (h1 : ∀ p ∈ eligible, g p ≤ 1) (hn : ps.Nodup) (hp : ∀ p ∈ ps, Nat.Prime p)
    (hc : ∀ s ∈ rosserSubsets ps, b.Coprime s.prod)
    (hprogress : ∀ s ∈ rosserSubsets ps, rosserCoefficient cost upper k s ≠ 0 →
      |completedDivisibleMass N (b*s.prod) support eligible g -
        X * (s.map density).prod| ≤ E) :
    if upper then completedSiftMass N ps.prod b support eligible g ≤
      X * rosserMain cost density true k ps + E * rosserSupportCount cost true k ps
    else X * rosserMain cost density false k ps - E * rosserSupportCount cost false k ps ≤
      completedSiftMass N ps.prod b support eligible g := by
  classical
  let value : ℕ × Finset ℕ → ℕ := fun a => insertedComplement N a.1 a.2
  let restricted : ℕ × Finset ℕ → ℝ := fun a => if b ∣ value a then
    triangularPrimeWeight N a.1 * insertionWeight eligible a.2 g else 0
  have hpos : ∀ a ∈ support ×ˢ eligible.powerset, 0 ≤ restricted a := by
    intro a ha
    obtain ⟨ht, hs⟩ := Finset.mem_product.mp ha
    dsimp [restricted]
    split
    · exact mul_nonneg (triangularPrimeWeight_nonneg (hN _ ht))
        (insertionWeight_nonneg (Finset.mem_powerset.mp hs) _ h0 h1)
    · exact le_rfl
  have heq : (∑ a ∈ support ×ˢ eligible.powerset, restricted a *
      (if ps.prod.Coprime (value a) then 1 else 0)) =
      completedSiftMass N ps.prod b support eligible g := by
    unfold completedSiftMass
    apply Finset.sum_congr rfl
    intro a _
    change restricted a * (if ps.prod.Coprime (value a) then 1 else 0) =
      if ps.prod.Coprime (value a) ∧ b ∣ value a then _ else _
    by_cases h : b ∣ value a <;> by_cases h' : ps.prod.Coprime (value a) <;>
      simp [restricted, h, h']
  have hexp := rosser_weighted_moduli (support ×ˢ eligible.powerset) restricted value
    cost upper k ps hn hp
  have hmod (s : List ℕ) (hs : s ∈ rosserSubsets ps) :
      (∑ a ∈ support ×ˢ eligible.powerset, restricted a * rosserDivides (value a) s.prod) =
      completedDivisibleMass N (b*s.prod) support eligible g := by
    unfold completedDivisibleMass
    apply Finset.sum_congr rfl
    intro a _
    have eqv : b * s.prod ∣ value a ↔ b ∣ value a ∧ s.prod ∣ value a :=
      ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun h => (hc s hs).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    change restricted a * rosserDivides (value a) s.prod =
      if b * s.prod ∣ value a then _ else _
    by_cases hb : b ∣ value a <;> by_cases hd : s.prod ∣ value a <;>
      simp [restricted, rosserDivides, eqv, hb, hd]
  have hrewrite : (∑ a ∈ support ×ˢ eligible.powerset, restricted a *
      rosserMain cost (rosserDivides (value a)) upper k ps) =
      ((rosserSubsets ps).map (fun s => (rosserCoefficient cost upper k s : ℝ) *
        completedDivisibleMass N (b*s.prod) support eligible g)).sum := by
    rw [hexp]
    apply congrArg List.sum
    apply List.map_congr_left
    intro s hs
    rw [hmod s hs]
  have herr := signed_selections_error cost upper k density
    (fun s => completedDivisibleMass N (b*s.prod) support eligible g) X E (rosserSubsets ps) hprogress
  rw [← hrewrite, ← rosserMain_eq_sum] at herr
  change |_ - _| ≤ E * rosserSupportCount cost upper k ps at herr
  have hbr := rosser_weighted_bounds (support ×ˢ eligible.powerset) restricted value hpos cost k ps hp
  rw [heq] at hbr
  simp_rw [← rosserMain_eq_sum] at hbr
  cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    obtain ⟨hl, hu⟩ := abs_le.mp herr <;> obtain ⟨ha, hb⟩ := hbr <;> linarith

/-- The multiplicative Rosser main term on a selected prime list has exactly the
totient density of that list's squarefree product. -/
theorem rosser_selected_density (s : List ℕ) (hn : s.Nodup) (hp : ∀ p ∈ s, Nat.Prime p) :
    Squarefree s.prod ∧ (s.map (fun p => (((p-1 : ℕ) : ℝ))⁻¹)).prod =
      (s.prod.totient : ℝ)⁻¹ := by
  induction s with
  | nil => simp
  | cons p ps ih =>
    have h := hp p (by simp)
    have htail : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (by simp [hq])
    obtain ⟨hnot, hnodup⟩ := List.nodup_cons.mp hn
    have hc : p.Coprime ps.prod := Nat.coprime_list_prod_right_iff.mpr (fun q hq =>
      (Nat.coprime_primes h (htail q hq)).mpr (by intro he; exact hnot (he ▸ hq)))
    obtain ⟨hsq, hprod⟩ := ih hnodup htail
    constructor
    · exact (Nat.squarefree_mul hc).mpr ⟨h.prime.squarefree, hsq⟩
    · simp only [List.map_cons, List.prod_cons, hprod, Nat.totient_mul hc,
        Nat.totient_prime h, Nat.cast_mul, mul_inv_rev]
      ring

/-- The finite lower/upper Rosser bounds for the actual arithmetic density (3.1),
from the input progression bound at the coprime quotient of each retained modulus.
The scale is X when b=1 and X/(q-1) when b is a prime q. -/
theorem completed_sift_from_progressions (N b : ℕ) (support eligible : Finset ℕ)
    (cost : ℕ → ℕ) (upper : Bool) (k : ℕ) (ps : List ℕ) (X E : ℝ)
    (hN : N ≠ 0) (ht : ∀ t ∈ support, t < N)
    (htcop : ∀ t ∈ support, (N-t).Coprime N)
    (helig : eligible ⊆ N.primeFactors) (hb : Squarefree b) (hn : ps.Nodup)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hcop : ∀ p ∈ ps, b.Coprime p)
    (hreq : ∀ s ∈ rosserSubsets ps, rosserCoefficient cost upper k s ≠ 0 →
      ((b*s.prod).gcd N).primeFactors ⊆ eligible)
    (hprogress : ∀ s ∈ rosserSubsets ps, rosserCoefficient cost upper k s ≠ 0 →
      |(∑ t ∈ support, if (b*s.prod) / ((b*s.prod).gcd N) ∣ N-t then
        triangularPrimeWeight N t else 0) -
        X / (((b*s.prod) / ((b*s.prod).gcd N)).totient : ℝ)| ≤ E) :
    let density : ℕ → ℝ := fun p => (((p-1 : ℕ) : ℝ))⁻¹
    if upper then completedSiftMass N ps.prod b support eligible density ≤
      X / (b.totient : ℝ) * rosserMain cost density true k ps + E * rosserSupportCount cost true k ps
    else X / (b.totient : ℝ) * rosserMain cost density false k ps - E * rosserSupportCount cost false k ps ≤
      completedSiftMass N ps.prod b support eligible density := by
  dsimp only
  have hsub {s} (hs : s ∈ rosserSubsets ps) : List.Sublist s ps := by
    rwa [rosserSubsets_eq_sublists, List.mem_sublists'] at hs
  have hc : ∀ s ∈ rosserSubsets ps, b.Coprime s.prod := fun s hs =>
    Nat.coprime_list_prod_right_iff.mpr fun p h => hcop p ((hsub hs).subset h)
  have hone : ∀ p ∈ eligible, (((p-1 : ℕ) : ℝ))⁻¹ ≤ 1 := by
    intro p hp
    apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp (helig hp)).1.one_lt
  apply completed_sift_estimate _ _ _ _ _ _ _ _ _ _ _ _ ht
    (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hone hn hp hc
  · intro s hs hkeep
    have hs' := hsub hs
    obtain ⟨hsq, hden⟩ := rosser_selected_density s (List.Nodup.sublist hs' hn)
      (fun p h => hp p (hs'.subset h))
    have hd := (Nat.squarefree_mul (hc s hs)).mpr ⟨hb, hsq⟩
    have bound := completedDivisibleMass_error hd hN support eligible X E helig
      (hreq s hs hkeep) ht htcop (hprogress s hs hkeep)
    rw [hden]
    have main : X / (b.totient : ℝ) * (s.prod.totient : ℝ)⁻¹ =
        X / ((b * s.prod).totient : ℝ) := by
      rw [Nat.totient_mul (hc s hs), Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rwa [main]

/-- Specialize (3.1) to the actual support and the actual eligible primes of the
paper, using Lemma 2 at the quotient coprime to N. -/
theorem paper_completed_divisible_error {N d : ℕ} (y : ℝ) (hN : N ≠ 0)
    (hAP : PaperProgressionEstimate N) (hsq : Squarefree d) (ho : Odd d)
    (hle : (d : ℝ) ≤ Real.sqrt N) (hf : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ y) :
    |completedDivisibleMass N d (paperPositiveSupport N) (paperInsertionPrimes N y)
      (fun p => (((p-1 : ℕ) : ℝ))⁻¹) - (N : ℝ)/2/(d.totient : ℝ)| ≤
      0.27 * Real.log N * Real.sqrt N := by
  have ht {t : ℕ} (h : t ∈ paperPositiveSupport N) : t < N :=
    (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2
  refine completedDivisibleMass_error hsq hN _ _ _ _
    (fun p h => (Finset.mem_filter.mp h).1) ?_ (fun _ h => ht h) ?_ ?_
  · intro p h
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
    have hpd := dvd_trans hd (Nat.gcd_dvd_left d N)
    have hpN := dvd_trans hd (Nat.gcd_dvd_right d N)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, hN⟩,
      ho.of_dvd_nat hpd, hf _ (Nat.mem_primeFactors.mpr ⟨hp, hpd, hsq.ne_zero⟩)⟩
  · intro t h
    have hc : t.Coprime N := by
      by_contra hnot
      have hpos := (Finset.mem_filter.mp h).2
      simp [triangularPrimeWeight, hnot] at hpos
    have h₁ := (Nat.coprime_sub_self_left (ht h).le).mpr hc.symm
    have h₂ : (N-t).Coprime ((N-t) + t) := by simpa using h₁
    simpa [Nat.sub_add_cancel (ht h).le] using h₂
  · rw [← Finset.sum_filter, progression_positive_support]
    have hd := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d N)
    have hbound : ((d / d.gcd N : ℕ) : ℝ) ≤ Real.sqrt N :=
      (by exact_mod_cast Nat.div_le_self d (d.gcd N) : ((d / d.gcd N : ℕ) : ℝ) ≤ d).trans hle
    have := hAP _ (ho.of_dvd_nat hd) hbound (Nat.coprime_div_gcd_of_squarefree hsq hN)
    simpa only [div_div] using this

/-- The two finite Rosser sifts of the paper, derived from Lemma 2. Only the
size of each retained modulus is required from the integer-capacity construction. -/
theorem paper_sift_from_progressions (N b : ℕ) (y : ℝ) (cost : ℕ → ℕ)
    (upper : Bool) (k : ℕ) (ps : List ℕ) (hN : N ≠ 0) (hAP : PaperProgressionEstimate N)
    (hb : b = 1 ∨ (Nat.Prime b ∧ Odd b ∧ (b : ℝ) ≤ y)) (hn : ps.Nodup)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ Odd p ∧ (p : ℝ) ≤ y) (hcop : ∀ p ∈ ps, b.Coprime p)
    (hsize : ∀ s ∈ rosserSubsets ps, rosserCoefficient cost upper k s ≠ 0 →
      ((b*s.prod : ℕ) : ℝ) ≤ Real.sqrt N) :
    let density : ℕ → ℝ := fun p => (((p-1 : ℕ) : ℝ))⁻¹
    let E := 0.27 * Real.log N * Real.sqrt N
    if upper then paperSiftMass N ps.prod b y ≤
      (N : ℝ)/2/(b.totient : ℝ) * rosserMain cost density true k ps + E * rosserSupportCount cost true k ps
    else (N : ℝ)/2/(b.totient : ℝ) * rosserMain cost density false k ps - E * rosserSupportCount cost false k ps ≤
      paperSiftMass N ps.prod b y := by
  dsimp only
  have hsub {s} (hs : s ∈ rosserSubsets ps) : List.Sublist s ps := by
    rwa [rosserSubsets_eq_sublists, List.mem_sublists'] at hs
  have hc : ∀ s ∈ rosserSubsets ps, b.Coprime s.prod := fun s hs =>
    Nat.coprime_list_prod_right_iff.mpr fun p h => hcop p ((hsub hs).subset h)
  have hone : ∀ p ∈ paperInsertionPrimes N y, (((p-1 : ℕ) : ℝ))⁻¹ ≤ 1 := by
    intro p h
    apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).1.one_lt
  unfold paperSiftMass
  apply completed_sift_estimate _ _ _ _ _ _ _ _ _ _ _ _
    (fun t h => (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2)
    (fun p _ => inv_nonneg.mpr (Nat.cast_nonneg _)) hone hn (fun p h => (hp p h).1) hc
  intro s hs hkeep
  have hs' := hsub hs
  have hprime : ∀ p ∈ s, Nat.Prime p := fun p h => (hp p (hs'.subset h)).1
  obtain ⟨hsq, hdensity⟩ := rosser_selected_density s (List.Nodup.sublist hs' hn) hprime
  have hbsq : Squarefree b := hb.elim (fun h => by simp [h]) (fun h => h.1.prime.squarefree)
  have hbo : Odd b := hb.elim (fun h => by simp [h]) (fun h => h.2.1)
  have hso : ∀ l : List ℕ, (∀ p ∈ l, Odd p) → Odd l.prod := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro h
      exact (h p (by simp)).mul (ih (fun q hq => h q (by simp [hq])))
  have hbound := paper_completed_divisible_error y hN hAP ((Nat.squarefree_mul (hc s hs)).mpr ⟨hbsq,hsq⟩)
    (hbo.mul (hso s (fun p h => (hp p (hs'.subset h)).2.1))) (hsize s hs hkeep)
  have hfactor : ∀ p ∈ (b*s.prod).primeFactors, (p : ℝ) ≤ y := by
    intro p h
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp h
    rcases hpr.dvd_mul.mp hd with hd | hd
    · rcases hb with h | h
      · exact False.elim (hpr.not_dvd_one (h ▸ hd))
      · have he := (Nat.prime_dvd_prime_iff_eq hpr h.1).mp hd
        exact he ▸ h.2.2
    · exact (hp p (hs'.subset (mem_list_primes_of_dvd_prod hpr.prime (fun q hq => (hprime q hq).prime) hd))).2.2
  rw [hdensity]
  have main : (N : ℝ)/2/(b.totient : ℝ) * (s.prod.totient : ℝ)⁻¹ =
      (N : ℝ)/2/((b*s.prod).totient : ℝ) := by
    rw [Nat.totient_mul (hc s hs), Nat.cast_mul]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [main]
  exact hbound hfactor

end OnePlusThree

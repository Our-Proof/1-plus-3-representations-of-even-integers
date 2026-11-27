import OnePlusThree.FinitePrimeLists
import OnePlusThree.PrimeBins
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace OnePlusThree

/-- The θ estimate at the logarithmic cutoffs used by the finite certificate. -/
def FiniteBinThetaEstimate : Prop := ∀ t : ℝ, 18 ≤ t →
  |(∑ p ∈ primesThroughReal (Real.exp t), Real.log p) - Real.exp t| ≤
    t^2 * Real.exp (t/2) / 25

/-- The prime-count input follows from the θ estimate of §4.3 in its
original variable x ≥ 2657. -/
theorem finite_bin_theta_of_lee_nosal (theta : ∀ x : ℝ, 2657 ≤ x →
    |(∑ p ∈ primesThroughReal x, Real.log p) - x| ≤ Real.sqrt x * (Real.log x)^2 / 25) :
    FiniteBinThetaEstimate := by
  intro t ht
  have h4 : 4 ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  have hbig := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) h4 6
  rw [← Real.exp_nat_mul] at hbig
  norm_num at hbig
  have h2657 : 2657 ≤ Real.exp t := by linarith [Real.exp_le_exp.mpr ht]
  have h := theta (Real.exp t) h2657
  simpa only [Real.log_exp, ← Real.exp_half, mul_comm] using h

/-- The program evaluates the reciprocal correction using exp(-t). -/
theorem finite_bin_correction_eq {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) / (1 - Real.exp (-t)) = 1 / (Real.exp t - 1) := by
  rw [Real.exp_neg]
  have h := Real.one_lt_exp_iff.mpr ht
  field_simp [ne_of_gt h, sub_ne_zero.mpr (ne_of_gt h), (Real.exp_pos t).ne']

noncomputable abbrev finiteBinDensity (q : ℕ) : ℝ := ((q - 1 : ℕ) : ℝ)⁻¹

/-- This is the range covered by the prime enumeration in finite.py. -/
noncomputable def finiteBinEnumerated (s : Finset ℕ) : Finset ℕ :=
  s.filter (fun q => q ≤ ⌊Real.exp 18⌋₊)

noncomputable def finiteBinAnalytic (s : Finset ℕ) : Finset ℕ :=
  s.filter (fun q => ¬ q ≤ ⌊Real.exp 18⌋₊)

noncomputable def finiteBinHighMass (u v : ℝ) : ℝ :=
  if 18 < v then Real.log (v / max u 18) + primeBinRho (max u 18) + primeBinRho v +
    1 / (Real.exp (max u 18) - 1) else 0

noncomputable def finiteBinHighMax (u v : ℝ) : ℝ :=
  if 18 < v then 1 / (Real.exp (max u 18) - 1) else 0

noncomputable def finiteBinHighCount (u v : ℝ) : ℕ :=
  if 18 < v then ⌊(Real.exp v - Real.exp (max u 18) +
    (v^2 * Real.exp (v/2) + (max u 18)^2 * Real.exp ((max u 18)/2))/25) / max u 18⌋₊ else 0

theorem finite_cost_fiber_subset (p : FiniteGridParameters) {j : ℕ}
    (hh : 0 < p.h) (hj : 0 < j) (s : Finset ℕ) (hprimes : ∀ q ∈ s, q.Prime) :
    s.filter (fun q => p.cost q = j) ⊆ primeBinIoc (((j:ℝ)-1)*p.h) (j*p.h) := by
  intro q hq
  obtain ⟨hq, hc⟩ := Finset.mem_filter.mp hq
  exact mem_primeBinIoc.mpr ⟨hprimes _ hq, (p.cost_eq_iff hh (hprimes _ hq).pos hj).mp hc⟩

theorem finiteBinDensity_eq {q : ℕ} (hq : q.Prime) :
    finiteBinDensity q = 1 / ((q:ℝ)-1) := by
  simp only [finiteBinDensity, Nat.cast_sub hq.one_le, Nat.cast_one, one_div]

/-- The analytic part of an actual cost fiber uses the open lower endpoint
max(u,18), including when the original cell crosses log p = 18. -/
theorem finite_bin_analytic_subset {s : Finset ℕ} {u v : ℝ} (hs : s ⊆ primeBinIoc u v) :
    finiteBinAnalytic s ⊆ primeBinIoc (max u 18) v := by
  intro q hq
  obtain ⟨hq, hcut⟩ := Finset.mem_filter.mp hq
  obtain ⟨hprime, hu, hv⟩ := mem_primeBinIoc.mp (hs hq)
  have h18 : Real.exp 18 < (q:ℝ) := lt_of_not_ge (fun h => hcut (Nat.le_floor h))
  apply mem_primeBinIoc.mpr
  refine ⟨hprime, ?_, hv⟩
  rcases le_total u 18 with h | h
  · simpa only [max_eq_right h] using h18
  · simpa only [max_eq_left h] using hu

theorem finite_bin_parts (s : Finset ℕ) :
    Disjoint (finiteBinEnumerated s) (finiteBinAnalytic s) ∧
    finiteBinEnumerated s ∪ finiteBinAnalytic s = s := by
  constructor
  · exact Finset.disjoint_left.mpr fun _ hlow hhigh =>
      (Finset.mem_filter.mp hhigh).2 (Finset.mem_filter.mp hlow).2
  · ext q
    simp only [finiteBinEnumerated, finiteBinAnalytic, Finset.mem_union, Finset.mem_filter]
    tauto

/-- Analytic part of the right-closed cell. The three conclusions control
the same set, including the empty case when the upper endpoint is at most 18. -/
theorem finite_bin_high_inputs {s : Finset ℕ} {M u v : ℝ}
    (lee : LeeNosalReciprocal M) (theta : FiniteBinThetaEstimate)
    (huv : u ≤ v) (hs : s ⊆ primeBinIoc u v) :
    (∑ q ∈ finiteBinAnalytic s, finiteBinDensity q) ≤ finiteBinHighMass u v ∧
    (∀ q ∈ finiteBinAnalytic s, finiteBinDensity q ≤ finiteBinHighMax u v) ∧
    (finiteBinAnalytic s).card ≤ finiteBinHighCount u v := by
  have hsub := finite_bin_analytic_subset hs
  by_cases h : 18 < v
  · have hstart : 18 ≤ max u 18 := le_max_right _ _
    have hpos : 0 < max u 18 := by linarith
    have hrange : max u 18 ≤ v := max_le huv h.le
    simp only [finiteBinHighMass, finiteBinHighMax, finiteBinHighCount, if_pos h]
    constructor
    · calc
        _ = ∑ q ∈ finiteBinAnalytic s, 1/((q:ℝ)-1) := Finset.sum_congr rfl
          (fun q hq => finiteBinDensity_eq (mem_primeBinIoc.mp (hsub hq)).1)
        _ ≤ ∑ q ∈ primeBinIoc (max u 18) v, 1/((q:ℝ)-1) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro q hq _
          apply one_div_nonneg.mpr
          exact sub_nonneg.mpr (by exact_mod_cast (mem_primeBinIoc.mp hq).1.one_le)
        _ ≤ _ := (finite_prime_bin_mass lee hstart hrange).2
    constructor
    · intro q hq
      rw [finiteBinDensity_eq (mem_primeBinIoc.mp (hsub hq)).1]
      exact finite_prime_bin_max_weight hpos (hsub hq)
    · apply Nat.le_floor
      exact (by exact_mod_cast Finset.card_le_card hsub :
        ((finiteBinAnalytic s).card : ℝ) ≤ (primeBinIoc (max u 18) v).card).trans
        (finite_prime_bin_count hpos hrange (theta _ hstart) (theta _ h.le))
  · have hz : finiteBinAnalytic s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hq' := mem_primeBinIoc.mp (hsub hq)
      exact (not_lt_of_ge (Real.exp_le_exp.mpr ((le_of_not_gt h).trans (le_max_right _ _))))
        (hq'.2.1.trans_le hq'.2.2)
    simp [hz, finiteBinHighMass, finiteBinHighMax, finiteBinHighCount, h]

/-- Apply to the full middle-prime cost fiber for mass and count, or to
its filter 8192 < q for the moment and survival estimates. The three
enumeration inputs concern only integers at most floor(exp 18). -/
theorem finite_cost_bin_enclosures {s : Finset ℕ} {M u v mass maximum : ℝ} {count : ℕ}
    (lee : LeeNosalReciprocal M) (theta : FiniteBinThetaEstimate)
    (huv : u ≤ v) (hs : s ⊆ primeBinIoc u v)
    (hmass : (∑ q ∈ finiteBinEnumerated s, finiteBinDensity q) ≤ mass)
    (hmax : ∀ q ∈ finiteBinEnumerated s, finiteBinDensity q ≤ maximum)
    (hcount : (finiteBinEnumerated s).card ≤ count) :
    (∑ q ∈ s, finiteBinDensity q) ≤ mass + finiteBinHighMass u v ∧
    (∀ q ∈ s, finiteBinDensity q ≤ max maximum (finiteBinHighMax u v)) ∧
    s.card ≤ count + finiteBinHighCount u v := by
  obtain ⟨hm, hw, hc⟩ := finite_bin_high_inputs lee theta huv hs
  obtain ⟨hdis, hparts⟩ := finite_bin_parts s
  constructor
  · calc
      _ = (∑ q ∈ finiteBinEnumerated s, finiteBinDensity q) +
          ∑ q ∈ finiteBinAnalytic s, finiteBinDensity q := by
        rw [← Finset.sum_union hdis, hparts]
      _ ≤ _ := add_le_add hmass hm
  constructor
  · intro q hq
    rw [← hparts] at hq
    exact (Finset.mem_union.mp hq).elim (fun h => (hmax q h).trans (le_max_left _ _))
      (fun h => (hw q h).trans (le_max_right _ _))
  · calc
      s.card = (finiteBinEnumerated s).card + (finiteBinAnalytic s).card := by
        rw [← Finset.card_union_of_disjoint hdis, hparts]
      _ ≤ _ := Nat.add_le_add hcount hc

/-- Integers kept by the certificate's bounded Eratosthenes enumeration and
the two calls to bisect_right, optionally discarding primes up to cut. -/
noncomputable def finiteEnumeratedOddBin (u v : ℝ) (cut : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊Real.exp u⌋₊ ⌊Real.exp (min v 18)⌋₊).filter fun q => q.Prime ∧ Odd q ∧ cut < q

theorem finite_grid_enumeration_exact (p : FiniteGridParameters) (j cut : ℕ) :
    finiteBinEnumerated ((p.oddPrimeBin j).filter fun q => cut < q) =
      finiteEnumeratedOddBin (((j:ℝ)-1)*p.h) (j*p.h) cut := by
  ext q
  have hfloor (t : ℝ) : q ≤ ⌊Real.exp t⌋₊ ↔ (q:ℝ) ≤ Real.exp t :=
    Nat.le_floor_iff (Real.exp_pos _).le
  have hlower (t : ℝ) : ⌊Real.exp t⌋₊ < q ↔ Real.exp t < (q:ℝ) := by
    simpa only [not_le] using not_congr (hfloor t)
  have hexpmin (t : ℝ) : Real.exp (min t 18) = min (Real.exp t) (Real.exp 18) :=
    Real.exp_monotone.map_min
  simp only [finiteBinEnumerated, finiteEnumeratedOddBin, FiniteGridParameters.oddPrimeBin,
    Finset.mem_filter, Finset.mem_Ioc, hfloor, hlower, mem_primeBinIoc]
  rw [hexpmin, le_min_iff]
  tauto

/-- Fixed-bin interface for Section 4. With cut = 8192 it feeds the
large-prime moment and survival bounds; with cut = 0 it gives the total
bin mass and count. Its low inputs are the literal bounded prime enumeration. -/
theorem finite_fixed_bin_inputs (p : FiniteGridParameters) (j cut : ℕ)
    {M mass maximum : ℝ} {count : ℕ} (hh : 0 < p.h)
    (lee : LeeNosalReciprocal M) (theta : FiniteBinThetaEstimate)
    (hmass : (∑ q ∈ finiteEnumeratedOddBin (((j:ℝ)-1)*p.h) (j*p.h) cut,
      finiteBinDensity q) ≤ mass)
    (hmax : ∀ q ∈ finiteEnumeratedOddBin (((j:ℝ)-1)*p.h) (j*p.h) cut,
      finiteBinDensity q ≤ maximum)
    (hcount : (finiteEnumeratedOddBin (((j:ℝ)-1)*p.h) (j*p.h) cut).card ≤ count) :
    (∑ q ∈ (p.oddPrimeBin j).filter (fun q => cut < q), finiteBinDensity q) ≤
      mass + finiteBinHighMass (((j:ℝ)-1)*p.h) (j*p.h) ∧
    (∀ q ∈ (p.oddPrimeBin j).filter (fun q => cut < q),
      finiteBinDensity q ≤ max maximum (finiteBinHighMax (((j:ℝ)-1)*p.h) (j*p.h))) ∧
    ((p.oddPrimeBin j).filter (fun q => cut < q)).card ≤
      count + finiteBinHighCount (((j:ℝ)-1)*p.h) (j*p.h) := by
  apply finite_cost_bin_enclosures lee theta (by linarith : ((j:ℝ)-1)*p.h ≤ j*p.h)
  · intro q hq
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  all_goals rwa [finite_grid_enumeration_exact]

end OnePlusThree

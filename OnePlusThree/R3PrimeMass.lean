import OnePlusThree.R3PrimeKernelBoundsAbel

namespace OnePlusThree

/-- The ordinary prime mass in (3.3), allowing every endpoint convention. -/
theorem r3PrimeMass (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {a b : ℝ} (ha : Real.log 40 ≤ a) (hab : a < b) (s : Finset ℕ) (hs : s ⊆ r3PrimeBin a b) :
    (∑ p ∈ s, 1/(p:ℝ)) ≤ Real.log (b/a) + r3PrimeEta a b := by
  have hb := (Real.log_pos (by norm_num : (1:ℝ)<40)).trans_le (ha.trans hab.le)
  have h := r3Primes_le_closed_lambda ha hab (c := 0) (one_div_nonneg.mpr hb.le) s hs
  simp only [zero_mul,sub_zero] at h
  exact h.trans (r3Lambda_mass_bound ha hab (fun _ ht => r3PsiRemainder_bound src grh ht))

/-- The linearly weighted prime density in (3.4). -/
theorem r3PrimeWeighted (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {a b : ℝ} (ha : Real.log 40 ≤ a) (hab : a < b) (s : Finset ℕ) (hs : s ⊆ r3PrimeBin a b) :
    (∑ p ∈ s, (1-Real.log (p:ℝ)/b)/((p:ℝ)-1)) ≤ r3PrimeW a b := by
  apply r3PrimeWeighted_of_reciprocal s hs ha hab
  have h := r3Primes_le_closed_lambda ha hab (c := 1/b) le_rfl s hs
  have hsum := h.trans (r3Lambda_weight_bound ha hab (fun _ ht => r3PsiRemainder_bound src grh ht))
  simpa only [one_div,inv_mul_eq_div] using hsum

theorem r3PrimeG (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {a b : ℝ} (ha : Real.log 40 ≤ a) (hab : a < b) (s : Finset ℕ) (hs : s ⊆ r3PrimeBin a b) :
    (∑ p ∈ s, 1/((p:ℝ)-1)) ≤ Real.log (b/a) + r3PrimeEta a b + 1/(Real.exp a-1) :=
  r3PrimeG_of_mass s hs ha (r3PrimeMass src grh ha hab s hs)

theorem r3PrimeLog (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {a b : ℝ} (ha : Real.log 40 ≤ a) (hab : a < b) (s : Finset ℕ) (hs : s ⊆ r3PrimeBin a b) :
    (∑ p ∈ s, -Real.log (1-1/((p:ℝ)-1))) ≤
      Real.log (b/a) + r3PrimeEta a b + 2/(Real.exp a-2) :=
  r3PrimeLog_of_mass s hs ha (r3PrimeMass src grh ha hab s hs)

theorem r3PrimeVolumeRatio (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {a b : ℝ} (ha : Real.log 40 ≤ a) (hab : a < b) :
    tailSieveVolume (Real.exp a) / tailSieveVolume (Real.exp b) ≤ r3PrimeVolumeBound a b :=
  r3PrimeVolumeRatio_of_mass ha hab (r3PrimeMass src grh ha hab _ (fun _ hp => hp))

end OnePlusThree

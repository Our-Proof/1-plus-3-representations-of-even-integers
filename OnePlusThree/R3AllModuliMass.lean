import OnePlusThree.PaperInsertion

open scoped BigOperators
namespace OnePlusThree

private theorem r3_odd_sum (m : ℕ) :
    (∑ k ∈ Finset.range m, (2 * (k : ℝ) + 1)) = (m : ℝ)^2 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem r3_large_mass_triangle {N d : ℕ} (heven : Even N) (hN : 0 < N) (hd : 0 < d) :
    paperProgressionMass N d ≤ Real.log N / N * d * ((N : ℝ)/d/2 + 1/2)^2 := by
  classical
  let S := (paperPositiveSupport N).filter (fun t => d ∣ N-t)
  let f := fun t => (N-t)/d/2
  let m := (N/d+1)/2
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have ht {t : ℕ} (h : t ∈ S) : t < N := (Finset.mem_Ico.mp
    (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
  have hcop {t : ℕ} (h : t ∈ S) : t.Coprime N := by
    by_contra hh
    have hp := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    simp [triangularPrimeWeight, hh] at hp
  have repr {t : ℕ} (h : t ∈ S) : (2 * f t + 1) * d = N-t := by
    have hq := Nat.div_mul_cancel (Finset.mem_filter.mp h).2
    have hone : Odd ((N-t)/d) := by
      by_contra hno
      have he : Even ((N-t)/d) := Nat.not_odd_iff_even.mp hno
      have htwo : 2 ∣ N-t := hq ▸ dvd_mul_of_dvd_left he.two_dvd _
      have hdvd := Nat.dvd_sub heven.two_dvd htwo
      rw [Nat.sub_sub_self (ht h).le] at hdvd
      have := Nat.eq_one_of_dvd_coprimes (hcop h) hdvd heven.two_dvd
      omega
    obtain ⟨k, hk⟩ := hone
    have heq : 2 * f t + 1 = (N-t)/d := by dsimp [f]; omega
    exact heq ▸ hq
  have inj : Set.InjOn f S := by
    intro a ha b hb hab
    have h₁ := repr ha
    have h₂ := repr hb
    rw [hab] at h₁
    have := ht ha
    have := ht hb
    omega
  have hsub : S.image f ⊆ Finset.range m := by
    intro k hk
    obtain ⟨t,ht',rfl⟩ := Finset.mem_image.mp hk
    have hodd : 2 * f t + 1 = (N-t)/d := by
      apply Nat.eq_of_mul_eq_mul_right hd
      exact (repr ht').trans (Nat.div_mul_cancel (Finset.mem_filter.mp ht').2).symm
    have hle : (N-t)/d ≤ N/d := Nat.div_le_div_right (Nat.sub_le ..)
    apply Finset.mem_range.mpr
    dsimp [m]
    omega
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hfactor : 0 ≤ Real.log N / N * d := by positivity
  have hterm {t : ℕ} (h : t ∈ S) :
      triangularPrimeWeight N t ≤ (Real.log N / N * d) * (2*(f t : ℝ)+1) := by
    have htpos : 0 < t := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1
    have hΛ : ArithmeticFunction.vonMangoldt t ≤ Real.log (N : ℝ) :=
      (ArithmeticFunction.vonMangoldt_le_log (n := t)).trans
        (Real.log_le_log (by exact_mod_cast htpos) (by exact_mod_cast (ht h).le))
    have hr : (2 * (f t : ℝ)+1) * d = (N : ℝ)-t := by
      rw [← Nat.cast_sub (ht h).le]
      exact_mod_cast repr h
    rw [triangularPrimeWeight, if_pos (hcop h)]
    calc
      _ ≤ (1 - (t : ℝ)/N) * Real.log N := mul_le_mul_of_nonneg_left hΛ
        (sub_nonneg.mpr ((div_le_one hNR).mpr (by exact_mod_cast (ht h).le)))
      _ = _ := by field_simp; nlinarith only [congrArg (fun x : ℝ => x * Real.log N) hr]
  have hm₁ : (m : ℝ) * 2 ≤ (N/d : ℕ) + (1 : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (N/d+1) 2
  have hm₂ : ((N/d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
    apply (le_div_iff₀ hdR).mpr
    exact_mod_cast Nat.div_mul_le_self N d
  have hm : (m : ℝ) ≤ (N : ℝ)/d/2+1/2 := by linarith
  rw [← progression_positive_support]
  change ∑ t ∈ S, triangularPrimeWeight N t ≤ _
  calc
    _ ≤ ∑ t ∈ S, (Real.log N / N * d) * (2*(f t : ℝ)+1) := Finset.sum_le_sum fun _ h => hterm h
    _ = (Real.log N / N * d) * ∑ k ∈ S.image f, (2*(k:ℝ)+1) := by rw [← Finset.mul_sum, Finset.sum_image inj]
    _ ≤ (Real.log N / N * d) * ∑ k ∈ Finset.range m, (2*(k:ℝ)+1) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) hfactor
    _ ≤ _ := by rw [r3_odd_sum]; gcongr

end OnePlusThree

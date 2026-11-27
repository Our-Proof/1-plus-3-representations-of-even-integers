import OnePlusThree.R3AllModuliMass
import OnePlusThree.R3AllModuliTotient

open scoped BigOperators
namespace OnePlusThree

theorem r3_large_progression_error {N d : ℕ} (heven : Even N)
    (hL : 42.83 ≤ Real.log N) (ho : Odd d) (hd : Real.sqrt N < (d : ℝ)) :
    |paperProgressionMass N d - (N : ℝ) / 2 / d.totient| ≤
      0.27 * Real.log N * Real.sqrt N := by
  have hN : 0 < N := by
    by_contra! h
    have hz : N = 0 := by omega
    norm_num [hz] at hL
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hu := Real.sqrt_pos.mpr hNR
  have hdR : 0 < (d : ℝ) := hu.trans hd
  have hdN : 0 < d := by exact_mod_cast hdR
  have hlarge : 40 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.exp_log hu, Real.log_sqrt hNR.le]
    have hh : (40 : ℝ) ≤ Real.exp 6 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.exp_one_gt_two.le 6
      rw [← Real.exp_nat_mul] at this
      norm_num at this ⊢
      linarith
    exact hh.trans (Real.exp_le_exp.mpr (by linarith))
  have hpos : 0 ≤ paperProgressionMass N d := by
    rw [← progression_positive_support]
    exact Finset.sum_nonneg fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.le
  have hmass : paperProgressionMass N d ≤ 0.27 * Real.log N * Real.sqrt N := by
    by_cases hsmall : d ≤ N
    · have hdle : (d : ℝ) ≤ N := by exact_mod_cast hsmall
      have hquot : (N : ℝ)/d ≤ Real.sqrt N := by
        apply (div_le_iff₀ hdR).mpr
        nlinarith [Real.sq_sqrt hNR.le, mul_nonneg hu.le (sub_nonneg.mpr hd.le)]
      have hquot₂ : (d : ℝ)/N ≤ 1 := (div_le_one hNR).mpr hdle
      calc
        _ ≤ _ := r3_large_mass_triangle heven hN hdN
        _ = Real.log N / 4 * ((N:ℝ)/d + 2 + (d:ℝ)/N) := by field_simp; ring
        _ ≤ _ := by
          nlinarith only [mul_nonneg (show 0 ≤ Real.log N by linarith)
            (show 0 ≤ 0.27 * Real.sqrt N - ((N:ℝ)/d + 2 + (d:ℝ)/N) / 4 by linarith)]
    · have hz : paperProgressionMass N d = 0 := by
        rw [← progression_positive_support]
        apply Finset.sum_eq_zero
        intro t ht
        obtain ⟨ht₀, hdiv⟩ := Finset.mem_filter.mp ht
        have htN := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht₀).1).2
        have := Nat.le_of_dvd (Nat.sub_pos_of_lt htN) hdiv
        omega
      rw [hz]
      positivity
  rw [abs_le]
  have hm := r3_large_modulus_main hL ho hd
  have hm₀ : (0 : ℝ) ≤ (N : ℝ) / 2 / d.totient := by positivity
  constructor <;> linarith

theorem r3_paper_sift_one_all_moduli {N d : ℕ} (y : ℝ) (heven : Even N)
    (hL : 42.83 ≤ Real.log N) (hAP : PaperProgressionEstimate N)
    (hsq : Squarefree d) (ho : Odd d) (hf : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ y) :
    |paperSiftMass N 1 d y - (N : ℝ)/2 * (1/(d.totient : ℝ))| ≤
      0.27 * Real.log N * Real.sqrt N := by
  have hN : N ≠ 0 := by intro h; norm_num [h] at hL
  have ht {t : ℕ} (h : t ∈ paperPositiveSupport N) : t < N :=
    (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2
  rw [paperSiftMass, completedSiftMass_one_eq_divisible, mul_one_div]
  refine completedDivisibleMass_error hsq hN _ _ _ _
    (fun p h => (Finset.mem_filter.mp h).1) ?_ (fun _ h => ht h) ?_ ?_
  · intro p h
    obtain ⟨hp, hpd, _⟩ := Nat.mem_primeFactors.mp h
    have hd := dvd_trans hpd (Nat.gcd_dvd_left d N)
    have hpn := dvd_trans hpd (Nat.gcd_dvd_right d N)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hN⟩,
      ho.of_dvd_nat hd, hf _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hsq.ne_zero⟩)⟩
  · intro t h
    have hc : t.Coprime N := by
      by_contra hnot
      have hp := (Finset.mem_filter.mp h).2
      simp [triangularPrimeWeight, hnot] at hp
    have hh := (Nat.coprime_sub_self_left (ht h).le).mpr hc.symm
    have hh' : (N-t).Coprime ((N-t) + t) := by simpa using hh
    simpa [Nat.sub_add_cancel (ht h).le] using hh'
  · rw [← Finset.sum_filter, progression_positive_support]
    have hd := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d N)
    by_cases hb : ((d / d.gcd N : ℕ) : ℝ) ≤ Real.sqrt N
    · simpa only [div_div] using
        hAP _ (ho.of_dvd_nat hd) hb (Nat.coprime_div_gcd_of_squarefree hsq hN)
    · exact r3_large_progression_error heven hL (ho.of_dvd_nat hd) (lt_of_not_ge hb)

end OnePlusThree

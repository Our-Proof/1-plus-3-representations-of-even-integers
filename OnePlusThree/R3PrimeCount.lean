import OnePlusThree.R3PrimeCountWheel
import OnePlusThree.R3PrimeCountWeights
import OnePlusThree.R3PrimeCountPi

open MeasureTheory
open scoped BigOperators Interval
namespace OnePlusThree

theorem r3_weighted_prime_count_after_58 {s b : ℝ} (hs : 0 ≤ s) (hsb : s ≤ b) (hb : 0 < b) :
    (∑ q ∈ (primesThroughReal (Real.exp s)).filter (fun q => 58 < q), (1 - Real.log q/b)) ≤
       0.164 * Real.exp s * (1+b-s) / b + 256 := by
  let P := (primesThroughReal (Real.exp s)).filter (fun q => 58 < q)
  have hP (q) (hq : q ∈ P) := Finset.mem_filter.mp hq
  have hprime (q) (hq : q ∈ P) : q.Prime ∧ 58 < q :=
    ⟨(mem_primesThroughReal.mp (hP q hq).1).2, (hP q hq).2⟩
  have hlogs (q) (hq : q ∈ P) : 0 ≤ Real.log q ∧ Real.log q ≤ s :=
    ⟨Real.log_nonneg (by exact_mod_cast (hprime q hq).1.one_lt.le),
     (Real.log_le_iff_le_exp (by exact_mod_cast (hprime q hq).1.pos)).mpr
       (mem_primesThroughReal.mp (hP q hq).1).1⟩
  have hx : IntervalIntegrable (fun x : ℝ => 0.164*Real.exp x) volume 0 s :=
    (continuous_const.mul Real.continuous_exp).intervalIntegrable _ _
  have hint : (∫ u in (0:ℝ)..s, r3CountByLog P u) ≤
      0.164*(Real.exp s-1)+256*s := by
    calc
      _ ≤ ∫ u in (0:ℝ)..s, 0.164*Real.exp u+256 :=
        intervalIntegral.integral_mono_on hs (r3_count_by_log_integrable P hs)
          (hx.add intervalIntegrable_const) fun u _ =>
          (r3_count_by_log_gt58 hprime u).trans (r3_prime_count_after_58 _ (Real.exp_pos _).le)
      _ = _ := by
        rw [intervalIntegral.integral_add hx intervalIntegrable_const, intervalIntegral.integral_const_mul,
          integral_exp, intervalIntegral.integral_const]
        simp
        ring
  change ∑ q ∈ P, (1 - Real.log q/b) ≤ _
  rw [r3_weighted_count_identity hs hb hlogs]
  have hcoef : 0 ≤ 1-s/b := sub_nonneg.mpr ((div_le_one hb).mpr hsb)
  have hm := mul_le_mul_of_nonneg_left (r3_prime_count_after_58 (Real.exp s) (Real.exp_pos _).le) hcoef
  calc
    _ ≤ (1-s/b)*(0.164*Real.exp s+256)+(0.164*(Real.exp s-1)+256*s)/b :=
      add_le_add hm (div_le_div_of_nonneg_right hint hb.le)
    _ ≤ _ := by field_simp; nlinarith

theorem r3_weighted_prime_count
    (theta : ∀ x : ℝ, 40 ≤ x → Chebyshev.theta x ≤ 1.2*x)
    {s b : ℝ} (hs : 16 ≤ s) (hsb : s ≤ b) :
    (∑ q ∈ primesThroughReal (Real.exp s), (1 - Real.log q/b)) ≤
      2*Real.exp s/s*(1-s/b+2/b)+Real.exp (s/2)/b := by
  let P := primesThroughReal (Real.exp s)
  have hs₀ : 0 < s := by linarith
  have hb : 0 < b := by linarith
  have hP (q) (hq : q ∈ P) := mem_primesThroughReal.mp hq
  have hprime (q) (hq : q ∈ P) : q.Prime := (hP q hq).2
  have hlog (q) (hq : q ∈ P) : 0 ≤ Real.log q ∧ Real.log q ≤ s :=
    ⟨Real.log_nonneg (by exact_mod_cast (hprime q hq).one_lt.le),
     (Real.log_le_iff_le_exp (by exact_mod_cast (hprime q hq).pos)).mpr (hP q hq).1⟩
  have ha : 0 ≤ s/2 := by linarith
  have hb' : s/2 ≤ s := by linarith
  have hIa := r3_count_by_log_integrable P ha
  have hIb := r3_count_by_log_integrable P hb'
  have low : (∫ u in (0:ℝ)..s/2, r3CountByLog P u) ≤ Real.exp (s/2) := by
    calc
      _ ≤ ∫ u in (0:ℝ)..s/2, Real.exp u :=
        intervalIntegral.integral_mono_on ha hIa (Real.continuous_exp.intervalIntegrable _ _) fun u _ =>
          (r3_count_by_log_primes hprime u).trans (r3_prime_count_trivial (Real.exp_pos u).le)
      _ ≤ _ := by rw [integral_exp]; simp
  have high : (∫ u in s/2..s, r3CountByLog P u) ≤ (4/s)*Real.exp s := by
    calc
      _ ≤ ∫ u in s/2..s, (4/s)*Real.exp u := by
        apply intervalIntegral.integral_mono_on hb' hIb
          ((continuous_const.mul Real.continuous_exp).intervalIntegrable _ _)
        intro u hu
        have hu' : 8 ≤ u := by linarith [hu.1]
        apply (r3_count_by_log_primes hprime u).trans ((r3_pi_exp_bound theta hu').trans ?_)
        have ht : 2/u ≤ 4/s := (div_le_div_iff₀ (by linarith) hs₀).mpr (by linarith [hu.1])
        calc
          _ = (2/u)*Real.exp u := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, integral_exp]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [Real.exp_pos (s/2)]
  have hint := add_le_add low high
  rw [intervalIntegral.integral_add_adjacent_intervals hIa hIb] at hint
  rw [r3_weighted_count_identity hs₀.le hb hlog]
  have hcoef : 0 ≤ 1-s/b := sub_nonneg.mpr ((div_le_one hb).mpr hsb)
  calc
    _ ≤ (1-s/b)*(2*Real.exp s/s)+(Real.exp (s/2)+(4/s)*Real.exp s)/b :=
      add_le_add (mul_le_mul_of_nonneg_left (r3_pi_exp_bound theta (by linarith)) hcoef)
        (div_le_div_of_nonneg_right hint hb.le)
    _ = _ := by ring

end OnePlusThree

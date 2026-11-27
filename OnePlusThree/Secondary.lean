module

public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace OnePlusThree

/-- A telescoping majorant for the Dirichlet series past the fourth integer. -/
theorem gm_log_series_step {x : ℝ} (hx : 4 ≤ x) :
    Real.log (x+1)/(x+1)^2 ≤ (Real.log x + 1)/x - (Real.log (x+1)+1)/(x+1) := by
  have hx' : 0 < x := by linarith
  have hnext : 0 < x+1 := by linarith
  have hlog4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hlow : 5/4 ≤ Real.log (x+1) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0:ℝ) < 4)
      (show 4 ≤ x+1 by linarith)]
  have hdiff := Real.log_le_sub_one_of_pos (div_pos hnext hx')
  rw [Real.log_div hnext.ne' hx'.ne'] at hdiff
  have hdiff' : Real.log (x+1) - Real.log x ≤ 1/x := by
    calc
      _ ≤ (x+1)/x - 1 := hdiff
      _ = 1/x := by field_simp; ring
  have hscale := mul_le_mul_of_nonneg_left hdiff' (sq_nonneg (x+1))
  have hupper : (x+1)^2*(1/x) ≤ x+1+Real.log (x+1) := by
    rw [mul_one_div, div_le_iff₀ hx']
    nlinarith [mul_le_mul_of_nonneg_right hlow hx'.le]
  have hfinal := hscale.trans hupper
  field_simp [hx'.ne', hnext.ne']
  nlinarith

/-- The elementary majorant for the logarithmic derivative at 2. Any
nonnegative Dirichlet series bounded termwise by this series satisfies the
same numerical estimate. -/
theorem gm_log_series_bound (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (ha' : ∀ k, a k ≤ Real.log ((k:ℝ)+2)) :
    ∑' k : ℕ, a k/((k:ℝ)+2)^2 ≤ 11/10 := by
  have hlog4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hlog3 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hnonneg (i : ℕ) : 0 ≤ Real.log ((i:ℝ)+2)/((i:ℝ)+2)^2 :=
    div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])) (sq_nonneg _)
  have hpartial (k : ℕ) :
      (∑ i ∈ Finset.range (k+3), Real.log ((i:ℝ)+2)/((i:ℝ)+2)^2) +
        (Real.log ((k:ℝ)+4)+1)/((k:ℝ)+4) ≤ 11/10 := by
    induction k with
    | zero =>
      norm_num [Finset.sum_range_succ]
      linarith [Real.log_two_lt_d9]
    | succ k ih =>
      rw [show k.succ+3 = (k+3)+1 by omega, Finset.sum_range_succ]
      push_cast
      have hstep := gm_log_series_step (show 4 ≤ (k:ℝ)+4 by linarith [Nat.cast_nonneg (α := ℝ) k])
      simp only [add_assoc] at *
      norm_num at hstep ⊢
      linarith
  apply Real.tsum_le_of_sum_range_le (fun k => div_nonneg (ha k) (sq_nonneg _))
  intro k
  have hsub : Finset.range k ⊆ Finset.range (k+3) := Finset.range_mono (by omega)
  have hbound := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnonneg i)
  have hpositive : 0 ≤ (Real.log ((k:ℝ)+4)+1)/((k:ℝ)+4) := by
    apply div_nonneg _ (by positivity)
    linarith [Real.log_nonneg (show 1 ≤ (k:ℝ)+4 by linarith [Nat.cast_nonneg (α := ℝ) k])]
  calc
    _ ≤ ∑ i ∈ Finset.range k, Real.log ((i:ℝ)+2)/((i:ℝ)+2)^2 :=
      Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (ha' i) (sq_nonneg _)
    _ ≤ 11/10 := by linarith [hpartial k]

/-- The series in GM Lemma 3.3 over the rational base field, for every
prime-power weight in [0,1]. The constant weight one covers Lemma 3.4. -/
theorem gm_vonMangoldt_series (weight : ℕ → ℝ) (hw : ∀ k, 0 ≤ weight k)
    (hw' : ∀ k, weight k ≤ 1) :
    ∑' k : ℕ, (weight (k+2) * ArithmeticFunction.vonMangoldt (k+2))/((k:ℝ)+2)^2 ≤ 11/10 := by
  apply gm_log_series_bound
  · exact fun k => mul_nonneg (hw _) ArithmeticFunction.vonMangoldt_nonneg
  · intro k
    calc
      _ ≤ 1 * ArithmeticFunction.vonMangoldt (k+2) :=
        mul_le_mul_of_nonneg_right (hw' (k+2)) ArithmeticFunction.vonMangoldt_nonneg
      _ ≤ _ := by simpa using (@ArithmeticFunction.vonMangoldt_le_log (k+2))

/-- The GRH ordinate symmetry used in the first pole term of GM Lemma 3.3. -/
theorem gm_critical_line_norm (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖2 - ρ‖ = ‖ρ + 1‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply, hρ]; ring

/-- On the critical line the absolutely convergent zero sum from GM Lemma 3.3
is bounded by exactly the zero sum occurring in the definition of B₀. -/
theorem gm_pole_zero_sum {ι : Type*} (ρ ε : ι → ℂ)
    (hρ : ∀ i, (ρ i).re = 1 / 2) (hε : ∀ i, ‖ε i‖ = 1)
    (hsum : Summable (fun i => 1 / ‖ρ i * (ρ i + 1)‖)) :
    ‖∑' i, ε i / (ρ i * (2 - ρ i))‖ ≤ ∑' i, 1 / ‖ρ i * (ρ i + 1)‖ := by
  have hterm (i : ι) : ‖ε i / (ρ i * (2 - ρ i))‖ = 1 / ‖ρ i * (ρ i + 1)‖ := by
    rw [norm_div, hε, norm_mul, gm_critical_line_norm _ (hρ i), norm_mul]
  have hsum' : Summable (fun i => ‖ε i / (ρ i * (2 - ρ i))‖) := by
    simpa only [hterm] using hsum
  simpa only [hterm] using norm_tsum_le_tsum_norm hsum'

/-- First normalized pole bound from GM (3.4) and (3.6) for a singleton
class over ℚ. The minus sign on the zero sum follows from (3.4). -/
theorem gm_first_pole_bound {n B₀ zeroTerm dirichletSum δ S pole : ℝ}
    (hn : 1 ≤ n) (hzero : |zeroTerm| ≤ n * B₀)
    (hdir : 0 ≤ dirichletSum) (hdir' : dirichletSum ≤ 11/10)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hS : 0 ≤ S) (hS' : S ≤ n)
    (hGM : pole = -(2*zeroTerm) - n * dirichletSum + n*δ - S + 5/2) :
    |pole| / n ≤ 2*B₀ + 7 := by
  have hn' : 0 < n := by linarith
  have hscale₁ := mul_le_mul_of_nonneg_left hdir' hn'.le
  have hscale₂ := mul_le_mul_of_nonneg_left hδ' hn'.le
  have hpos₁ := mul_nonneg hn'.le hdir
  have hpos₂ := mul_nonneg hn'.le hδ
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp hzero
  apply (div_le_iff₀ hn').mpr
  rw [abs_le, hGM]
  constructor <;> nlinarith

/-- GM (3.4), (3.6) with the zero multiset indexed with multiplicity. All
component estimates in the normalized pole bound follow from GRH and the
pointwise bounds on the class weights. -/
theorem gm_first_pole_from_identity {ι : Type*} (ρ ε : ι → ℂ) (weight : ℕ → ℝ)
    {n δ S pole : ℝ} (hn : 1 ≤ n)
    (hρ : ∀ i, (ρ i).re = 1 / 2) (hε : ∀ i, ‖ε i‖ = 1)
    (hsum : Summable (fun i => 1 / ‖ρ i * (ρ i + 1)‖))
    (hw : ∀ k, 0 ≤ weight k) (hw' : ∀ k, weight k ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hS : 0 ≤ S) (hS' : S ≤ n)
    (hGM : pole = -(2*(∑' i, ε i / (ρ i * (2-ρ i))).re) -
      n*(∑' k : ℕ, (weight (k+2)*ArithmeticFunction.vonMangoldt (k+2))/((k:ℝ)+2)^2) +
      n*δ - S + 5/2) :
    |pole|/n ≤ 2*((∑' i, 1 / ‖ρ i * (ρ i + 1)‖)/n)+7 := by
  apply gm_first_pole_bound hn _ _ (gm_vonMangoldt_series weight hw hw') hδ hδ' hS hS' hGM
  · rw [show n * ((∑' i, 1 / ‖ρ i * (ρ i + 1)‖)/n) =
      ∑' i, 1 / ‖ρ i * (ρ i + 1)‖ by field_simp [show n ≠ 0 by linarith]]
    exact (Complex.abs_re_le_norm _).trans (gm_pole_zero_sum ρ ε hρ hε hsum)
  · exact tsum_nonneg fun k => div_nonneg (mul_nonneg (hw _) ArithmeticFunction.vonMangoldt_nonneg)
      (sq_nonneg _)

/-- The numerical constant multiplying the class indicator in GM Lemma 3.4. -/
theorem gm_gamma_constant_bound : Real.log (2*Real.pi) + Real.eulerMascheroniConstant - 1 ≤ 2 := by
  have hlog := Real.log_le_log (mul_pos (by norm_num) Real.pi_pos)
    (show 2*Real.pi ≤ 8 by linarith [Real.pi_lt_four])
  rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow] at hlog
  norm_num at hlog
  linarith [Real.log_two_lt_d9, Real.eulerMascheroniConstant_lt_two_thirds]

/-- Second normalized pole bound using GM Lemma 3.4 and the
conductor--discriminant estimate for the cyclotomic field. -/
theorem gm_second_pole_bound {N n logDiscriminant logModulus zetaLogDeriv
    gammaConstant δ pole : ℝ}
    (hN : 0 < N) (hn : 0 < n)
    (hdisc : logDiscriminant ≤ n * logModulus)
    (hz : zetaLogDeriv ≤ 11/10) (hc : gammaConstant ≤ 2)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hGM : |pole| ≤ logDiscriminant + n * zetaLogDeriv + gammaConstant * n * δ) :
    |pole| / (n*N) ≤ (logModulus + 4) / N := by
  have h₁ := mul_le_mul_of_nonneg_left hz hn.le
  have h₂ := mul_le_mul_of_nonneg_right hc (mul_nonneg hn.le hδ)
  have h₃ := mul_le_mul_of_nonneg_left hδ' hn.le
  rw [← div_div]
  apply div_le_div_of_nonneg_right _ hN.le
  apply (div_le_iff₀ hn).mpr
  nlinarith

/-- GM Lemma 3.4 over ℚ, with the positive Dirichlet series for the
absolute logarithmic derivative of ζ at 2. -/
theorem gm_second_pole_from_estimate {N n logDiscriminant logModulus δ pole : ℝ}
    (hN : 0 < N) (hn : 0 < n) (hdisc : logDiscriminant ≤ n * logModulus)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hGM : |pole| ≤ logDiscriminant +
      n * (∑' k : ℕ, ArithmeticFunction.vonMangoldt (k+2)/((k:ℝ)+2)^2) +
      (Real.log (2*Real.pi)+Real.eulerMascheroniConstant-1)*n*δ) :
    |pole| / (n*N) ≤ (logModulus + 4)/N := by
  apply gm_second_pole_bound hN hn hdisc _ gm_gamma_constant_bound hδ hδ' hGM
  simpa only [one_mul] using gm_vonMangoldt_series (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => le_rfl)

/-- The logarithmic ratio in the archimedean term, uniformly for N ≥ 2. -/
theorem gm_log_ratio_bound {N : ℝ} (hN : 2 ≤ N) :
    N * Real.log ((N+1)/(N-1)) ≤ 4 := by
  have hden : 0 < N-1 := by linarith
  have hnum : 0 < N+1 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hnum hden)
  have hrewrite : (N+1)/(N-1) - 1 = 2/(N-1) := by field_simp; ring
  rw [hrewrite] at hlog
  calc
    N * Real.log ((N+1)/(N-1)) ≤ N * (2/(N-1)) :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    _ = (N*2)/(N-1) := by ring
    _ ≤ 4 := (div_le_iff₀ hden).mpr (by linarith)

/-- GM Lemma 3.5 evaluated at the antiderivatives displayed in its proof.
The two integral contributions and the endpoint logarithm are bounded here. -/
theorem gm_archimedean_bound {N n S δ remainder : ℝ}
    (hN : 2 ≤ N) (hL : 1 ≤ Real.log N) (hn : 1 ≤ n)
    (hS : 0 ≤ S) (hS' : S ≤ n) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hGM : remainder = N * (Real.log N - 1) - S * ((N+1) * Real.log (N+1) - N) +
      δ*n/2 * (Real.log (N^2-1) + N * Real.log ((N+1)/(N-1)))) :
    |remainder| / (n*N) ≤ 3 * Real.log N + 3 := by
  have hN' : 0 < N := by linarith
  have hn' : 0 < n := by linarith
  have hplus := Real.log_le_sub_one_of_pos (show 0 < N+1 by linarith)
  have hle := Real.log_le_log hN' (show N ≤ N+1 by linarith)
  have hlogplus : Real.log (N+1) ≤ Real.log N + 1 := by
    have hquot : (N+1)/N ≤ 2 := (div_le_iff₀ hN').mpr (by linarith)
    have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < N+1) hN')
    rw [Real.log_div (by linarith : N+1 ≠ 0) hN'.ne'] at h
    linarith
  have hsecondNonneg : 0 ≤ (N+1)*Real.log (N+1)-N := by
    nlinarith [mul_nonneg (show 0 ≤ N+1 by linarith)
      (show 0 ≤ Real.log (N+1)-1 by linarith)]
  have hsecond : (N+1)*Real.log (N+1)-N ≤ N*(Real.log N+1) := by
    nlinarith [mul_le_mul_of_nonneg_left hlogplus hN'.le]
  have hsq : 1 ≤ N^2-1 := by nlinarith [sq_nonneg (N-2)]
  have hratio : 1 ≤ (N+1)/(N-1) := (le_div_iff₀ (by linarith : 0 < N-1)).mpr (by linarith)
  have hbracket₀ : 0 ≤ Real.log (N^2-1) + N*Real.log ((N+1)/(N-1)) :=
    add_nonneg (Real.log_nonneg hsq) (mul_nonneg hN'.le (Real.log_nonneg hratio))
  have hsqLog := Real.log_le_log (show 0 < N^2-1 by linarith) (show N^2-1 ≤ N^2 by linarith)
  rw [Real.log_pow] at hsqLog
  have hbracket : Real.log (N^2-1) + N*Real.log ((N+1)/(N-1)) ≤ 2*Real.log N+4 := by
    norm_num at hsqLog
    exact add_le_add hsqLog (gm_log_ratio_bound hN)
  have hmain : 0 ≤ N * (Real.log N-1) := mul_nonneg hN'.le (by linarith)
  have hmain' : N * (Real.log N-1) ≤ n*N*Real.log N := by
    nlinarith [mul_le_mul_of_nonneg_right hn (mul_nonneg hN'.le (by linarith : 0 ≤ Real.log N))]
  have hsub := mul_le_mul hS' hsecond hsecondNonneg hn'.le
  have hsub₀ := mul_nonneg hS hsecondNonneg
  have hcoeff : δ*n/2 ≤ n/2 := by nlinarith [mul_le_mul_of_nonneg_right hδ' hn'.le]
  have hlast := mul_le_mul hcoeff hbracket hbracket₀ (by positivity)
  have hlast₀ := mul_nonneg (by positivity : 0 ≤ δ*n/2) hbracket₀
  have hmult : n/2 * (2*Real.log N+4) ≤ n*N * (Real.log N+2) := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ N by linarith)
      (mul_nonneg hn'.le (show 0 ≤ Real.log N+2 by linarith))
    nlinarith
  apply (div_le_iff₀ (mul_pos hn' hN')).mpr
  rw [abs_le, hGM]
  constructor <;> nlinarith [mul_nonneg (mul_nonneg hn'.le hN'.le)
    (show 0 ≤ Real.log N by linarith)]

end OnePlusThree

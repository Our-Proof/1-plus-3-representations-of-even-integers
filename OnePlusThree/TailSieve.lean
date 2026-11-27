module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace OnePlusThree

/-- The auxiliary upper-sieve cutoff for level `D / q` in §5. -/
noncomputable def tailUpperCutoff (z level : ℝ) : ℝ :=
  min z (level ^ (4 / 23 : ℝ))

/-- The lower level and its sieve parameter at the exponents in (5.1). -/
theorem tail_lower_level {N : ℝ} (hN : 1 < N) :
    (N ^ (3 / 50 : ℝ)) ^ (2 : ℕ) ≤ N ^ (47 / 100 : ℝ) ∧
    Real.log (N ^ (47 / 100 : ℝ)) / Real.log (N ^ (3 / 50 : ℝ)) = 47 / 6 := by
  have hpos : 0 < N := lt_trans zero_lt_one hN
  constructor
  · calc
      _ = N ^ ((3 / 50 : ℝ) * (2 : ℕ)) := by
        rw [Real.rpow_mul hpos.le, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num)
  · rw [Real.log_rpow hpos, Real.log_rpow hpos]
    field_simp [(Real.log_pos hN).ne']
    ring

/-- Every middle prime gives a positive logarithmic level. -/
theorem tail_middle_prime_level {N q : ℝ} (hN : 1 < N) (hqpos : 0 < q)
    (hq : q ≤ N ^ (17 / 40 : ℝ)) : 1 < N ^ (47 / 100 : ℝ) / q := by
  apply (lt_div_iff₀ hqpos).2
  simpa only [one_mul] using
    hq.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hN (show (17 / 40 : ℝ) < 47 / 100 by norm_num))

/-- The truncated cutoff is admissible and gives a sieve parameter at least 23/4. -/
theorem tail_upper_level {z level : ℝ} (hz : 1 < z) (hl : 1 < level) :
    1 < tailUpperCutoff z level ∧ tailUpperCutoff z level ≤ z ∧
    tailUpperCutoff z level ≤ level ∧
    23 / 4 ≤ Real.log level / Real.log (tailUpperCutoff z level) := by
  have hone : 1 < tailUpperCutoff z level :=
    lt_min hz (Real.one_lt_rpow hl (by norm_num))
  have hpower : tailUpperCutoff z level ≤ level ^ (4 / 23 : ℝ) := min_le_right _ _
  refine ⟨hone, min_le_left _ _, ?_, ?_⟩
  · exact hpower.trans (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hl.le (show (4 / 23 : ℝ) ≤ 1 by norm_num))
  · apply (le_div_iff₀ (Real.log_pos hone)).2
    have hlog := Real.log_le_log (lt_trans zero_lt_one hone) hpower
    rw [Real.log_rpow (lt_trans zero_lt_one hl)] at hlog
    linarith

/-- The logarithmic ratio in (5.4), including the branch where the cutoff
does not change. -/
theorem tail_cutoff_log_ratio {z level : ℝ} (hz : 1 < z) (hl : 1 < level) :
    Real.log z / Real.log (tailUpperCutoff z level) =
      max 1 ((23 / 4) * Real.log z / Real.log level) := by
  have hzpos := lt_trans zero_lt_one hz
  have hlpos := lt_trans zero_lt_one hl
  have hloglevel := Real.log_pos hl
  by_cases h : z ≤ level ^ (4 / 23 : ℝ)
  · have hlog := Real.log_le_log hzpos h
    rw [Real.log_rpow hlpos] at hlog
    have hratio : 23 / 4 * Real.log z / Real.log level ≤ 1 := by
      apply (div_le_iff₀ hloglevel).2
      linarith
    rw [tailUpperCutoff, min_eq_left h, div_self (Real.log_pos hz).ne', max_eq_left hratio]
  · have hcut : level ^ (4 / 23 : ℝ) ≤ z := le_of_lt (lt_of_not_ge h)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hlpos _) hcut
    rw [Real.log_rpow hlpos] at hlog
    have hratio : 1 ≤ 23 / 4 * Real.log z / Real.log level := by
      apply (le_div_iff₀ hloglevel).2
      linarith
    rw [tailUpperCutoff, min_eq_right hcut, Real.log_rpow hlpos, max_eq_right hratio]
    field_simp [hloglevel.ne']

/-- Re-express the variable part of the volume ratio in terms of x=log q/log N. -/
theorem tail_prime_log_ratio {N q : ℝ} (hN : 1 < N) (hqpos : 0 < q)
    (hq : q ≤ N ^ (17 / 40 : ℝ)) :
    Real.log (N ^ (3 / 50 : ℝ)) /
        Real.log (tailUpperCutoff (N ^ (3 / 50 : ℝ)) (N ^ (47 / 100 : ℝ) / q)) =
      max 1 ((23 / 4) * (3 / 50) / (47 / 100 - Real.log q / Real.log N)) := by
  have hpos := lt_trans zero_lt_one hN
  have hlog := Real.log_pos hN
  have hlevel := tail_middle_prime_level hN hqpos hq
  rw [tail_cutoff_log_ratio (Real.one_lt_rpow hN (by norm_num)) hlevel,
    Real.log_rpow hpos, Real.log_div (Real.rpow_pos_of_pos hpos _).ne' hqpos.ne',
    Real.log_rpow hpos]
  apply congrArg (max (1 : ℝ))
  have hnorm : (47 / 100 : ℝ) - Real.log q / Real.log N =
      (47 / 100 * Real.log N - Real.log q) / Real.log N := by
    field_simp [hlog.ne']
  rw [hnorm, div_div_eq_mul_div]
  ring

/-- Both branches of the auxiliary cutoff exceed the threshold of the product
condition. Only the scalar endpoint input log 320 < 6 is used. -/
theorem tail_upper_cutoff_above_threshold {N q : ℝ} (hN : 1 < N)
    (hlarge : 12000 ≤ Real.log N) (hqpos : 0 < q) (hq : q ≤ N ^ (17 / 40 : ℝ))
    (hthreshold : Real.log 320 < 6) :
    320 < tailUpperCutoff (N ^ (3 / 50 : ℝ)) (N ^ (47 / 100 : ℝ) / q) := by
  have hpos := lt_trans zero_lt_one hN
  have hlevel := div_pos (Real.rpow_pos_of_pos hpos (47 / 100 : ℝ)) hqpos
  have hlogq := Real.log_le_log hqpos hq
  rw [Real.log_rpow hpos] at hlogq
  apply lt_min
  · apply (Real.log_lt_log_iff (by norm_num) (Real.rpow_pos_of_pos hpos _)).1
    rw [Real.log_rpow hpos]
    linarith
  · apply (Real.log_lt_log_iff (by norm_num) (Real.rpow_pos_of_pos hlevel _)).1
    rw [Real.log_rpow hlevel, Real.log_div (Real.rpow_pos_of_pos hpos _).ne' hqpos.ne',
      Real.log_rpow hpos]
    linarith

/-- The total modulus level is in the range of the progression estimate. -/
theorem tail_modulus_level {N Q₀ : ℝ} (hN : 0 < N) (hl : 12000 ≤ Real.log N)
    (hQ : 0 < Q₀) (hlogQ : Real.log Q₀ ≤ 299.303610519) :
    Q₀ * N ^ (47 / 100 : ℝ) ≤ Real.sqrt N := by
  apply (Real.log_le_log_iff (mul_pos hQ (Real.rpow_pos_of_pos hN _))
    (Real.sqrt_pos.2 hN)).1
  rw [Real.log_mul hQ.ne' (Real.rpow_pos_of_pos hN _).ne', Real.log_rpow hN,
    Real.log_sqrt hN.le]
  linarith

/-- The elementary branch of the linear-sieve error function used above 3. -/
noncomputable def tailSieveDecay (s : ℝ) : ℝ := 3 * Real.exp (-s) / s

theorem tail_sieve_decay_le {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    tailSieveDecay s ≤ tailSieveDecay r := by
  unfold tailSieveDecay
  calc
    _ ≤ 3 * Real.exp (-r) / s := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hrs)) (by norm_num))
      (hr.le.trans hrs)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hr hrs

/-- Sifted mass for the odd primes strictly below the cutoff, with finite
nonnegative weights. The divisibility test also works at sequence value zero. -/
noncomputable def tailSift {ι : Type*} (indices : Finset ι) (value : ι → ℕ)
    (weight : ι → ℝ) (v : ℝ) : ℝ := by
  classical
  exact ∑ i ∈ indices.filter (fun i => ∀ p : ℕ, p.Prime → p ≠ 2 →
    (p : ℝ) < v → ¬ p ∣ value i), weight i

theorem tail_sift_antitone {ι : Type*} (indices : Finset ι) (value : ι → ℕ)
    (weight : ι → ℝ) (hweight : ∀ i ∈ indices, 0 ≤ weight i) :
    Antitone (tailSift indices value weight) := by
  classical
  intro u v huv
  unfold tailSift
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, fun p hp hodd hsmall => hi.2 p hp hodd (hsmall.trans_le huv)⟩
  · intro i hi _
    exact hweight i (Finset.mem_filter.mp hi).1

/-- Apply the cited lower sieve at its admissible level and replace f(s)
by f(4). The remaining term in the inequality is the cited remainder sum. -/
theorem tail_apply_lower_sieve {N errorFactor volumeMass sift remainder : ℝ}
    (f : ℝ → ℝ) (hN : 1 < N) (hf : MonotoneOn f (Set.Ici 2))
    (hvol : 0 ≤ volumeMass)
    (bjs : (N ^ (3 / 50 : ℝ)) ^ (2 : ℕ) ≤ N ^ (47 / 100 : ℝ) →
      (f (Real.log (N ^ (47 / 100 : ℝ)) / Real.log (N ^ (3 / 50 : ℝ))) -
       errorFactor * tailSieveDecay (Real.log (N ^ (47 / 100 : ℝ)) /
         Real.log (N ^ (3 / 50 : ℝ)))) * volumeMass - remainder ≤ sift) :
    (f 4 - errorFactor * tailSieveDecay (47 / 6)) * volumeMass - remainder ≤ sift := by
  obtain ⟨hlevel, hs⟩ := tail_lower_level hN
  have h := bjs hlevel
  rw [hs] at h
  have hcoeff : f 4 ≤ f (47 / 6) := hf (by norm_num) (by norm_num) (by norm_num)
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_right
    (sub_le_sub_right hcoeff _) hvol) _).trans h

/-- Apply the cited upper sieve to the relaxed cutoff and then transfer its
coefficient to F(4) plus the elementary error at 23/4. -/
theorem tail_apply_upper_sieve {z level errorFactor volumeMass remainder : ℝ}
    (F sift : ℝ → ℝ) (hz : 1 < z) (hl : 1 < level)
    (hF : AntitoneOn F (Set.Ici 2)) (hsift : Antitone sift)
    (herr : 0 ≤ errorFactor) (hvol : 0 ≤ volumeMass)
    (bjs : 1 < tailUpperCutoff z level → tailUpperCutoff z level ≤ level →
      sift (tailUpperCutoff z level) ≤
        (F (Real.log level / Real.log (tailUpperCutoff z level)) +
         errorFactor * tailSieveDecay (Real.log level / Real.log (tailUpperCutoff z level))) *
         volumeMass + remainder) :
    sift z ≤ (F 4 + errorFactor * tailSieveDecay (23 / 4)) * volumeMass + remainder := by
  obtain ⟨hone, hzq, hlevel, hs⟩ := tail_upper_level hz hl
  have hs4 : 4 ≤ Real.log level / Real.log (tailUpperCutoff z level) := by linarith
  have hcoeff := hF (show (4 : ℝ) ∈ Set.Ici 2 by norm_num)
    (show Real.log level / Real.log (tailUpperCutoff z level) ∈ Set.Ici 2 from
       (show (2 : ℝ) ≤ 4 by norm_num).trans hs4) hs4
  exact ((hsift hzq).trans (bjs hone hlevel)).trans
    (add_le_add (mul_le_mul_of_nonneg_right
      (add_le_add hcoeff (mul_le_mul_of_nonneg_left (tail_sieve_decay_le (by norm_num) hs) herr))
      hvol) (le_refl remainder))

end OnePlusThree

import OnePlusThree.Product
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace OnePlusThree

noncomputable abbrev r3BlockRight (s : ℝ) (j : ℕ) : ℝ := s/3^j
noncomputable abbrev r3BlockLeft (s : ℝ) (j : ℕ) : ℝ :=
  max (Real.log 41) (r3BlockRight s (j+1))

/-- Keeping empty blocks at the end leaves the Bonferroni weights unchanged
and avoids introducing a logarithm base 3 at the sieve threshold. -/
noncomputable abbrev r3BlockCount (s : ℝ) : ℕ := ⌈s⌉₊ + 2

noncomputable def r3GeometricBlock (s : ℝ) (j : ℕ) : Finset ℕ :=
  oddPrimesBefore (Real.exp (r3BlockRight s j)) \ oddPrimesBefore (Real.exp (r3BlockLeft s j))

noncomputable def r3ChosenBlocks (s : ℝ) : List (List ℕ × ℕ) :=
  (List.range (r3BlockCount s)).map fun j => ((r3GeometricBlock s j).sort (· ≥ ·), 2+j/2)

theorem r3BlockRight_succ (s : ℝ) (j : ℕ) :
    r3BlockRight s (j+1) = r3BlockRight s j / 3 := by
  simp only [r3BlockRight, pow_succ, div_div]

theorem r3BlockRight_antitone {s : ℝ} (hs : 0 ≤ s) : Antitone (r3BlockRight s) := by
  intro j k hj
  exact div_le_div_of_nonneg_left hs (by positivity) (pow_le_pow_right₀ (by norm_num) hj)

theorem r3BlockRight_final (s : ℝ) :
    r3BlockRight s (r3BlockCount s) ≤ Real.log 41 := by
  have hp (j : ℕ) : (j : ℝ)+1 ≤ 3^j := by
    induction j with
    | zero => norm_num
    | succ j h =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have ht : 1 ≤ Real.log (41:ℝ) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<4) (by norm_num : (4:ℝ)≤41)
    rw [Real.log_four_eq] at h
    linarith [Real.log_two_gt_d9]
  have hs := Nat.le_ceil s
  apply le_trans _ ht
  apply (div_le_one (by positivity : (0:ℝ)<3^(r3BlockCount s))).mpr
  apply le_trans _ (hp _)
  simp only [r3BlockCount, Nat.cast_add, Nat.cast_ofNat]
  linarith

theorem mem_r3GeometricBlock {s : ℝ} {j p : ℕ} :
    p ∈ r3GeometricBlock s j ↔
      p.Prime ∧ 3 ≤ p ∧ Real.exp (r3BlockLeft s j) ≤ (p : ℝ) ∧
        (p : ℝ) < Real.exp (r3BlockRight s j) := by
  simp only [r3GeometricBlock, Finset.mem_sdiff, mem_oddPrimesBefore]
  constructor
  · rintro ⟨⟨hr,hp,h3⟩,hn⟩
    exact ⟨hp,h3,le_of_not_gt (fun h => hn ⟨h,hp,h3⟩),hr⟩
  · rintro ⟨hp,h3,hl,hr⟩
    exact ⟨⟨hr,hp,h3⟩,fun h => hl.not_gt h.1⟩

theorem r3GeometricBlock_empty {s : ℝ} {j : ℕ} (h : r3BlockRight s j ≤ Real.log 41) :
    r3GeometricBlock s j = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨_,_,hl,hr⟩ := mem_r3GeometricBlock.mp hp
  exact (Real.exp_le_exp.mpr (h.trans (le_max_left _ _))).not_gt (hl.trans_lt hr)

theorem r3GeometricBlock_prime_bound {s : ℝ} {j p : ℕ} (hp : p ∈ r3GeometricBlock s j) :
    41 ≤ p := by
  have h := (Real.exp_le_exp.mpr (le_max_left (Real.log 41) (r3BlockRight s (j+1)))).trans
    (mem_r3GeometricBlock.mp hp).2.2.1
  rw [Real.exp_log (by norm_num)] at h
  exact_mod_cast h

theorem r3BlockRight_le_three_left (s : ℝ) (j : ℕ) :
    r3BlockRight s j ≤ 3*r3BlockLeft s j := by
  have h : r3BlockRight s j / 3 ≤ r3BlockLeft s j := by
    rw [← r3BlockRight_succ]
    exact le_max_right _ _
  exact (div_le_iff₀' (by norm_num)).mp h

end OnePlusThree

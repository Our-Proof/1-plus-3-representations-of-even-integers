import OnePlusThree.Moments

open scoped BigOperators
namespace OnePlusThree

noncomputable def r3Bonferroni (s : Finset ℕ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => r3Bonferroni s g k + (-1 : ℝ)^(k+1)*rosserMoment s g (k+1)

noncomputable def r3SieveVolume (s : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∏ p ∈ s, (1-g p)

theorem r3Bonferroni_insert {p : ℕ} (s : Finset ℕ) (g : ℕ → ℝ) (hp : p ∉ s) (k : ℕ) :
    r3Bonferroni (insert p s) g (k+1) = r3Bonferroni s g (k+1) - g p * r3Bonferroni s g k := by
  induction k with
  | zero =>
    simp [r3Bonferroni, Finset.sum_insert hp, hp]
    ring
  | succ k ih =>
    rw [r3Bonferroni, ih, rosserMoment_insert _ _ hp]
    have hnext : r3Bonferroni s g (k+1+1) = r3Bonferroni s g (k+1) +
        (-1:ℝ)^(k+1+1)*rosserMoment s g (k+1+1) := rfl
    have hprev : r3Bonferroni s g (k+1) = r3Bonferroni s g k +
        (-1:ℝ)^(k+1)*rosserMoment s g (k+1) := rfl
    rw [hnext, hprev]
    rw [pow_succ _ (k+1)]
    ring

@[simp] theorem r3Bonferroni_empty (g : ℕ → ℝ) (k : ℕ) : r3Bonferroni ∅ g k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : (∅ : Finset ℕ).powersetCard (k+1) = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
    simp [r3Bonferroni, rosserMoment, he, ih]

theorem r3Bonferroni_sandwich (s : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1)
    (t : ℕ) : r3Bonferroni s g (2*t+1) ≤ r3SieveVolume s g ∧
    r3SieveVolume s g ≤ r3Bonferroni s g (2*t) := by
  induction s using Finset.induction_on generalizing t with
  | empty => simp [r3Bonferroni_empty, r3SieveVolume]
  | @insert p s hp ih =>
    have ht : ∀ q ∈ s, 0 ≤ g q ∧ g q ≤ 1 := fun q hq => hg q (Finset.mem_insert_of_mem hq)
    have hvol : r3SieveVolume (insert p s) g = (1-g p)*r3SieveVolume s g :=
      Finset.prod_insert hp
    have hgp := hg p (Finset.mem_insert_self p s)
    obtain ⟨hl,hu⟩ := ih ht t
    rw [hvol, r3Bonferroni_insert s g hp]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hu hgp.1]
    · cases t with
      | zero =>
        change (1-g p)*r3SieveVolume s g ≤ 1
        have hv : 0 ≤ r3SieveVolume s g := Finset.prod_nonneg fun q hq => sub_nonneg.mpr (ht q hq).2
        change r3SieveVolume s g ≤ 1 at hu
        nlinarith [mul_nonneg hgp.1 hv]
      | succ t =>
        have h₁ : 2*(t+1) = (2*t+1)+1 := by omega
        rw [h₁, r3Bonferroni_insert s g hp]
        rw [h₁] at hu
        nlinarith [mul_le_mul_of_nonneg_left (ih ht t).1 hgp.1]

noncomputable def r3UpperDeficit (s : Finset ℕ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  r3Bonferroni s g (2*t) / r3SieveVolume s g - 1

noncomputable def r3LowerDeficit (s : Finset ℕ) (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  1 - r3Bonferroni s g (2*t+1) / r3SieveVolume s g

private theorem r3Even_step (s : Finset ℕ) (g : ℕ → ℝ) (t : ℕ) :
    r3Bonferroni s g (2*t+1) = r3Bonferroni s g (2*t) - rosserMoment s g (2*t+1) := by
  simp [r3Bonferroni, pow_succ, pow_mul, sub_eq_add_neg]

private theorem r3Odd_step (s : Finset ℕ) (g : ℕ → ℝ) (t : ℕ) :
    r3Bonferroni s g (2*(t+1)) = r3Bonferroni s g (2*t+1) + rosserMoment s g (2*t+2) := by
  rw [show 2*(t+1) = (2*t+1)+1 by omega, r3Bonferroni]
  simp [pow_succ, pow_mul]

/-- The leading-moment and the sharper three-moment truncation errors. -/
theorem r3Bonferroni_errors (s : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1)
    (t : ℕ) :
    r3Bonferroni s g (2*t) - r3SieveVolume s g ≤ rosserMoment s g (2*t+1) ∧
    r3SieveVolume s g - r3Bonferroni s g (2*t+1) ≤ rosserMoment s g (2*t+2) ∧
    r3Bonferroni s g (2*t) - r3SieveVolume s g ≤ rosserMoment s g (2*t+1) -
      rosserMoment s g (2*t+2) + rosserMoment s g (2*t+3) ∧
    r3SieveVolume s g - r3Bonferroni s g (2*t+1) ≤ rosserMoment s g (2*t+2) -
      rosserMoment s g (2*t+3) + rosserMoment s g (2*t+4) := by
  have h1 := r3Bonferroni_sandwich s g hg t
  have h2 := r3Bonferroni_sandwich s g hg (t+1)
  have h3 := r3Bonferroni_sandwich s g hg (t+2)
  have a := r3Even_step s g t
  have b := r3Odd_step s g t
  have c := r3Even_step s g (t+1)
  have d := r3Odd_step s g (t+1)
  simp only [Nat.mul_add, Nat.mul_one, Nat.reduceMul, Nat.add_assoc, Nat.reduceAdd] at *
  exact ⟨by linarith [h1.1], by linarith [h2.2], by linarith [h2.1], by linarith [h3.2]⟩

end OnePlusThree

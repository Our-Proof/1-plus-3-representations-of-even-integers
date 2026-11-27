module

public import OnePlusThree.Product
public import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

open scoped BigOperators Topology
open Filter

namespace OnePlusThree

noncomputable def primesThroughReal (x : ℝ) : Finset ℕ :=
  (Finset.range (⌈x⌉₊ + 1)).filter fun p => (p : ℝ) ≤ x ∧ p.Prime

theorem mem_primesThroughReal {p : ℕ} {x : ℝ} :
    p ∈ primesThroughReal x ↔ (p : ℝ) ≤ x ∧ p.Prime := by
  simp only [primesThroughReal, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · exact And.right
  · intro h
    exact ⟨by exact_mod_cast (h.1.trans (Nat.le_ceil x)), h⟩

noncomputable def primeBinIco (u v : ℝ) : Finset ℕ :=
  allPrimesBefore (Real.exp v) \ allPrimesBefore (Real.exp u)

noncomputable def primeBinIoc (u v : ℝ) : Finset ℕ :=
  primesThroughReal (Real.exp v) \ primesThroughReal (Real.exp u)

theorem mem_primeBinIco {p : ℕ} {u v : ℝ} :
    p ∈ primeBinIco u v ↔ p.Prime ∧ Real.exp u ≤ (p : ℝ) ∧ (p : ℝ) < Real.exp v := by
  simp only [primeBinIco, Finset.mem_sdiff, mem_allPrimesBefore]
  constructor
  · rintro ⟨⟨hv, hp⟩, hu⟩
    exact ⟨hp, le_of_not_gt (fun h => hu ⟨h, hp⟩), hv⟩
  · rintro ⟨hp, hu, hv⟩
    exact ⟨⟨hv, hp⟩, fun h => hu.not_gt h.1⟩

theorem mem_primeBinIoc {p : ℕ} {u v : ℝ} :
    p ∈ primeBinIoc u v ↔ p.Prime ∧ Real.exp u < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp v := by
  simp only [primeBinIoc, Finset.mem_sdiff, mem_primesThroughReal]
  constructor
  · rintro ⟨⟨hv, hp⟩, hu⟩
    exact ⟨hp, lt_of_not_ge (fun h => hu ⟨h, hp⟩), hv⟩
  · rintro ⟨hp, hu, hv⟩
    exact ⟨⟨hv, hp⟩, fun h => hu.not_ge h.1⟩

theorem mem_primeBinIco_scaled {p : ℕ} {a b L : ℝ} (hL : 0 < L) :
    p ∈ primeBinIco (a * L) (b * L) ↔
      p.Prime ∧ a ≤ Real.log (p : ℝ) / L ∧ Real.log (p : ℝ) / L < b := by
  rw [mem_primeBinIco]
  constructor <;> rintro ⟨hp, h₁, h₂⟩
  · have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    exact ⟨hp, (le_div_iff₀ hL).mpr ((Real.le_log_iff_exp_le hp').mpr h₁),
      (div_lt_iff₀ hL).mpr ((Real.log_lt_iff_lt_exp hp').mpr h₂)⟩
  · have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    exact ⟨hp, (Real.le_log_iff_exp_le hp').mp ((le_div_iff₀ hL).mp h₁),
      (Real.log_lt_iff_lt_exp hp').mp ((div_lt_iff₀ hL).mp h₂)⟩

noncomputable def primeBinRho (u : ℝ) : ℝ := 0.12 * u * Real.exp (-u / 2)

/-- The single-cutoff Lee--Nosal reciprocal-prime estimate, weakened to the
coefficient 0.12 on logarithmic cutoffs at least 18. -/
def LeeNosalReciprocal (M : ℝ) : Prop :=
  ∀ t : ℝ, 18 ≤ t →
    |(∑ p ∈ primesThroughReal (Real.exp t), 1 / (p : ℝ)) - (Real.log t + M)| ≤ primeBinRho t

/-- Just to the left of any fixed cutoff, the weak upper-endpoint prime set
stabilizes to the prime set with strict upper endpoint. -/
theorem primesThrough_eventually_before (t : ℝ) :
    ∀ᶠ s in 𝓝[<] t, primesThroughReal (Real.exp s) = allPrimesBefore (Real.exp t) := by
  have hsmall : ∀ᶠ s in 𝓝[<] t, ∀ p ∈ allPrimesBefore (Real.exp t), (p : ℝ) < Real.exp s := by
    apply (Filter.eventually_all_finset _).mpr
    intro p hp
    exact (Real.continuous_exp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Ioi_mem_nhds (mem_allPrimesBefore.mp hp).1)
  filter_upwards [hsmall, (Ioo_mem_nhdsLT (show t - 1 < t by linarith))] with s hs hst
  ext p
  constructor
  · intro hp
    obtain ⟨hp', hprime⟩ := mem_primesThroughReal.mp hp
    exact mem_allPrimesBefore.mpr ⟨hp'.trans_lt (Real.exp_lt_exp.mpr hst.2), hprime⟩
  · intro hp
    exact mem_primesThroughReal.mpr ⟨(hs p hp).le, (mem_allPrimesBefore.mp hp).2⟩

theorem leeNosal_left_limit {M t : ℝ} (lee : LeeNosalReciprocal M) (ht : 18 < t) :
    |(∑ p ∈ allPrimesBefore (Real.exp t), 1 / (p : ℝ)) - (Real.log t + M)| ≤ primeBinRho t := by
  have h₁ : ContinuousAt (fun s : ℝ => |(∑ p ∈ allPrimesBefore (Real.exp t), 1 / (p : ℝ)) -
      (Real.log s + M)|) t := by
    apply ContinuousAt.abs
    exact continuousAt_const.sub ((Real.continuousAt_log (by linarith)).add continuousAt_const)
  have h₂ : ContinuousAt primeBinRho t := by unfold primeBinRho; fun_prop
  apply le_of_tendsto_of_tendsto (b := 𝓝[<] t) (h₁.tendsto.mono_left nhdsWithin_le_nhds)
    (h₂.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [primesThrough_eventually_before t, Ioo_mem_nhdsLT ht] with s hprime hs
  rw [← hprime]
  exact lee s hs.1.le

theorem primeBinRho_antitone {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    primeBinRho y ≤ primeBinRho x := by
  have h := Real.add_one_le_exp ((y - x) / 2)
  have h₁ : y ≤ x * Real.exp ((y - x) / 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ x by linarith),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hxy)]
  unfold primeBinRho
  rw [show -x / 2 = -y / 2 + (y - x) / 2 by ring, Real.exp_add]
  nlinarith [mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-y / 2)).le]

/-- Exact finite telescoping comparison converting the ordinary reciprocal
prime weights to g(p), valid also when exp(u) is itself prime. -/
theorem reciprocal_sieve_bin_bounds (s : Finset ℕ) {A : ℝ} (hA : 1 < A)
    (hs : ∀ p ∈ s, A ≤ (p : ℝ)) :
    (∑ p ∈ s, 1 / (p : ℝ)) ≤ (∑ p ∈ s, 1 / ((p : ℝ)-1)) ∧
    (∑ p ∈ s, 1 / ((p : ℝ)-1)) ≤ (∑ p ∈ s, 1 / (p : ℝ)) + 1 / (A-1) := by
  have hk : ∀ p ∈ s, ⌈A⌉₊ ≤ p := fun p hp => Nat.ceil_le.mpr (hs p hp)
  let K := max ⌈A⌉₊ (s.sup id + 1)
  have hK : ⌈A⌉₊ ≤ K := le_max_left _ _
  have hsub : s ⊆ Finset.Ico ⌈A⌉₊ K := by
    intro p hp
    exact Finset.mem_Ico.mpr ⟨hk p hp,
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hp)) (le_max_right _ _)⟩
  have hstep (p : ℕ) (hp : A ≤ (p : ℝ)) :
      1 / (p : ℝ) ≤ 1 / ((p : ℝ)-1) := by
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have heq (p : ℕ) : 1 / ((p : ℝ)-1) - 1 / (p : ℝ) =
      (-(1 / (((p+1 : ℕ) : ℝ)-1))) - (-(1 / ((p : ℝ)-1))) := by push_cast; ring
  refine ⟨Finset.sum_le_sum fun p hp => hstep p (hs p hp), ?_⟩
  apply sub_le_iff_le_add'.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ Finset.Ico ⌈A⌉₊ K, (1 / ((p : ℝ)-1) - 1/(p : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      have hp' := (Finset.mem_Ico.mp hp).1
      exact sub_nonneg.mpr (hstep p (Nat.ceil_le.mp hp'))
    _ = -(1 / ((K : ℝ) - 1)) - (-(1 / ((⌈A⌉₊ : ℝ) - 1))) := by
      simp_rw [heq]
      exact Finset.sum_Ico_sub (fun p : ℕ => -(1 / ((p : ℝ)-1))) hK
    _ ≤ _ := by
      have hceil := Nat.le_ceil A
      have hK' : (⌈A⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hnonneg := one_div_nonneg.mpr (show (0 : ℝ) ≤ K - 1 by linarith)
      have hden := one_div_le_one_div_of_le (show 0 < A - 1 by linarith)
        (show A - 1 ≤ (⌈A⌉₊ : ℝ) - 1 by linarith)
      linarith

theorem finite_prime_bin_mass {M u v : ℝ} (lee : LeeNosalReciprocal M)
    (hu : 18 ≤ u) (huv : u ≤ v) :
    Real.log (v/u) - primeBinRho u - primeBinRho v ≤
      (∑ p ∈ primeBinIoc u v, 1 / ((p : ℝ)-1)) ∧
    (∑ p ∈ primeBinIoc u v, 1 / ((p : ℝ)-1)) ≤
      Real.log (v/u) + primeBinRho u + primeBinRho v + 1/(Real.exp u-1) := by
  have hsub : primesThroughReal (Real.exp u) ⊆ primesThroughReal (Real.exp v) := by
    intro p hp
    exact mem_primesThroughReal.mpr ⟨(mem_primesThroughReal.mp hp).1.trans (Real.exp_le_exp.mpr huv),
      (mem_primesThroughReal.mp hp).2⟩
  have hsplit : (∑ p ∈ primeBinIoc u v, 1 / (p : ℝ)) =
      (∑ p ∈ primesThroughReal (Real.exp v), 1/(p:ℝ)) -
      (∑ p ∈ primesThroughReal (Real.exp u), 1/(p:ℝ)) := Finset.sum_sdiff_eq_sub hsub
  have hg := reciprocal_sieve_bin_bounds (primeBinIoc u v)
    (Real.one_lt_exp_iff.mpr (show 0 < u by linarith)) (fun _ hp => (mem_primeBinIoc.mp hp).2.1.le)
  have h₁ := abs_le.mp (lee u hu)
  have h₂ := abs_le.mp (lee v (hu.trans huv))
  rw [Real.log_div (by linarith) (by linarith)]
  constructor <;> linarith [hg.1, hg.2, h₁.1, h₁.2, h₂.1, h₂.2]

theorem finite_prime_bin_max_weight {p : ℕ} {u v : ℝ}
    (hu : 0 < u) (hp : p ∈ primeBinIoc u v) :
    1 / ((p : ℝ) - 1) ≤ 1 / (Real.exp u - 1) := by
  apply one_div_le_one_div_of_le (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))
  exact sub_le_sub_right (mem_primeBinIoc.mp hp).2.1.le 1

/-- The explicit theta estimate in logarithmic coordinates at the two
endpoints gives the prime-count input for a finite cost interval. -/
theorem finite_prime_bin_count {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (thetaLower : |(∑ p ∈ primesThroughReal (Real.exp u), Real.log p) - Real.exp u| ≤
      u ^ 2 * Real.exp (u / 2) / 25)
    (thetaUpper : |(∑ p ∈ primesThroughReal (Real.exp v), Real.log p) - Real.exp v| ≤
      v ^ 2 * Real.exp (v / 2) / 25) :
    ((primeBinIoc u v).card : ℝ) ≤
      (Real.exp v - Real.exp u + (v ^ 2 * Real.exp (v / 2) + u ^ 2 * Real.exp (u / 2)) / 25) / u := by
  have hsub : primesThroughReal (Real.exp u) ⊆ primesThroughReal (Real.exp v) := by
    intro p hp
    exact mem_primesThroughReal.mpr ⟨(mem_primesThroughReal.mp hp).1.trans (Real.exp_le_exp.mpr huv),
      (mem_primesThroughReal.mp hp).2⟩
  have hsplit : (∑ p ∈ primeBinIoc u v, Real.log p) =
      (∑ p ∈ primesThroughReal (Real.exp v), Real.log p) -
      (∑ p ∈ primesThroughReal (Real.exp u), Real.log p) := Finset.sum_sdiff_eq_sub hsub
  have hc : (∑ _p ∈ primeBinIoc u v, u) ≤ ∑ p ∈ primeBinIoc u v, Real.log p := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hprime, hpu, _⟩ := mem_primeBinIoc.mp hp
    exact ((Real.le_log_iff_exp_le (show (0:ℝ) < p by exact_mod_cast hprime.pos)).mpr hpu.le)
  simp only [Finset.sum_const, nsmul_eq_mul] at hc
  apply (le_div_iff₀ hu).mpr
  linarith [(abs_le.mp thetaLower).1, (abs_le.mp thetaUpper).2]

theorem tail_prime_bin_mass {M a b L L₀ : ℝ} (lee : LeeNosalReciprocal M)
    (ha : 0 < a) (hab : a ≤ b) (hstart : 18 < a*L₀) (hL : L₀ ≤ L) :
    (∑ p ∈ primeBinIco (a*L) (b*L), 1/((p:ℝ)-1)) ≤
      Real.log (b/a) + primeBinRho (a*L₀) + primeBinRho (b*L₀) + 1/(Real.exp (a*L₀)-1) := by
  have hL₀ : 0 < L₀ := pos_of_mul_pos_right (by linarith : 0 < a*L₀) ha.le
  have hL' := hL₀.trans_le hL
  have hb := ha.trans_le hab
  have haL := mul_le_mul_of_nonneg_left hL ha.le
  have hbL := mul_le_mul_of_nonneg_left hL hb.le
  have habL := mul_le_mul_of_nonneg_right hab hL'.le
  have habL₀ := mul_le_mul_of_nonneg_right hab hL₀.le
  have hsub : allPrimesBefore (Real.exp (a*L)) ⊆ allPrimesBefore (Real.exp (b*L)) := by
    intro p hp
    exact mem_allPrimesBefore.mpr ⟨(mem_allPrimesBefore.mp hp).1.trans_le (Real.exp_le_exp.mpr habL),
      (mem_allPrimesBefore.mp hp).2⟩
  have hsplit : (∑ p ∈ primeBinIco (a*L) (b*L), 1 / (p : ℝ)) =
      (∑ p ∈ allPrimesBefore (Real.exp (b*L)), 1/(p:ℝ)) -
      (∑ p ∈ allPrimesBefore (Real.exp (a*L)), 1/(p:ℝ)) := Finset.sum_sdiff_eq_sub hsub
  have hg := (reciprocal_sieve_bin_bounds (primeBinIco (a*L) (b*L)) (Real.one_lt_exp_iff.mpr (mul_pos ha hL'))
    (fun _ hp => (mem_primeBinIco.mp hp).2.1)).2
  have h₁ := (abs_le.mp (leeNosal_left_limit lee (hstart.trans_le haL))).1
  have h₂ := (abs_le.mp (leeNosal_left_limit lee (hstart.trans_le (haL.trans habL)))).2
  have hr₁ := primeBinRho_antitone (show 2 ≤ a * L₀ by linarith) haL
  have hr₂ := primeBinRho_antitone (show 2 ≤ b * L₀ by linarith) hbL
  have hden := one_div_le_one_div_of_le (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha hL₀)))
    (sub_le_sub_right (Real.exp_le_exp.mpr haL) 1)
  rw [Real.log_mul hb.ne' hL'.ne'] at h₂
  rw [Real.log_mul ha.ne' hL'.ne'] at h₁
  rw [Real.log_div hb.ne' ha.ne']
  linarith

end OnePlusThree

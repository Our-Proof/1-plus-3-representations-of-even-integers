module
public import OnePlusThree.R3ZeroKernel
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
public section

namespace OnePlusThree

private noncomputable def reciprocalSum {ι : Type*} (I : Finset ι) (ρ : ι → ℂ) (b : ℝ) :=
  ∑ i ∈ I, 1/((ρ i).im^2+b)

private theorem finite_kernel {ι : Type*} {Z : ℂ → ℂ} {ρ : ι → ℂ} {n D : ℝ}
    (src : R3CompletedZetaSource Z ρ n D) (hc : ∀ i, (ρ i).re = 1/2)
    (I : Finset ι) {w : ℝ} (hw : 1 < w) (hw' : w ≤ 3) :
    w * reciprocalSum I ρ ((w/2)^2) ≤ D-n/2+2/((1+w)/2)+2/((1+w)/2-1) := by
  obtain ⟨v,hv,hb⟩ := src.kernel_bound hc (s := (1+w)/2) (by linarith) (by linarith)
  rw [show (1+w)/2-1/2 = w/2 by ring] at hv
  have ht := hv.summable.sum_le_tsum I (fun i _ => by
    dsimp [r3PoissonKernel]
    positivity)
  rw [hv.tsum_eq] at ht
  apply le_trans _ (ht.trans hb)
  rw [reciprocalSum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  unfold r3PoissonKernel
  rw [add_comm ((ρ i).im^2), mul_one_div, show 2*(w/2)=w by ring]

private theorem large_kernel {ι : Type*} {Z : ℂ → ℂ} {ρ : ι → ℂ} {n D : ℝ}
    (src : R3CompletedZetaSource Z ρ n D) (hc : ∀ i, (ρ i).re=1/2)
    (hn : 1000 ≤ n) (I : Finset ι) {w c : ℝ} (hw : 1.01 ≤ w) (hw' : w ≤ 3)
    (hcoef : 1 ≤ c*w) (hc₀ : 0 ≤ c) :
    reciprocalSum I ρ ((w/2)^2) ≤ c*D := by
  have hh := finite_kernel src hc I (w := w) (by linarith) hw'
  have hA : 2/((1+w)/2) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hB : 2/((1+w)/2-1) ≤ 400 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hwD : w*reciprocalSum I ρ ((w/2)^2) ≤ D := by linarith
  have hpos : 0 ≤ reciprocalSum I ρ ((w/2)^2) := by unfold reciprocalSum; positivity
  nlinarith only [mul_le_mul_of_nonneg_left hwD hc₀,
    mul_le_mul_of_nonneg_right hcoef hpos]

theorem r3_large_degree_subsum {ι : Type*} {Z : ℂ → ℂ} {ρ : ι → ℂ} {n D : ℝ}
    (src : R3CompletedZetaSource Z ρ n D) (hc : ∀ i, (ρ i).re=1/2)
    (hn : 1000 ≤ n) (hD : 0 ≤ D) (I : Finset ι) :
    (∑ i ∈ I, 1/‖ρ i*(ρ i+1)‖) ≤ 0.5395*D := by
  have hs₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h₂₀ := Real.sqrt_nonneg 2
  have h₂₁ : 1.41 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h₂₂ : Real.sqrt 2 ≤ 1.415 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hm₀ : 0 ≤ 5-2*Real.sqrt 2 := by linarith
  have hp₀ : 0 ≤ 5+2*Real.sqrt 2 := by positivity
  have hm : 1.471 ≤ Real.sqrt (5-2*Real.sqrt 2) :=
    (Real.le_sqrt (by norm_num) hm₀).mpr (by linarith)
  have ho : 2.235 ≤ Real.sqrt 5 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hp : 2.795 ≤ Real.sqrt (5+2*Real.sqrt 2) :=
    (Real.le_sqrt (by norm_num) hp₀).mpr (by linarith)
  have HA := large_kernel src hc hn I (w := 1.01) (c := 1/1.01)
    le_rfl (by norm_num) (by norm_num) (by norm_num)
  have HB := large_kernel src hc hn I (w := Real.sqrt (5-2*Real.sqrt 2)) (c := 0.680)
    (by linarith) ((Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩) (by linarith) (by norm_num)
  have HC := large_kernel src hc hn I (w := Real.sqrt 5) (c := 0.448)
    (by linarith) ((Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩) (by linarith) (by norm_num)
  have HD := large_kernel src hc hn I (w := Real.sqrt (5+2*Real.sqrt 2)) (c := 0.358)
    (by linarith) ((Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩) (by linarith) (by norm_num)
  have HE := large_kernel src hc hn I (w := 3) (c := 1/3) (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hshift : reciprocalSum I ρ (1/4) ≤ 1.01^2*reciprocalSum I ρ ((1.01/2)^2) := by
    unfold reciprocalSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (ρ i).im]
  have hweights :
      (∑ i ∈ I, 1/‖ρ i*(ρ i+1)‖) ≤
      (reciprocalSum I ρ (1/4) + 2*reciprocalSum I ρ ((Real.sqrt (5-2*Real.sqrt 2)/2)^2) +
       2*reciprocalSum I ρ ((Real.sqrt 5/2)^2) + 2*reciprocalSum I ρ ((Real.sqrt (5+2*Real.sqrt 2)/2)^2) +
       reciprocalSum I ρ ((3/2)^2))/8 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
    simp only [reciprocalSum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [r3_norm_weight (hc i)]
    have hh := r3_eight_angle_weight (x := (ρ i).im^2+5/4) (a := Real.sqrt 2/2)
      (by nlinarith [sq_nonneg (ρ i).im]) (by nlinarith only [hs₂]) (by positivity)
    have hs := (le_div_iff₀ (by norm_num : (0 : ℝ)<8)).mp hh
    convert hs using 1
    simp only [div_pow, Real.sq_sqrt hm₀, Real.sq_sqrt hp₀,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    ring
  linarith only [hweights, hshift, HA, HB, HC, HD, HE, hD]

/-- Each odd prime power is at most the square of its totient.
Multiplicativity gives the stated estimate for every odd modulus. -/
theorem r3_odd_le_totient_sq (d : ℕ) (hd : Odd d) : d ≤ d.totient^2 := by
  revert hd
  refine Nat.recOnPosPrimePosCoprime (motive := fun d => Odd d → d ≤ d.totient^2) ?_ ?_ ?_ ?_ d
  · intro p k hp hk hodd
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have h₃ : 3 ≤ p := by
      by_contra! h
      have he : p = 2 := by have := hp.two_le; omega
      subst p
      rw [pow_succ] at hodd
      exact (by decide : ¬Odd (2 : ℕ)) (Nat.odd_mul.mp hodd).2
    rw [Nat.totient_prime_pow hp (Nat.succ_pos _), Nat.succ_sub_one, pow_succ]
    have hpos : 1 ≤ p^k := Nat.one_le_pow _ _ hp.pos
    have hunit : p ≤ (p-1)^2 := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le' h₃
      subst p
      simp
      nlinarith
    calc p^k*p ≤ p^k*((p-1)^2) := Nat.mul_le_mul_left _ hunit
      _ ≤ (p^k*(p-1))^2 := by
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_le_mul_left (p^k) hpos])
  · simp
  · simp
  · intro a b _ _ hab ha hb hodd
    rw [Nat.totient_mul hab, mul_pow]
    exact Nat.mul_le_mul (ha (Nat.odd_mul.mp hodd).1) (hb (Nat.odd_mul.mp hodd).2)

theorem r3_small_degree_subsum {ι : Type*} {Z : ℂ → ℂ} {ρ : ι → ℂ} {n D : ℝ}
    (src : R3CompletedZetaSource Z ρ n D) (hc : ∀ i, (ρ i).re=1/2) (I : Finset ι) :
    Real.sqrt 3 * (∑ i ∈ I, 1/‖ρ i*(ρ i+1)‖) ≤ D-n/2+4*Real.sqrt 3 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs₁ : 1 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have HE := finite_kernel src hc I (w := Real.sqrt 3) hs₁
    ((Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩)
  have hid : 2/((1+Real.sqrt 3)/2)+2/((1+Real.sqrt 3)/2-1) = 4*Real.sqrt 3 := by
    have ha : 2/((1+Real.sqrt 3)/2) = 2*(Real.sqrt 3-1) :=
      (div_eq_iff (by linarith)).mpr (by nlinarith only [hs])
    have hb : 2/((1+Real.sqrt 3)/2-1) = 2*(Real.sqrt 3+1) :=
      (div_eq_iff (by linarith)).mpr (by nlinarith only [hs])
    linarith only [ha,hb]
  have hb : (Real.sqrt 3/2)^2 = 3/4 := by rw [div_pow,hs]; norm_num
  rw [hb, add_assoc, hid] at HE
  apply le_trans _ HE
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  unfold reciprocalSum
  apply Finset.sum_le_sum
  intro i _
  rw [r3_norm_weight (hc i)]
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (ρ i).im]

/-- The manuscript's uniform bound for the absolute zero mass. This returns
convergence as well as the bound, with the critical line already transferred
from Dirichlet GRH and with the conductor-discriminant bound as input. -/
theorem r3_uniform_zero_mass {ι : Type*} {Z : ℂ → ℂ} {ρ : ι → ℂ} {d : ℕ} {D L : ℝ}
    (src : R3CompletedZetaSource Z ρ (d.totient : ℝ) D) (hc : ∀ i, (ρ i).re=1/2)
    (hodd : Odd d) (hD : 0 ≤ D) (hdisc : D ≤ (d.totient : ℝ)*Real.log d)
    (hlog : Real.log (d : ℝ) ≤ L/2) (hL : 42.83 ≤ L) :
    Summable (fun i => 1/‖ρ i*(ρ i+1)‖) ∧
    (∑' i, 1/‖ρ i*(ρ i+1)‖)/(d.totient : ℝ) ≤ 0.26975*L := by
  have hd : 0 < d := by obtain ⟨k,hk⟩ := hodd; omega
  have hn : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hfinite (I : Finset ι) :
      (∑ i ∈ I, 1/‖ρ i*(ρ i+1)‖) ≤ (0.26975*L)*(d.totient : ℝ) := by
    by_cases hbig : 1000 ≤ d.totient
    · have hh := r3_large_degree_subsum src hc (by exact_mod_cast hbig) hD I
      nlinarith only [hh,hdisc,mul_le_mul_of_nonneg_left hlog hn.le]
    · have hh := r3_small_degree_subsum src hc I
      have hs : (1.7 : ℝ) ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      have hs' : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
      have hspos : 0 < Real.sqrt 3 := by positivity
      by_cases hd₁ : d = 1
      · subst d
        simp only [Nat.totient_one, Nat.cast_one, Real.log_one, mul_zero, mul_one] at hdisc hh ⊢
        have hu : (∑ i ∈ I, 1/‖ρ i*(ρ i+1)‖) ≤ 4 :=
          (le_of_mul_le_mul_left (a := Real.sqrt 3) (by linarith only [hh,hdisc]) hspos)
        linarith
      · have hn₂ : 2 ≤ d.totient := by
          by_contra! h
          have hn₁ : d.totient = 1 := by have := Nat.totient_pos.mpr hd; omega
          rcases Nat.totient_eq_one_iff.mp hn₁ with h | h
          · contradiction
          · obtain ⟨k,hk⟩ := hodd
            omega
        have hn₂' : (2 : ℝ) ≤ d.totient := by exact_mod_cast hn₂
        have hd' : d ≤ 2^20 := by
          apply (r3_odd_le_totient_sq d hodd).trans
          exact (Nat.pow_le_pow_left (show d.totient ≤ 999 by omega) 2).trans (by decide)
        have hdlog := Real.log_le_log (by exact_mod_cast hd : 0 < (d : ℝ))
          (by exact_mod_cast hd' : (d : ℝ) ≤ 2^20)
        rw [Real.log_pow] at hdlog
        norm_num only [Nat.cast_ofNat] at hdlog
        have hl : Real.log (d : ℝ) ≤ 14 := by linarith [Real.log_two_lt_d9]
        have hu : (∑ i ∈ I, 1/‖ρ i*(ρ i+1)‖) ≤ 11*(d.totient : ℝ) := by
          apply le_of_mul_le_mul_left (a := Real.sqrt 3) _ hspos
          nlinarith only [hh,hdisc,mul_le_mul_of_nonneg_left hl hn.le,hs',
            mul_le_mul_of_nonneg_right hs hn.le,hn₂']
        exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) hn.le)
  have hpos : 0 ≤ fun i => 1/‖ρ i*(ρ i+1)‖ := by intro i; positivity
  exact ⟨summable_of_sum_le hpos hfinite, (div_le_iff₀ hn).mpr (Real.tsum_le_of_sum_le hpos hfinite)⟩

end OnePlusThree

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OnePlusThree.Product
public import OnePlusThree.Squares
import all OnePlusThree.Product
import all OnePlusThree.Squares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace OnePlusThree

/-- The endpoint replacements on a half-open interval in Section 5.3. -/
theorem tail_bin_weight_ratio {a b x β θ rα ε ratio : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) (hbβ : b ≤ β) (hβ : 0 < β)
    (hbθ : b < θ) (hrα : 0 ≤ rα) (hε : 0 ≤ 1 + ε) (hratio₀ : 0 ≤ ratio)
    (hratio : ratio ≤ (1 + ε) * max 1 (rα / (θ - x))) :
    (1 - x / β) * ratio ≤ (1 - a / β) * ((1 + ε) * max 1 (rα / (θ - b))) := by
  have hax' := div_le_div_of_nonneg_right hax hβ.le
  have hxβ : x / β ≤ 1 := (div_le_one₀ hβ).2 (hxb.trans hbβ)
  have hdiv := div_le_div_of_nonneg_left hrα (sub_pos.mpr hbθ)
    (show θ - b ≤ θ - x by linarith)
  exact mul_le_mul (by linarith) (hratio.trans
    (mul_le_mul_of_nonneg_left (max_le_max_left 1 hdiv) hε)) hratio₀ (by linarith)

/-- Sum the per-prime bound by interval, using its certified prime mass. -/
theorem tail_sum_by_bins (primes bins : Finset ℕ) (bin : ℕ → ℕ)
    (g weight : ℕ → ℝ) (majorant mass : ℕ → ℝ)
    (hmap : ∀ q ∈ primes, bin q ∈ bins) (hg : ∀ q ∈ primes, 0 ≤ g q)
    (hweight : ∀ q ∈ primes, weight q ≤ majorant (bin q))
    (hmajorant : ∀ j ∈ bins, 0 ≤ majorant j)
    (hmass : ∀ j ∈ bins, (∑ q ∈ primes.filter (fun q => bin q = j), g q) ≤ mass j) :
    (∑ q ∈ primes, weight q * g q) ≤ ∑ j ∈ bins, majorant j * mass j := by
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun q => weight q * g q)]
  apply Finset.sum_le_sum
  intro j hj
  calc
    _ ≤ ∑ q ∈ primes.filter (fun q => bin q = j), majorant j * g q := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hq, heq⟩ := Finset.mem_filter.mp hq
      exact mul_le_mul_of_nonneg_right (heq ▸ hweight q hq) (hg q hq)
    _ = _ := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmass j hj) (hmajorant j hj)

/-- Decay with the first power of L. In particular this covers the term
with a linear numerator in the endpoint loss on page 9. -/
theorem tail_linear_exp_decay {s t c : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hc : 1 ≤ c * s) :
    t * Real.exp (-(c * t)) ≤ s * Real.exp (-(c * s)) := by
  have hstep : t ≤ s * Real.exp (c * (t - s)) := by
    have hprod := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hst)
    have hexp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c * (t - s))) hs
    nlinarith only [hprod, hexp]
  calc
    _ ≤ (s * Real.exp (c * (t - s))) * Real.exp (-(c * t)) :=
      mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- For a half-open logarithmic cell [a,b), transfer the reciprocal-prime
estimate at aL,bL to the actual sieve density 1/(p-1), evaluated at L₀. -/
theorem tail_bin_mass_from_prime_reciprocals (primes : Finset ℕ) {a b L : ℝ}
    (ha : 0.06 ≤ a) (hab : a ≤ b) (hL : 12000 ≤ L)
    (hp : ∀ q ∈ primes, 1 < (q : ℝ))
    (hrecip : (∑ q ∈ primes, 1 / (q : ℝ)) ≤ Real.log (b / a) +
      0.12 * (a * L) * Real.exp (-(0.5 * (a * L))) +
      0.12 * (b * L) * Real.exp (-(0.5 * (b * L))))
    (hcorrection : (∑ q ∈ primes, 1 / ((q : ℝ) * ((q : ℝ) - 1))) ≤
      1 / (Real.exp (a * L) - 1)) :
    (∑ q ∈ primes, 1 / ((q : ℝ) - 1)) ≤ Real.log (b / a) +
      0.12 * (a * 12000) * Real.exp (-(0.5 * (a * 12000))) +
      0.12 * (b * 12000) * Real.exp (-(0.5 * (b * 12000))) +
      1 / (Real.exp (a * 12000) - 1) := by
  have ha₀ : 0 ≤ a := by linarith
  have hb₀ : 0 ≤ b := ha₀.trans hab
  have haL := mul_le_mul_of_nonneg_left hL ha₀
  have hbL := mul_le_mul_of_nonneg_left hL hb₀
  have h₁ := tail_linear_exp_decay (c := 0.5) (by positivity) haL (by linarith)
  have h₂ := tail_linear_exp_decay (c := 0.5) (by positivity) hbL (by linarith)
  have h₃ : 1 / (Real.exp (a * L) - 1) ≤ 1 / (Real.exp (a * 12000) - 1) :=
    one_div_le_one_div_of_le (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
      (sub_le_sub_right (Real.exp_le_exp.mpr haL) 1)
  have hsplit : (∑ q ∈ primes, 1 / ((q : ℝ) - 1)) = (∑ q ∈ primes, 1 / (q : ℝ)) +
      ∑ q ∈ primes, 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    have hq' := hp q hq
    have hq₀ : 0 < (q : ℝ) := by linarith
    have hq₁ : 0 < (q : ℝ) - 1 := by linarith
    field_simp
    ring
  rw [hsplit]
  linarith

/-- Decay with the second power of L for the progression loss. -/
theorem tail_quadratic_exp_decay {s t c : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hc : 2 ≤ c * s) :
    t ^ 2 * Real.exp (-(c * t)) ≤ s ^ 2 * Real.exp (-(c * s)) := by
  have half := tail_linear_exp_decay (c := c / 2) hs hst (by nlinarith)
  have hhalf : (t * Real.exp (-(c / 2 * t))) ^ 2 ≤
      (s * Real.exp (-(c / 2 * s))) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (hs.trans hst) (Real.exp_pos _).le) half 2
  have identity (x : ℝ) : (x * Real.exp (-(c / 2 * x))) ^ 2 =
      x ^ 2 * Real.exp (-(c * x)) := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    congr 2; ring
  simpa only [identity] using hhalf

/-- The reciprocal factor in losses of the form L^k/(exp(cL)-1) also decreases. -/
theorem tail_div_one_sub_exp {s t c u v : ℝ} (hcs : 0 < c * s) (hc : 0 ≤ c)
    (hst : s ≤ t) (hu : 0 ≤ u) (huv : v ≤ u) :
    v / (1 - Real.exp (-(c * t))) ≤ u / (1 - Real.exp (-(c * s))) := by
  have hexp : Real.exp (-(c * t)) ≤ Real.exp (-(c * s)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hst hc))
  have hpos : 0 < 1 - Real.exp (-(c * s)) := by
    have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hcs)
    linarith
  exact (div_le_div_of_nonneg_right huv (by linarith)).trans
    (div_le_div_of_nonneg_left hu hpos (by linarith))

private theorem div_exp_sub_one_weight (w x : ℝ) (hx : 0 < x) :
    w / (Real.exp x - 1) = (w * Real.exp (-x)) / (1 - Real.exp (-x)) := by
  have hp := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hn := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  apply (div_eq_div_iff hp.ne' hn.ne').mpr
  have hc : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    _ = w - w * Real.exp (-x) := by ring
    _ = w * (Real.exp (-x) * Real.exp x) - w * Real.exp (-x) := by rw [hc, mul_one]
    _ = _ := by ring

/-- The square and endpoint error after multiplication by L. The last
summand has numerator L, whereas the other three have numerator L squared. -/
theorem tail_edge_loss_at_left {s t : ℝ} (hs : 12000 ≤ s) (hst : s ≤ t) :
    t * (0.54 * t * Real.exp (-(0.25 * t)) + 2 * t / (Real.exp (0.25 * t) - 1) +
      4 * t * Real.exp (-(0.5 * t)) + 1 / (Real.exp (0.06 * t) - 1)) ≤
    s * (0.54 * s * Real.exp (-(0.25 * s)) + 2 * s / (Real.exp (0.25 * s) - 1) +
      4 * s * Real.exp (-(0.5 * s)) + 1 / (Real.exp (0.06 * s) - 1)) := by
  have hs₀ : 0 ≤ s := by linarith
  have h₁ := tail_quadratic_exp_decay (c := 0.25) hs₀ hst (by linarith)
  have h₂ := tail_quadratic_exp_decay (c := 0.5) hs₀ hst (by linarith)
  have h₃ := tail_linear_exp_decay (c := 0.06) hs₀ hst (by linarith)
  have h₄ : t ^ 2 / (Real.exp (0.25 * t) - 1) ≤ s ^ 2 / (Real.exp (0.25 * s) - 1) := by
    rw [div_exp_sub_one_weight (t ^ 2) (0.25 * t) (by linarith),
      div_exp_sub_one_weight (s ^ 2) (0.25 * s) (by linarith)]
    exact tail_div_one_sub_exp (by linarith) (by norm_num) hst (by positivity) h₁
  have h₅ : t / (Real.exp (0.06 * t) - 1) ≤ s / (Real.exp (0.06 * s) - 1) := by
    rw [div_exp_sub_one_weight t (0.06 * t) (by linarith),
      div_exp_sub_one_weight s (0.06 * s) (by linarith)]
    exact tail_div_one_sub_exp (by linarith) (by norm_num) hst (by positivity) h₃
  simp only [div_eq_mul_inv] at h₄ h₅ ⊢
  nlinarith only [h₁, h₂, h₄, h₅]

/-- An elementary telescoping minorant for the Euler correction product;
the factors have odd integer arguments p=2k+3. -/
theorem tail_odd_euler_correction (indices : Finset ℕ) :
    (1 / 2 : ℝ) ≤ ∏ k ∈ indices, (1 - 1 / (2 * ((k : ℝ) + 1)) ^ 2) := by
  have bound (n : ℕ) :
      ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) ≤
        ∏ k ∈ Finset.range n, (1 - 1 / (2 * ((k : ℝ) + 1)) ^ 2) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.prod_range_succ, Nat.cast_succ]
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hden : 0 < 2 * ((n : ℝ) + 1) := by linarith
      have hfac : 0 ≤ 1 - 1 / (2 * ((n : ℝ) + 1)) ^ 2 := by
        apply sub_nonneg.mpr
        apply (div_le_one₀ (sq_pos_of_pos hden)).mpr
        nlinarith [sq_nonneg (n : ℝ)]
      calc
        _ ≤ (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) *
            (1 - 1 / (2 * ((n : ℝ) + 1)) ^ 2) := by
          field_simp; nlinarith [sq_nonneg (n : ℝ), pow_nonneg hn 3]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih hfac
  obtain ⟨n, hn⟩ := indices.exists_nat_subset_range
  have hhalf : (1 / 2 : ℝ) ≤ ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  apply (hhalf.trans (bound n)).trans
  have hnonneg (k : ℕ) : (0 : ℝ) ≤ 1 - 1 / (2 * ((k : ℝ) + 1)) ^ 2 := by
    apply sub_nonneg.mpr
    apply (div_le_one₀ (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]
  have hd (s : Finset ℕ) :
      (∏ k ∈ s, (1 - 1 / (2 * ((k : ℝ) + 1)) ^ 2)) ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk]
      exact (mul_le_mul_of_nonneg_left ih (hnonneg k)).trans
        (by rw [mul_one]; exact sub_le_self _ (by positivity))
  have h := mul_le_mul_of_nonneg_right (hd (Finset.range n \ indices))
    (Finset.prod_nonneg (s := indices) (fun k _ => hnonneg k))
  rwa [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hn, one_mul] at h

/-- Reassemble the sieve volume from the Mertens product. The indices
parametrize the odd primes by p=2k+3. The one-half in the Mertens hypothesis
is the Euler factor at 2, which the sieve omits. -/
theorem tail_volume_lower_bound (indices : Finset ℕ) {logz : ℝ}
    (hmertens : 1 / (2 * logz) ≤ (1 / 2 : ℝ) *
      ∏ k ∈ indices, (1 - 1 / (2 * (k : ℝ) + 3))) :
    1 / (2 * logz) ≤ ∏ k ∈ indices, (1 - 1 / (2 * ((k : ℝ) + 1))) := by
  have hm : 0 ≤ ∏ k ∈ indices, (1 - 1 / (2 * (k : ℝ) + 3)) := by
    apply Finset.prod_nonneg
    intro k _
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    apply sub_nonneg.mpr
    exact (div_le_one₀ (by positivity)).mpr (by linarith)
  calc
    _ ≤ _ := hmertens
    _ ≤ _ := mul_le_mul_of_nonneg_right (tail_odd_euler_correction indices) hm
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      field_simp; ring

/-- Apply the odd-factor correction to the actual prime set below x. -/
theorem tail_actual_volume_lower (x logz : ℝ) (hx : 2 < x)
    (hmertens : 1 / (2 * logz) ≤ ∏ p ∈ allPrimesBefore x, (1 - 1 / (p : ℝ))) :
    1 / (2 * logz) ≤ tailSieveVolume x := by
  have hsplit : allPrimesBefore x = insert 2 (oddPrimesBefore x) := by
    ext p
    rw [mem_allPrimesBefore, Finset.mem_insert, mem_oddPrimesBefore]
    constructor
    · rintro ⟨hp, hprime⟩
      by_cases h : p = 2
      · exact Or.inl h
      · exact Or.inr ⟨hp, hprime, by have := hprime.two_le; omega⟩
    · rintro (rfl | ⟨hp, hprime, _⟩)
      · exact ⟨by simpa using hx, Nat.prime_two⟩
      · exact ⟨hp, hprime⟩
  have htwo : 2 ∉ oddPrimesBefore x := fun h => by
    have := (mem_oddPrimesBefore.mp h).2.2
    omega
  rw [hsplit, Finset.prod_insert htwo] at hmertens
  have hindex {p : ℕ} (hp : p ∈ oddPrimesBefore x) : 2 * ((p - 3) / 2) + 3 = p := by
    obtain ⟨_, hprime, h₃⟩ := mem_oddPrimesBefore.mp hp
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two (by omega)
    omega
  have hreal {p : ℕ} (hp : p ∈ oddPrimesBefore x) :
      2 * ((((p - 3) / 2 : ℕ) : ℝ)) + 3 = p := by exact_mod_cast hindex hp
  have hinj : Set.InjOn (fun p : ℕ => (p - 3) / 2) (oddPrimesBefore x) := by
    intro p hp q hq heq
    exact (hindex hp).symm.trans ((congrArg (fun k : ℕ => 2 * k + 3) heq).trans (hindex hq))
  have h := tail_volume_lower_bound ((oddPrimesBefore x).image fun p => (p - 3) / 2)
    (logz := logz)
  rw [Finset.prod_image hinj, Finset.prod_image hinj] at h
  apply le_trans (h ?_)
  · apply le_of_eq
    change _ = ∏ p ∈ oddPrimesBefore x, (1 - 1 / ((p : ℝ) - 1))
    apply Finset.prod_congr rfl
    intro p hp
    have h' : 2 * (((((p - 3) / 2 : ℕ) : ℝ)) + 1) = (p : ℝ) - 1 := by linarith [hreal hp]
    rw [h']
  · have hprod : (∏ p ∈ oddPrimesBefore x, (1 - 1 / (2 * ((((p - 3) / 2 : ℕ) : ℝ)) + 3))) =
        ∏ p ∈ oddPrimesBefore x, (1 - 1 / (p : ℝ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [hreal hp]
    rw [hprod]
    convert hmertens using 1; norm_num

/-- Apply the lower part of Lee–Nosal's Mertens bound at x. The fixed
numeric endpoint is alpha * 12000 = 720. -/
theorem tail_volume_from_mertens {x logz γ : ℝ} (hx : 2 < x) (hz : 720 ≤ logz)
    (hmertens : Real.exp (-γ) * (1 - 0.12 * logz * Real.exp (-(0.5 * logz))) ≤
      logz * ∏ p ∈ allPrimesBefore x, (1 - 1 / (p : ℝ)))
    (hcert : 1 / 2 < Real.exp (-γ) * (1 - 0.12 * 720 * Real.exp (-(0.5 * 720)))) :
    1 / (2 * logz) ≤ tailSieveVolume x := by
  apply tail_actual_volume_lower x logz hx
  have hdecay := tail_linear_exp_decay (c := 0.5) (s := 720) (by norm_num) hz (by norm_num)
  have herror : 1 - 0.12 * 720 * Real.exp (-(0.5 * 720)) ≤
      1 - 0.12 * logz * Real.exp (-(0.5 * logz)) := by linarith
  have hm := (hcert.le.trans (mul_le_mul_of_nonneg_left herror (Real.exp_pos _).le)).trans hmertens
  apply (div_le_iff₀ (show 0 < 2 * logz by linarith)).mpr
  nlinarith only [hm]

/-- Bound the normalized progression loss by its value at log N = 12000. -/
theorem tail_ap_cost_at_left {L volume Q₀ : ℝ} (hL : 12000 ≤ L) (hQ : 0 ≤ Q₀)
    (hvolume : 1 / (2 * 0.06 * L) ≤ volume) :
    4 * (0.27 * L * Real.exp (L / 2)) * Q₀ * Real.exp (0.47 * L) / ((Real.exp L / 2) * volume) ≤
      4.32 * 0.06 * Q₀ * 12000 ^ 2 * Real.exp (-(0.03 * 12000)) := by
  have hL₀ : 0 < L := by linarith
  have hV : 0 < volume := lt_of_lt_of_le (by positivity) hvolume
  have hpow : Real.exp (-(0.03 * L)) * Real.exp L =
      Real.exp (L / 2) * Real.exp (0.47 * L) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hdecay := tail_quadratic_exp_decay (c := 0.03) (by norm_num : (0 : ℝ) ≤ 12000) hL (by norm_num)
  apply (div_le_iff₀ (show 0 < (Real.exp L / 2) * volume by positivity)).mpr
  calc
    _ = 1.08 * L * Q₀ * (Real.exp (L / 2) * Real.exp (0.47 * L)) := by ring
    _ = (4.32 * 0.06 * Q₀ * (L ^ 2 * Real.exp (-(0.03 * L)))) *
        ((Real.exp L / 2) * (1 / (2 * 0.06 * L))) := by
      rw [← hpow]
      field_simp
      ring
    _ ≤ (4.32 * 0.06 * Q₀ * (12000 ^ 2 * Real.exp (-(0.03 * 12000)))) *
        ((Real.exp L / 2) * volume) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdecay (by positivity))
        (mul_le_mul_of_nonneg_left hvolume (by positivity)) (by positivity) (by positivity)
    _ = _ := by ring

/-- The square-divisor and endpoint losses in the normalization XV(z). -/
theorem tail_edge_cost_at_left {L volume : ℝ} (hL : 12000 ≤ L)
    (hvolume : 1 / (2 * 0.06 * L) ≤ volume) :
    (weightedReductionError L + 1 / (Real.exp (0.06 * L) - 1)) / volume ≤
      2 * 0.06 * 12000 * (weightedReductionError 12000 + 1 / (Real.exp (0.06 * 12000) - 1)) := by
  have hL₀ : 0 < L := by linarith
  have hV : 0 < volume := lt_of_lt_of_le (by positivity) hvolume
  have hvol := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * 0.06 * L)).mp hvolume
  have hfee : 0 ≤ weightedReductionError L + 1 / (Real.exp (0.06 * L) - 1) := by
    unfold weightedReductionError
    have h₁ : 0 < Real.exp (L / 4) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    have h₂ : 0 < Real.exp (0.06 * L) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    positivity
  have hdecay := tail_edge_loss_at_left (s := 12000) (by norm_num) hL
  have hmono : L * (weightedReductionError L + 1 / (Real.exp (0.06 * L) - 1)) ≤
      12000 * (weightedReductionError 12000 + 1 / (Real.exp (0.06 * 12000) - 1)) := by
    unfold weightedReductionError
    convert hdecay using 1 <;> ring_nf
  apply (div_le_iff₀ hV).mpr
  have hscale := mul_le_mul_of_nonneg_left hvol hfee
  have hscaled := mul_le_mul_of_nonneg_right hmono (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 * 0.06) hV.le)
  nlinarith only [hscale, hscaled]

/-- The raw interval endpoint for the net (before display rounding) transfers
to every L because the two normalized error bounds decrease. -/
theorem tail_net_from_endpoint {lower weighted ap edges ap₀ edges₀ score : ℝ}
    (hsieve : lower - weighted - ap - edges ≤ score)
    (hap : ap ≤ ap₀) (hedges : edges ≤ edges₀)
    (hcertificate : 0.064991566 ≤ lower - weighted - ap₀ - edges₀) :
    0.064991566 ≤ score := by linarith

/-- Return from units XV(z) to the number of representations, with X=N/2 and
α=0.06, using the manuscript's volume lower bound. -/
theorem tail_representation_count {N L volume representations : ℝ}
    (hN : 0 < N) (hL : 0 < L) (hvolume : 1 / (2 * 0.06 * L) ≤ volume)
    (hscore : 0.064991566 * (N / 2) * volume ≤ L * representations) :
    0.27 * N / L ^ 2 < representations := by
  have hscale : 0 < 2 * (0.06 : ℝ) * L := by positivity
  have hv := (div_le_iff₀ hscale).mp hvolume
  have h₁ := mul_le_mul_of_nonneg_left hv
    (show 0 ≤ 0.064991566 * (N / 2) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hscore hscale.le
  apply (div_lt_iff₀ (sq_pos_of_pos hL)).mpr
  nlinarith only [h₁, h₂, hN]

/-- Apply the endpoint certificate to the normalized analytic sieve bound. -/
theorem tail_count_from_sieve {N L volume representations lower weighted ap edges ap₀ edges₀ : ℝ}
    (hN : 0 < N) (hL : 12000 ≤ L) (hvolume : 1 / (2 * 0.06 * L) ≤ volume)
    (hsieve : lower - weighted - ap - edges ≤ L * representations / ((N / 2) * volume))
    (hap : ap ≤ ap₀) (hedges : edges ≤ edges₀)
    (hcertificate : 0.064991566 ≤ lower - weighted - ap₀ - edges₀) :
    0.27 * N / L ^ 2 < representations := by
  have hL₀ : 0 < L := by linarith
  have hV : 0 < volume := lt_of_lt_of_le (by positivity) hvolume
  have h := tail_net_from_endpoint hsieve hap hedges hcertificate
  have h' := (le_div_iff₀ (show 0 < (N / 2) * volume by positivity)).mp h
  apply tail_representation_count hN hL₀ hvolume
  simpa only [mul_assoc] using h'

end OnePlusThree

import OnePlusThree.R3MiddleDefs
import OnePlusThree.R3MiddleTrials
import OnePlusThree.R3BlockEnvelope
import OnePlusThree.R3BlockConstants
import OnePlusThree.R3BlockVolume

namespace OnePlusThree

noncomputable abbrev r3MiddleH (u : ℝ) : ℝ :=
  Real.log (u/Real.log 41) + r3PrimeEta (Real.log 41) u + 1/40

/-- Extend the right logarithmic endpoint with the left endpoint fixed. -/
theorem r3Middle_endpoint_increases {a b B : ℝ} (h3 : 3 ≤ a) (ha : a ≤ b) (hb : b ≤ B) :
    Real.log (b/a) + r3PrimeEta a b ≤ Real.log (B/a) + r3PrimeEta a B := by
  have h := r3_block_end_increasing (h3.trans ha) (h3.trans (ha.trans hb)) hb
  have ha0 : 0 < a := by linarith
  have hp := ha0.trans_le ha
  have hB := hp.trans_le hb
  dsimp only at h
  rw [Real.log_div hp.ne' ha0.ne',Real.log_div hB.ne' ha0.ne']
  have denom (x : ℝ) : Real.exp (-x/4)/(2*x) = Real.exp (-x/4)/x/2 := by
    rw [div_div,mul_comm x 2]
  rw [denom,denom] at h
  unfold r3PrimeEta
  linarith only [h]

theorem r3Middle_volume_right {a b B : ℝ} (h3 : 3 ≤ a) (ha : a ≤ b) (hb : b ≤ B) :
    r3PrimeVolumeBound a b ≤ r3PrimeVolumeBound a B := by
  have hp : 0 < a := by linarith
  have factor (x : ℝ) (hx : a ≤ x) : r3PrimeVolumeBound a x =
      Real.exp ((Real.log (x/a)+r3PrimeEta a x)+2/(Real.exp a-2)) := by
    rw [add_assoc,Real.exp_add,Real.exp_log (div_pos (hp.trans_le hx) hp)]
  rw [factor b ha,factor B (ha.trans hb)]
  exact Real.exp_le_exp.mpr (add_le_add_left (r3Middle_endpoint_increases h3 ha hb) _)

theorem r3Middle_H_bounds {u : ℝ} (h0 : Real.log 41 ≤ u) (h1 : u ≤ 3*Real.log 41) :
    0 ≤ r3MiddleH u ∧ r3MiddleH u ≤ 1.193 := by
  have ht : 3.7 ≤ Real.log 41 := by r3_decimal
  have hpos : 0 < Real.log 41 := by linarith
  have hu : 0 < u := hpos.trans_le h0
  have hlog : 0 ≤ Real.log (u/Real.log 41) := Real.log_nonneg ((one_le_div hpos).mpr h0)
  have heta : 0 ≤ r3PrimeEta (Real.log 41) u := by unfold r3PrimeEta; positivity
  have env := r3_block_interval_envelope (b := u) (by norm_num : (3:ℝ) ≤ 3.7) ht h0 h1
    (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 2)
  rw [Real.exp_log (by norm_num)] at env
  constructor
  · unfold r3MiddleH; linarith
  · have h := env.trans r3_block_endpoint_general.1.le
    norm_num only [show (41:ℝ)-1 = 40 by norm_num] at h
    unfold r3MiddleH
    linarith only [h]

private theorem r3MiddleG_poly (u : ℝ) :
    r3MiddleG u = 1 + min 0.0614
      (r3PrimeVolumeBound (Real.log 41) u * r3BlockPolynomial 5 (r3MiddleH u) (1/40)) := by
  have eqn (r h : ℝ) :
      r*h^5/120*(1-h/6+h^2/42+1/16) = r*r3BlockPolynomial 5 h (1/40) := by
    norm_num [r3BlockPolynomial,Nat.factorial]
    ring
  exact congrArg (fun x : ℝ => 1 + min 0.0614 x) (eqn _ _)

theorem r3MiddleG_increases {u v : ℝ} (hu : Real.log 41 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 3*Real.log 41) : r3MiddleG u ≤ r3MiddleG v := by
  have h3 := r3Middle_log_constants.1.le
  have hH := add_le_add_left (r3Middle_endpoint_increases h3 hu huv) (1/40:ℝ)
  change r3MiddleH u ≤ r3MiddleH v at hH
  have h₀ := r3Middle_H_bounds hu (huv.trans hv)
  have h₁ := r3Middle_H_bounds (hu.trans huv) hv
  have poly := r3_block_polynomial_mono 4 h₀.1 hH (by norm_num : (0:ℝ) ≤ 1/40)
    (by norm_num; linarith [h₁.2])
  have nonneg := r3_block_polynomial_nonneg 4 h₀.1 (by norm_num : (0:ℝ) ≤ 1/40)
    (by norm_num; linarith [h₀.2])
  have hpos : 0 < Real.log 41 := by linarith
  have vpos : 0 ≤ r3PrimeVolumeBound (Real.log 41) v := by
    unfold r3PrimeVolumeBound
    exact mul_nonneg (div_nonneg (hpos.trans_le (hu.trans huv)).le hpos.le) (Real.exp_pos _).le
  rw [r3MiddleG_poly,r3MiddleG_poly]
  exact add_le_add_right (min_le_min le_rfl (mul_le_mul (r3Middle_volume_right h3 hu huv) poly nonneg vpos)) 1

/-- An equality at the two sieve cutoffs has exact volume ratio one. -/
theorem r3Middle_volume_at_equal {x : ℝ} (hx : 3 ≤ x) : 1 ≤ r3PrimeVolumeBound x x := by
  have hp : 0 < x := by linarith
  have he : 0 < Real.exp x-2 := by linarith [Real.add_one_le_exp x]
  unfold r3PrimeVolumeBound r3PrimeEta
  rw [div_self hp.ne',one_mul]
  apply Real.one_le_exp_iff.mpr
  positivity

theorem r3Middle_volume_ratio_weak
    (ratio : ∀ {a b : ℝ}, Real.log 40 ≤ a → a < b →
      tailSieveVolume (Real.exp a)/tailSieveVolume (Real.exp b) ≤ r3PrimeVolumeBound a b)
    {a b : ℝ} (h40 : Real.log 40 ≤ a) (hab : a ≤ b) :
    tailSieveVolume (Real.exp a)/tailSieveVolume (Real.exp b) ≤ r3PrimeVolumeBound a b := by
  rcases eq_or_lt_of_le hab with rfl | h
  · rw [div_self (tailSieveVolume_pos _).ne']
    exact r3Middle_volume_at_equal ((by r3_decimal : (3:ℝ) ≤ Real.log 40).trans h40)
  · exact ratio h40 h

private theorem r3Middle_volume_anchor {L A t base : ℝ} (hL : 70 ≤ A) (hAL : A ≤ L)
    (ht : 0 < t) (hbase : base ≤ tailSieveVolume (Real.exp t))
    (ratio : tailSieveVolume (Real.exp t)/tailSieveVolume (Real.exp (0.06*L)) ≤
      r3PrimeVolumeBound t (0.06*L)) :
    base*t/0.06*Real.exp (-r3PrimeEta t (0.06*A)-2/(Real.exp t-2)) ≤
      L*tailSieveVolume (Real.exp (0.06*L)) := by
  let k := r3PrimeEta t (0.06*A)+2/(Real.exp t-2)
  have hv := tailSieveVolume_pos (Real.exp (0.06*L))
  have h₀ : 0 < 0.06*A := by linarith
  have h₁ := r3_block_eta_antitone ht h₀ le_rfl (show 0.06*A ≤ 0.06*L by linarith)
  have h₂ : Real.exp (r3PrimeEta t (0.06*L)+2/(Real.exp t-2)) ≤ Real.exp k :=
    Real.exp_le_exp.mpr (add_le_add_left h₁ _)
  have h₃ := (div_le_iff₀ hv).mp ratio
  have h₄ := hbase.trans (h₃.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (div_nonneg (by linarith) ht.le)) hv.le))
  have hc := mul_le_mul_of_nonneg_right h₄
    (show 0 ≤ (t/0.06)*Real.exp (-k) by positivity)
  rw [Real.exp_neg] at hc
  have heq : -r3PrimeEta t (0.06*A)-2/(Real.exp t-2) = -k := by dsimp [k]; ring
  rw [heq,Real.exp_neg]
  field_simp [ht.ne', (Real.exp_pos k).ne'] at hc ⊢
  linarith only [hc]

theorem r3Middle_volume_row
    (ratio : ∀ {a b : ℝ}, Real.log 40 ≤ a → a < b →
      tailSieveVolume (Real.exp a)/tailSieveVolume (Real.exp b) ≤ r3PrimeVolumeBound a b)
    {A L : ℝ} (hA : 70 ≤ A) (hAL : A ≤ L) :
    r3MiddleVolume A ≤ L*tailSieveVolume (Real.exp (0.06*L)) := by
  obtain ⟨h41,h240,_,_⟩ := r3_small_volume_anchors
  have use (q base : ℝ) (hq : 40 ≤ q) (hbase : base < tailSieveVolume q)
      (hqa : Real.log q ≤ 0.06*A) : base*Real.log q/0.06 *
        Real.exp (-r3PrimeEta (Real.log q) (0.06*A)-2/(q-2)) ≤ L*tailSieveVolume (Real.exp (0.06*L)) := by
    have hpos : 0 < q := by linarith
    have ht : 0 < Real.log q := Real.log_pos (by linarith)
    have hqr := r3Middle_volume_ratio_weak ratio (Real.log_le_log (by norm_num) hq)
      (hqa.trans (by linarith : 0.06*A ≤ 0.06*L))
    have h := r3Middle_volume_anchor hA hAL ht
      (by simpa only [Real.exp_log hpos] using hbase.le) hqr
    simpa only [Real.exp_log hpos] using h
  have h₁ := use 41 0.19746 (by norm_num) h41 (by linarith [r3Middle_log_constants.2.1])
  have h₁' : 0.19746*Real.log 41/0.06*Real.exp (-r3PrimeEta (Real.log 41) (0.06*A)-2/39) ≤
      L*tailSieveVolume (Real.exp (0.06*L)) := by
    norm_num at h₁ ⊢; exact h₁
  dsimp only [r3MiddleVolume]
  split
  · rename_i h
    apply max_le h₁'
    have h₂ := use 240 0.133 (by norm_num) h240 h
    norm_num at h₂ ⊢; exact h₂
  · exact h₁'

end OnePlusThree

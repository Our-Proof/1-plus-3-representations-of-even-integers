import OnePlusThree.R3BlockMain
import OnePlusThree.R3MiddleDefs
import OnePlusThree.R3SieveTrials

open scoped BigOperators
namespace OnePlusThree

theorem r3_four_primes_below_fiftyfive {s : ℝ} (hs : s ≤ 12) :
    (r3GeometricBlock s 1).card ≤ 4 := by
  let primes := (Finset.Icc 41 54).filter Nat.Prime
  have hcount : primes.card = 4 := by decide
  have h55 : Real.exp (4:ℝ) < 55 := by r3_decimal
  have subset : r3GeometricBlock s 1 ⊆ primes := by
    intro p hp
    have h := mem_r3GeometricBlock.mp hp
    have hr : r3BlockRight s 1 ≤ 4 := by simp only [r3BlockRight, pow_one]; linarith
    have hi : (p:ℝ) < 55 := h.2.2.2.trans ((Real.exp_le_exp.mpr hr).trans_lt h55)
    have hp55 : p < 55 := by exact_mod_cast hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨r3GeometricBlock_prime_bound hp,by omega⟩,h.1⟩
  exact (Finset.card_le_card subset).trans hcount.le

theorem r3_second_block_exact_of_short {s : ℝ} (hs : s ≤ 12) : r3BlockDeficits s 1 = (0,0) := by
  have hc := r3_four_primes_below_fiftyfive hs
  let S := r3GeometricBlock s 1
  have hm (k : ℕ) (hk : 4 < k) : rosserMoment S r3BlockDensity k = 0 := by
    have hem : S.powersetCard k = ∅ := Finset.powersetCard_eq_empty.mpr (lt_of_le_of_lt hc hk)
    rw [rosserMoment, hem, Finset.sum_empty]
  have hp := r3_block_weights s 1
  have prob : ∀ p ∈ S, 0 ≤ r3BlockDensity p ∧ r3BlockDensity p ≤ 1 :=
    fun p h => ⟨(hp p h).1,(hp p h).2.trans (by norm_num)⟩
  have hv : 0 < r3SieveVolume S r3BlockDensity :=
    Finset.prod_pos fun p h => sub_pos.mpr ((hp p h).2.trans_lt (by norm_num))
  have errors := r3Bonferroni_errors S r3BlockDensity prob 2
  have bounds := r3Bonferroni_sandwich S r3BlockDensity prob 2
  rw [hm _ (by decide), hm _ (by decide)] at errors
  have upper : r3Bonferroni S r3BlockDensity (2*2) = r3SieveVolume S r3BlockDensity :=
    le_antisymm (sub_nonpos.mp errors.1) bounds.2
  have lower : r3Bonferroni S r3BlockDensity (2*2+1) = r3SieveVolume S r3BlockDensity :=
    le_antisymm bounds.1 (sub_nonpos.mp errors.2.1)
  change (r3UpperDeficit S r3BlockDensity 2,r3LowerDeficit S r3BlockDensity 2) = _
  simp [r3UpperDeficit,r3LowerDeficit,upper,lower,hv.ne']

private theorem r3_middle_block_single {s : ℝ} (hs : 0 ≤ s) (h12 : s ≤ 12) :
    r3UpperCoefficient s = 1+(r3BlockDeficits s 0).1 ∧
      1-(r3BlockDeficits s 0).2 ≤ r3LowerCoefficient s := by
  have he := r3_block_tail_empty hs (by linarith)
  have pos (b : ℝ×ℝ) (hb : b ∈ r3BlockTailList s) :=
    r3_block_list_nonneg s b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have hu := r3_block_relative_upper_exp _ (fun b hb => (pos b hb).1)
  rw [he.1,Real.exp_zero] at hu
  have upper := le_antisymm hu (r3Upper_relative_bounds _ (fun b hb => (pos b hb).1)).1
  have hp := r3_block_relative_pairs (r3BlockTailList s)
  rw [he.1] at hp
  have hl := r3Lower_relative_bound _ pos
  rw [upper,he.2] at hl
  have lower : 1 ≤ r3RelativeLower (r3BlockTailList s) := by linarith
  have d := (r3_block_data_nonneg s 0).1
  change r3RelativeUpper (r3DeficitList (r3ChosenBlocks s) r3BlockDensity) = _ ∧
    _ ≤ r3RelativeLower (r3DeficitList (r3ChosenBlocks s) r3BlockDensity)
  rw [r3_block_input_list,r3_second_block_exact_of_short h12]
  simp only [r3RelativeUpper,r3RelativeLower,upper,add_zero,mul_one,zero_add,one_mul,zero_mul,sub_zero]
  constructor
  · trivial
  · nlinarith only [mul_le_mul_of_nonneg_left lower (by linarith : 0 ≤ 1+(r3BlockDeficits s 0).1)]

theorem r3_middle_block_lower_gt (input : R3BlockPrimeInput) {s : ℝ} (hs : 0 ≤ s) (h12 : s ≤ 12) :
    0.9872 < r3LowerCoefficient s := by
  have h := (r3_block_first_two input s 0 (by decide)).2
  have hl := (r3_middle_block_single hs h12).2
  linarith

theorem r3_middle_block_upper_le_G (input : R3BlockPrimeInput) {u : ℝ}
    (hu : Real.log 41 ≤ u) (hup : u ≤ 3*Real.log 41)
    (hmass : (∑ p ∈ r3GeometricBlock u 0, r3BlockDensity p) ≤
      Real.log (u/Real.log 41)+r3PrimeEta (Real.log 41) u+1/40)
    (hcap : Real.log (u/Real.log 41)+r3PrimeEta (Real.log 41) u+1/40 ≤ 3)
    (hratio : 1/r3BlockV u 0 ≤ r3PrimeVolumeBound (Real.log 41) u) :
    r3UpperCoefficient u ≤ r3MiddleG u := by
  have ht : 0 < Real.log (41:ℝ) := Real.log_pos (by norm_num)
  have hsmall : 3*Real.log (41:ℝ) < 12 := by r3_decimal
  have hs := r3_middle_block_single (ht.trans_le hu).le (hup.trans hsmall.le)
  let h := Real.log (u/Real.log 41)+r3PrimeEta (Real.log 41) u+1/40
  have hh : r3BlockH u 0 ≤ h := hmass
  have hg := r3_block_degree_four_polynomial _ _ (by norm_num) (by norm_num) (r3_block_weights u 0)
  have hpol : r3BlockPolynomial 5 (r3BlockH u 0) (1/40) ≤ r3BlockPolynomial 5 h (1/40) :=
    r3_block_polynomial_mono 4 (r3_block_H_nonneg u 0) hh (by norm_num) (by dsimp [h]; norm_num; linarith)
  have hn : 0 ≤ r3BlockPolynomial 5 h (1/40) :=
    r3_block_polynomial_nonneg 4 ((r3_block_H_nonneg u 0).trans hh) (by norm_num)
      (by dsimp [h]; norm_num; linarith)
  have hV := (r3_block_general_estimates input u 0).2
  rw [hs.1]
  unfold r3MiddleG
  apply add_le_add_right
  apply le_min (r3_block_first_two input u 0 (by decide)).1.le
  calc
    (r3BlockDeficits u 0).1 ≤ r3BlockPolynomial 5 (r3BlockH u 0) (1/40) / r3BlockV u 0 := hg.1
    _ ≤ r3BlockPolynomial 5 h (1/40) * (1/r3BlockV u 0) := by
      simpa only [div_eq_mul_inv, one_mul] using
        (div_le_div_of_nonneg_right hpol (by linarith : 0 ≤ r3BlockV u 0))
    _ ≤ r3BlockPolynomial 5 h (1/40) * r3PrimeVolumeBound (Real.log 41) u :=
      mul_le_mul_of_nonneg_left hratio hn
    _ = _ := by
      change r3BlockPolynomial 5 h (1/40)*_ = _*h^5/120*(1-h/6+h^2/42+1/16)
      norm_num [r3BlockPolynomial,Nat.factorial]
      ring

theorem r3_middle_block_upper (input : R3BlockPrimeInput) {u : ℝ} (hu : Real.log 41 ≤ u)
    (hup : u ≤ 3*Real.log 41) : r3UpperCoefficient u ≤ r3MiddleG u := by
  let t := Real.log (41:ℝ)
  have ht : 0 < t := Real.log_pos (by norm_num)
  have hu0 := ht.trans_le hu
  have h40 : Real.log (40:ℝ) ≤ t := Real.log_le_log (by norm_num) (by norm_num)
  have h37 : (3.7:ℝ) ≤ t := by dsimp [t]; r3_decimal
  have hexp : Real.exp t = 41 := Real.exp_log (by norm_num)
  have hleft : r3BlockLeft u 0 = t := by
    apply max_eq_left
    change u/(3:ℝ)^1 ≤ Real.log 41
    linarith
  have hright : r3BlockRight u 0 = u := by simp [r3BlockRight]
  have subset : r3GeometricBlock u 0 ⊆ r3PrimeBin t u := by
    intro p hp
    have p' := mem_r3GeometricBlock.mp hp
    rw [hleft,hright] at p'
    exact mem_r3PrimeBin.mpr ⟨p'.1,p'.2.2.1,p'.2.2.2.le⟩
  have corr : (1:ℝ)/(Real.exp t-1) = 1/40 := by rw [hexp]; norm_num
  have hcap := r3_block_interval_envelope (A:=3.7) (a:=t) (b:=u) (R:=3)
    (c:=1) (t:=1) (by norm_num) h37 hu hup (by norm_num) (by norm_num) (by norm_num)
  rw [corr] at hcap
  have hm : r3BlockH u 0 ≤ Real.log (u/t)+r3PrimeEta t u+1/40 ∧
      (∑ p ∈ r3GeometricBlock u 0, -Real.log (1-r3BlockDensity p)) ≤
        Real.log (u/t)+r3PrimeEta t u+2/(Real.exp t-2) := by
    rcases lt_or_eq_of_le hu with hlt|heq
    · exact ⟨by simpa only [corr] using input.mass t u _ h40 hlt subset,
        input.logMass t u _ h40 hlt subset⟩
    · have empty := r3GeometricBlock_empty (s:=u) (j:=0) (by rw [hright]; exact heq.ge)
      have heta : 0 ≤ r3PrimeEta t u := by unfold r3PrimeEta; positivity
      have div : u/t=1 := by rw [←heq,div_self ht.ne']
      simp only [r3BlockH, empty, Finset.sum_empty,div,Real.log_one,zero_add,hexp]
      constructor <;> linarith
  have hv := (r3_block_general_estimates input u 0).2
  have hv0 : 0 < r3BlockV u 0 := by linarith
  have logV : Real.log (r3BlockV u 0) =
      ∑ q ∈ r3GeometricBlock u 0, Real.log (1-r3BlockDensity q) := by
    exact Real.log_prod (fun q hq => (sub_pos.mpr ((r3_block_weights u 0 q hq).2.trans_lt (by norm_num))).ne')
  have hl := hm.2
  rw [Finset.sum_neg_distrib, ←logV, ←Real.log_inv] at hl
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_log (inv_pos.mpr hv0),add_assoc,Real.exp_add,Real.exp_log (div_pos hu0 ht)] at he
  exact r3_middle_block_upper_le_G input hu hup hm.1 (hcap.trans
    (r3_block_endpoint_general.1.le.trans (by norm_num))) (by simpa only [one_div] using he)

end OnePlusThree

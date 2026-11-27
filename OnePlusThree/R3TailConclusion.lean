import OnePlusThree.R3TailPaper
import OnePlusThree.R3TailSums
import OnePlusThree.R3BlockSource
import OnePlusThree.R3PrimeCountFromPsi

open scoped BigOperators
namespace OnePlusThree

private theorem r3_tail_floor_weight (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {L : ℝ} (hL : 200 ≤ L) :
    (∑ q ∈ r3TailPrimes L, r3TailWeight L q) ≤ 5*Real.exp (0.43*L)/(0.43*L)^2 := by
  let b := 0.43*L
  have hb : 86 ≤ b := by dsimp [b]; linarith
  have hb0 : 0 < b := by linarith
  have sub : r3TailPrimes L ⊆ primesThroughReal (Real.exp b) := by
    intro q hq
    obtain ⟨hp,_,hr⟩ := mem_r3PrimeBin.mp (r3_tail_prime_mem hq)
    exact mem_primesThroughReal.mpr ⟨hr,hp⟩
  have hm := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => 1-Real.log q/b) sub (fun q hq _ =>
    sub_nonneg.mpr ((div_le_one hb0).mpr ((Real.log_le_iff_le_exp
      (by exact_mod_cast (mem_primesThroughReal.mp hq).2.pos)).mpr (mem_primesThroughReal.mp hq).1)))
  have hcount := r3_weighted_prime_count (r3_theta_upper_from_grh src grh) (s:=b) (by linarith) le_rfl
  have hseries := Real.sum_le_exp_of_nonneg (show 0 ≤ b/2 by linarith) 3
  norm_num [Finset.sum_range_succ,Nat.factorial_succ] at hseries
  have hB : b ≤ Real.exp (b/2) := by nlinarith [mul_nonneg (show 0 ≤ b-8 by linarith) hb0.le]
  have h2 := mul_le_mul_of_nonneg_left hB (Real.exp_pos (b/2)).le
  rw [← Real.exp_add,show b/2+b/2=b by ring] at h2
  apply (hm.trans hcount).trans
  change _ ≤ 5*Real.exp b/b^2
  rw [div_self hb0.ne']
  field_simp [hb0.ne']
  nlinarith only [h2]

private theorem r3_tail_unit_from_volume {N L V : ℝ} (hN : 0 < N) (hL : 200 ≤ L)
    (he : Real.exp L = N) (hV : 0.70 < V*(0.06*L)) :
    L*Real.sqrt N ≤ (N/2)*V*r3TailUnitCost L := by
  have root : Real.exp (L/2) = Real.sqrt N := by rw [Real.exp_half,he]
  have er : N*Real.exp (-(L/2)) = Real.sqrt N := by
    rw [← he,← Real.exp_add,show L + -(L/2) = L/2 by ring,Real.exp_half]
  have hh : 1 ≤ 2*V*(0.06*L) := by linarith
  have hprod := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ L*(N*Real.exp (-(L/2))) from mul_nonneg (by linarith) (mul_nonneg hN.le (Real.exp_pos _).le))
  rw [← er]
  unfold r3TailUnitCost
  linarith only [hprod]

/-- The entire upper range of the four-section manuscript, including sieve
family counts, progression errors, the Richert weight and square losses. -/
theorem r3_tail_range (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {N : ℕ} (heven : Even N) (hN : 1 < N) (hL : 200 ≤ Real.log N)
    (hAP : PaperProgressionEstimate N) :
    0.410*(N:ℝ)/(Real.log N)^2 < (representationCount N:ℝ) := by
  let L := Real.log N
  let X := (N:ℝ)/2
  let V := tailSieveVolume (Real.exp (0.06*L))
  let coef (q : ℕ) := r3UpperCoefficient (r3TailTrial L q) *
    (tailSieveVolume (Real.exp (r3TailTrial L q))/V)
  let total := ∑ q ∈ r3TailPrimes L, r3TailWeight L q*(r3UpperCount (r3TailTrial L q):ℝ)
  let terms := (r3LowerCount (0.06*L):ℝ)+(43/72)*total
  let edge := weightedReductionError L + 1/(Real.exp (0.06*L)-1)
  have h200 : 200 ≤ L := hL
  have h12 : 12 ≤ 0.06*L := by linarith
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hX : 0 < X := by dsimp [X]; positivity
  have hv : 0 < V := tailSieveVolume_pos _
  have hV : 0.70 < V*(0.06*L) := r3_block_source_volume src grh h12
  have hli := r3_block_source_lower src grh h12
  have mass : R3TailPrimeMass := fun _ _ s ha hab hs => r3PrimeMass src grh ha hab s hs
  have hmain := r3_tail_main_weighted mass h200 coef (fun q _ => by
    obtain ⟨ha,hb⟩ := r3_tail_trial_range h200 q
    exact (r3_block_source_upper src grh ha h12 hb).le)
  have hraw := r3_tail_score_from_trials heven hN hL hAP
  change X*V*(r3LowerCoefficient (0.06*L)-
    (43/72)*(∑ q ∈ r3TailPrimes L, r3TailWeight L q*r3TailDensity q*coef q)) -
      (0.27*L*Real.sqrt N)*terms-X*edge ≤ L*(representationCount N:ℝ) at hraw
  have hsplit := Finset.sum_filter_add_sum_filter_not (r3TailPrimes L)
    (fun q => Real.log 41 < r3TailTrial L q) (fun q => r3TailWeight L q*(r3UpperCount (r3TailTrial L q):ℝ))
  have hcost : r3TailUnitCost L*terms < 0.01601 := by
    dsimp only [terms,total]
    rw [← hsplit,mul_add,mul_add,mul_add]
    linarith only [r3_tail_actual_lower_cost h200,r3_tail_actual_nonfloor_cost mass h200,
      r3_tail_actual_floor_cost h200 (r3_tail_floor_weight src grh h200)]
  have hterms : 0 ≤ terms := by
    dsimp only [terms,total]
    exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun q hq => mul_nonneg (r3_tail_weight_nonneg h200 hq) (Nat.cast_nonneg _)))
  have hunit := r3_tail_unit_from_volume hNpos h200 (Real.exp_log hNpos) hV
  have hAPcost : (0.27*L*Real.sqrt N)*terms ≤ 0.27*(X*V)*0.01601 := by
    have h₁ := mul_le_mul_of_nonneg_right hunit hterms
    have h₂ := mul_le_mul_of_nonneg_left hcost.le (mul_pos hX hv).le
    change L*Real.sqrt N*terms ≤ X*V*r3TailUnitCost L*terms at h₁
    linarith only [h₁,h₂]
  have hedge := r3_tail_edge_cost h200 (J:=weightedReductionError L)
    (by simpa only [neg_div,show (0.25:ℝ)*L = L/4 by ring] using r3_endpoint_fee_nine (L:=L) (by linarith))
  have hedge' : edge ≤ 0.0003*V := by
    change 0.12*L*edge < 0.0003 at hedge
    apply le_of_mul_le_mul_right (a:=0.12*L) _ (by linarith)
    nlinarith only [hV,hedge]
  have hrawX := mul_le_mul_of_nonneg_left hedge' hX.le
  have hlow := mul_le_mul_of_nonneg_left hli.le (mul_pos hX hv).le
  have hupp := mul_le_mul_of_nonneg_left hmain.le (mul_pos hX hv).le
  have hcombined : 0.0703*(X*V) < L*(representationCount N:ℝ) := by
    nlinarith only [hraw,hrawX,hlow,hupp,hAPcost,mul_pos hX hv]
  have scaled := mul_lt_mul_of_pos_right hcombined (show 0<L by linarith)
  apply (div_lt_iff₀ (sq_pos_of_pos (show 0<L by linarith))).mpr
  dsimp [X] at scaled
  nlinarith only [scaled,mul_lt_mul_of_pos_left hV hNpos,hNpos]

end OnePlusThree

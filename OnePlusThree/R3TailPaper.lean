import OnePlusThree.R3TailTrials
import OnePlusThree.R3SieveTrials
import OnePlusThree.R3SquareFees

open scoped BigOperators
namespace OnePlusThree

theorem r3_tail_score_from_trials {N : ℕ} (heven : Even N) (hN : 1 < N)
    (hL : 200 ≤ Real.log N) (hAP : PaperProgressionEstimate N) :
    let L := Real.log N
    let X := (N:ℝ)/2
    let V := tailSieveVolume (Real.exp (0.06*L))
    let E := 0.27*L*Real.sqrt N
    let w (q : ℕ) := 1-Real.log q/(0.43*L)
    let c (q : ℕ) := r3UpperCoefficient (r3TailTrial L q) *
      (tailSieveVolume (Real.exp (r3TailTrial L q))/V)
    X*V*(r3LowerCoefficient (0.06*L)-
      (43/72)*(∑ q ∈ r3TailPrimes L, w q*r3TailDensity q*c q)) -
      E*((r3LowerCount (0.06*L):ℝ)+(43/72)*(∑ q ∈ r3TailPrimes L,w q*(r3UpperCount (r3TailTrial L q):ℝ))) -
      X*(weightedReductionError L + 1/(Real.exp (0.06*L)-1)) ≤ L*(representationCount N:ℝ) := by
  let L := Real.log N
  let X := (N:ℝ)/2
  let V := tailSieveVolume (Real.exp (0.06*L))
  let E := 0.27*L*Real.sqrt N
  let w (q : ℕ) := 1-Real.log q/(0.43*L)
  let c (q : ℕ) := r3UpperCoefficient (r3TailTrial L q) *
    (tailSieveVolume (Real.exp (r3TailTrial L q))/V)
  let P := ∏ p ∈ oddSievePrimesBelow (Real.exp (0.06*L)), p
  let S (q : ℕ) := paperSiftMass N P q (Real.exp (0.43*L))
  have h200 : 200 ≤ L := hL
  have h42 : 42.83 ≤ Real.log N := by linarith
  have hV : 0 < V := tailSieveVolume_pos _
  have hX : 0 ≤ X := by dsimp [X]; positivity
  obtain low := r3_paper_lower (s:=0.06*L) (y:=Real.exp (0.43*L)) heven h42 hAP
    (by linarith) (Real.exp_le_exp.mpr (by linarith))
  change X*(V*r3LowerCoefficient (0.06*L))-E*r3LowerCount (0.06*L) ≤ S 1 at low
  have term (q : ℕ) (hq : q ∈ r3TailPrimes L) :
      w q*S q ≤ X*V*(w q*r3TailDensity q*c q)+E*(w q*(r3UpperCount (r3TailTrial L q):ℝ)) := by
    obtain ⟨hprime,hl,hr⟩ := mem_r3PrimeBin.mp (r3_tail_prime_mem hq)
    have hw : 0 ≤ w q := sub_nonneg.mpr ((div_le_one (show 0<0.43*L by linarith)).mpr
      ((Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le hl)).mpr hr))
    have ht := r3_tail_trial_range h200 q
    have hu := r3_paper_upper_trial (s:=r3TailTrial L q) heven h42 hAP
      ((Real.log_nonneg (by norm_num : (1:ℝ)≤41)).trans ht.1) (Real.exp_le_exp.mpr ht.2) hq
    apply (mul_le_mul_of_nonneg_left hu hw).trans_eq
    have htot : (q.totient:ℝ) = (q:ℝ)-1 := by
      rw [Nat.totient_prime hprime,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hprime.ne_zero),Nat.cast_one]
    rw [htot]
    dsimp only [c,X,E,r3TailDensity]
    have hq2 : (1:ℝ)<q := by exact_mod_cast hprime.one_lt
    field_simp [hV.ne',(sub_pos.mpr hq2).ne']
    <;> ring
  have upper := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at upper
  have hS := r3_weighted_score N heven hN h42 hAP
  dsimp only at hS
  rw [r3_cutoff_from_seventy (by linarith),r3LargeCutoff,paperRichertWeight,Real.log_exp] at hS
  change S 1-(∑ q ∈ r3TailPrimes L,w q*S q)/(72/43) -
    X*((∑ q ∈ r3TailPrimes L,1/((q:ℝ)*((q:ℝ)-1))) + weightedReductionError L)
    ≤ L*(representationCount N:ℝ) at hS
  have hsquare := reciprocal_consecutive_tail (r3TailPrimes L) (Real.exp (0.06*L))
    (Real.one_lt_exp_iff.mpr (by linarith)) (fun q hq => (mem_r3PrimeBin.mp (r3_tail_prime_mem hq)).2.1)
  have hm := mul_le_mul_of_nonneg_left hsquare hX
  change X*V*(r3LowerCoefficient (0.06*L)-(43/72)*(∑ q ∈ r3TailPrimes L,w q*r3TailDensity q*c q)) -
      E*((r3LowerCount (0.06*L):ℝ)+(43/72)*(∑ q ∈ r3TailPrimes L,w q*(r3UpperCount (r3TailTrial L q):ℝ))) -
      X*(weightedReductionError L + 1/(Real.exp (0.06*L)-1)) ≤ _
  nlinarith only [hm,hS,low,upper]

end OnePlusThree

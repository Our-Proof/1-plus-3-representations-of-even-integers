import OnePlusThree.R3LowEndpoints
import OnePlusThree.R3LowScore
import OnePlusThree.R3PrimeMass

namespace OnePlusThree

theorem r3_low_range (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    {N : ℕ} (heven : Even N) (hN : 1 < N) (hAP : PaperProgressionEstimate N)
    (hL : 42.83 ≤ Real.log N) (hU : Real.log N ≤ 70) :
    0.485*(N:ℝ)/(Real.log N)^2 < representationCount N := by
  have hI : Real.log N ∈ Set.Icc 42.83 70 := ⟨hL,hU⟩
  have hpos : 0 < Real.log N := by linarith
  have hNR : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hnum : Real.exp (4.2:ℝ) < 67 := by r3_decimal
  have hcut : r3SmallCutoff (Real.log N) ≤ 67 := max_le (by norm_num)
    ((Real.exp_le_exp.mpr (show 0.06*Real.log N ≤ 4.2 by linarith)).trans hnum.le)
  have hs := r3Low_score heven hN hI hcut (r3Low_tangent_uniform hI) hAP
    (fun _ ha hab S hS => r3PrimeWeighted src grh ha hab S hS)
  have deficit := r3Low_concave_min r3Low_excess_concave
    r3Low_excess_endpoints.1 r3Low_excess_endpoints.2 hI
  have hfin := r3Low_representation hL hNR (R := (representationCount N : ℝ)) (by linarith)
  have hres := (lt_div_iff₀ hNR).mp hfin
  exact (div_lt_iff₀ (sq_pos_of_pos hpos)).mpr hres

end OnePlusThree

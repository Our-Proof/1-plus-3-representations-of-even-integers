import OnePlusThree.R3PrimeCount
import OnePlusThree.R3PrimeMassPartial

namespace OnePlusThree

/-- The upper Chebyshev estimate used by the counting arguments, from the
integrated explicit formula and the same primitive-character GRH. -/
theorem r3_theta_upper_from_grh (src : R3RiemannPrimeSource) (grh : PrimitiveDirichletGRH)
    (x : ℝ) (hx : 40 ≤ x) : Chebyshev.theta x ≤ 1.2*x :=
  r3_theta_upper_of_secants
    (fun _ hx => r3PsiSecants_right hx (fun _ ht => r3PsiRemainder_bound src grh ht)) hx

end OnePlusThree

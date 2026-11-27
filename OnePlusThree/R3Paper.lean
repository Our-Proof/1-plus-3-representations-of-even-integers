import OnePlusThree.R3Literature
import OnePlusThree.R3LowRange
import OnePlusThree.R3MiddleRange
import OnePlusThree.R3TailConclusion
import OnePlusThree.R3Conclusion
import OnePlusThree.R3SieveSupport
import OnePlusThree.R3SieveExact

namespace OnePlusThree

/-- The strict quantitative inequality in the four-section manuscript. -/
theorem r3_manuscript_quantitative (grh : PrimitiveDirichletGRH) (literature : R3Literature)
    (N : ℕ) (heven : Even N) (hL : 42.83 ≤ Real.log N) :
    0.410*(N:ℝ)/(Real.log N)^2 < (representationCount N:ℝ) := by
  have hN : 1 < N := by
    by_contra! h
    interval_cases N <;> norm_num at hL
  have progressions := r3_paperProgressionEstimate literature.toCyclotomic grh hL
  exact r3_from_three_ranges N hL
    (r3_low_range literature.toRiemannPrime grh heven hN progressions)
    (r3_middle_range literature.toRiemannPrime grh heven hN progressions)
    (fun h => r3_tail_range literature.toRiemannPrime grh heven hN h progressions)

/-- Every even integer at least four has the stated representation. -/
theorem r3_manuscript_representation (grh : PrimitiveDirichletGRH) (literature : R3Literature)
    (goldbach : OliveiraHerzogPardiCitation) (N : ℕ) (heven : Even N) (hfour : 4 ≤ N) :
    ∃ p m : ℕ, p.Prime ∧ 2 ≤ m ∧ ArithmeticFunction.cardFactors m ≤ 3 ∧ p+m=N :=
  r3_existence_of_quantitative goldbach N heven hfour
    (r3_manuscript_quantitative grh literature N heven)

end OnePlusThree

module

public import OnePlusThree.WeightedAssembly
public import OnePlusThree.ProgressionAssembly

public section

namespace OnePlusThree

/-- The uniform input used by the weighted reduction, obtained from the
per-modulus cyclotomic formula, primitive Dirichlet GRH, and the scalar
endpoint bound at log N = 42.83. -/
theorem paperProgressionEstimate_of_cyclotomic_formula {N : ℕ}
    {zeroIndex characterIndex : ℕ → Type*}
    (hL : 42.83 ≤ Real.log N)
    (formula : ∀ d : ℕ, Odd d → (d : ℝ) ≤ Real.sqrt N → d.Coprime N →
      CyclotomicProgressionFormula N d (zeroIndex d) (characterIndex d))
    (hGRH : ∀ (q : ℕ) [NeZero q] (c : DirichletCharacter ℂ q), c.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction c s = 0 → s.re = 1 / 2)
    (hendpoint : (3 * 42.83 + 10 + 30 / 42.83 : ℝ) ≤ Real.exp (42.83 / 2) / 800) :
    PaperProgressionEstimate N := by
  intro d hodd hlevel hcop
  rw [paperProgressionMass_eq_vonMangoldt]
  exact progression_lemma_two hL hodd hlevel hcop (formula d hodd hlevel hcop) hGRH hendpoint

end OnePlusThree

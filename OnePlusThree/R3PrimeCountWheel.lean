import OnePlusThree.PrimeBins
import Mathlib.Data.Nat.Totient

open scoped BigOperators
namespace OnePlusThree

noncomputable def r3CoprimeIntegers (w : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun k => k.Coprime w)

private theorem mem_r3CoprimeIntegers {w k : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    k ∈ r3CoprimeIntegers w x ↔ 1 ≤ k ∧ (k : ℝ) ≤ x ∧ k.Coprime w := by
  simp only [r3CoprimeIntegers, Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hx]
  tauto

private theorem r3_count_sieve_step {w p : ℕ} (hp : p.Prime) (hw : p.Coprime w)
    (x : ℝ) (hx : 0 ≤ x) :
    ((r3CoprimeIntegers (p*w) x).card : ℝ) =
      (r3CoprimeIntegers w x).card - (r3CoprimeIntegers w (x/p)).card := by
  classical
  have hp₀ := hp.pos
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp₀
  have hx' : 0 ≤ x/(p:ℝ) := div_nonneg hx hp'.le
  have good : (r3CoprimeIntegers w x).filter (fun k => ¬p ∣ k) =
      r3CoprimeIntegers (p*w) x := by
    ext k
    simp only [Finset.mem_filter, mem_r3CoprimeIntegers hx, Nat.coprime_mul_iff_right,
      Nat.coprime_comm (n := k) (m := p), hp.coprime_iff_not_dvd]
    tauto
  have bad : (r3CoprimeIntegers w x).filter (p ∣ ·) =
      (r3CoprimeIntegers w (x/p)).image (p * ·) := by
    ext k
    constructor
    · intro h
      obtain ⟨hk, j, rfl⟩ := Finset.mem_filter.mp h
      obtain ⟨hlo, hhi, hc⟩ := (mem_r3CoprimeIntegers hx).mp hk
      refine Finset.mem_image.mpr ⟨j, (mem_r3CoprimeIntegers hx').mpr ⟨?_, ?_, ?_⟩, rfl⟩
      · by_contra! hz
        have heq : j = 0 := by omega
        simp [heq] at hlo
      · apply (le_div_iff₀ hp').mpr
        simpa [Nat.cast_mul, mul_comm] using hhi
      · exact (Nat.coprime_mul_iff_left.mp hc).2
    · rintro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hlo,hhi,hc⟩ := (mem_r3CoprimeIntegers hx').mp hj
      refine Finset.mem_filter.mpr ⟨(mem_r3CoprimeIntegers hx).mpr ⟨?_, ?_, ?_⟩, dvd_mul_right ..⟩
      · exact Nat.mul_pos hp₀ hlo
      · simpa [Nat.cast_mul, mul_comm] using (le_div_iff₀ hp').mp hhi
      · exact Nat.coprime_mul_iff_left.mpr ⟨hw,hc⟩
  have hinj : Function.Injective (p * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp₀ h
  have hcard := Finset.card_filter_add_card_filter_not (s := r3CoprimeIntegers w x) (p := (p ∣ ·))
  rw [good, bad, Finset.card_image_of_injective _ hinj] at hcard
  rw [eq_sub_iff_add_eq]
  exact_mod_cast (by omega : (r3CoprimeIntegers (p*w) x).card +
    (r3CoprimeIntegers w (x/p)).card = (r3CoprimeIntegers w x).card)

/-- Upper and lower discrepancies for a nonempty squarefree sieve.
The first prime costs one floor unit in each direction. Each further
prime doubles that error through the exact difference of two counts. -/
private def r3_wheel_discrepancy (w : ℕ) (density error : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → |((r3CoprimeIntegers w x).card : ℝ) - density*x| ≤ error

private theorem r3_wheel_one_prime {p : ℕ} (hp : p.Prime) :
    r3_wheel_discrepancy p (1 - 1/(p:ℝ)) 1 := by
  intro x hx
  have hx' : 0 ≤ x/(p:ℝ) := by positivity
  have one (t : ℝ) : (r3CoprimeIntegers 1 t).card = ⌊t⌋₊ := by
    simp [r3CoprimeIntegers, Nat.card_Icc]
  have step := r3_count_sieve_step hp (Nat.coprime_one_right p) x hx
  rw [mul_one, one, one] at step
  rw [step, abs_le]
  have h₀ := Nat.floor_le hx
  have h₁ := Nat.lt_floor_add_one x
  have h₂ := Nat.floor_le hx'
  have h₃ := Nat.lt_floor_add_one (x/(p:ℝ))
  rw [show (1-1/(p:ℝ))*x = x - x/p by ring]
  constructor <;> linarith only [h₀,h₁,h₂,h₃]

private theorem r3_wheel_add_prime {p w : ℕ} {a e : ℝ} (hp : p.Prime) (hw : p.Coprime w)
    (h : r3_wheel_discrepancy w a e) :
    r3_wheel_discrepancy (p*w) ((1-1/(p:ℝ))*a) (2*e) := by
  intro x hx
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h₁ := abs_le.mp (h x hx)
  have h₂ := abs_le.mp (h (x/p) (div_nonneg hx hp'.le))
  rw [r3_count_sieve_step hp hw x hx, abs_le]
  rw [show (1-1/(p:ℝ))*a*x = a*x-a*(x/p) by ring]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem r3_wheel_23_count (x : ℝ) (hx : 0 ≤ x) :
    ((r3CoprimeIntegers 223092870 x).card : ℝ) ≤ 0.164*x+256 := by
  have h₂ := r3_wheel_one_prime (p := 2) (by decide)
  have h₃ := r3_wheel_add_prime (p := 3) (by decide) (by decide) h₂
  have h₅ := r3_wheel_add_prime (p := 5) (by decide) (by decide) h₃
  have h₇ := r3_wheel_add_prime (p := 7) (by decide) (by decide) h₅
  have h₁₁ := r3_wheel_add_prime (p := 11) (by decide) (by decide) h₇
  have h₁₃ := r3_wheel_add_prime (p := 13) (by decide) (by decide) h₁₁
  have h₁₇ := r3_wheel_add_prime (p := 17) (by decide) (by decide) h₁₃
  have h₁₉ := r3_wheel_add_prime (p := 19) (by decide) (by decide) h₁₇
  have h₂₃ := r3_wheel_add_prime (p := 23) (by decide) (by decide) h₁₉
  have hu := (abs_le.mp (h₂₃ x hx)).2
  norm_num at hu
  linarith

theorem r3_prime_count_after_58 (x : ℝ) (hx : 0 ≤ x) :
    (((primesThroughReal x).filter (fun p => 58 < p)).card : ℝ) ≤ 0.164*x+256 := by
  apply le_trans _ (r3_wheel_23_count x hx)
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro p h
  obtain ⟨hx₁,h₅₈⟩ := Finset.mem_filter.mp h
  obtain ⟨hpₓ,hp⟩ := mem_primesThroughReal.mp hx₁
  apply (mem_r3CoprimeIntegers hx).mpr ⟨hp.one_lt.le,hpₓ,?_⟩
  apply hp.coprime_iff_not_dvd.mpr
  intro hdiv
  rw [show (223092870:ℕ) = 2*3*5*7*11*13*17*19*23 by decide] at hdiv
  simp only [hp.dvd_mul] at hdiv
  rcases hdiv with ((((((((h|h)|h)|h)|h)|h)|h)|h)|h)
  all_goals have := Nat.le_of_dvd (by decide) h; omega

end OnePlusThree

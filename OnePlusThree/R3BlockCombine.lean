import OnePlusThree.R3SieveCombine
import OnePlusThree.R3Scalar
import Mathlib.Analysis.SpecialFunctions.Exp

namespace OnePlusThree

theorem r3_block_relative_upper_exp (bs : List (ℝ×ℝ)) (hn : ∀ b ∈ bs, 0 ≤ b.1) :
    r3RelativeUpper bs ≤ Real.exp (bs.map Prod.fst).sum := by
  induction bs with
  | nil => simp [r3RelativeUpper]
  | cons b bs ih =>
    rcases b with ⟨d,e⟩
    have hd : 0 ≤ d := hn (d,e) (by simp)
    have ht : ∀ b ∈ bs, 0 ≤ b.1 := fun b hb => hn b (List.mem_cons_of_mem _ hb)
    simp only [r3RelativeUpper, List.map_cons, List.sum_cons, Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp d]) (ih ht)
      (zero_le_one.trans (r3Upper_relative_bounds bs ht).1) (Real.exp_pos d).le

theorem r3_block_relative_pairs (bs : List (ℝ×ℝ)) :
    r3RelativePairs bs ≤ (bs.map Prod.fst).sum^2 / 2 := by
  induction bs with
  | nil => simp [r3RelativePairs]
  | cons b bs ih =>
    rcases b with ⟨d,e⟩
    simp only [r3RelativePairs, List.map_cons, List.sum_cons]
    nlinarith only [ih, sq_nonneg d]

/-- The contribution of pairs of exceptional blocks is separated into
the pair of leading blocks, the mixed pairs and the pairs within the tail. -/
theorem r3_block_relative_enclosure (tail : List (ℝ×ℝ)) {d₀ d₁ e₀ e₁ u₀ u₁ l₀ l₁ U E : ℝ}
    (h : ∀ b ∈ (d₀,e₀)::(d₁,e₁)::tail, 0 ≤ b.1 ∧ 0 ≤ b.2)
    (hd₀ : d₀ ≤ u₀) (hd₁ : d₁ ≤ u₁) (he₀ : e₀ ≤ l₀) (he₁ : e₁ ≤ l₁)
    (hU : (tail.map Prod.fst).sum ≤ U) (hE : (tail.map Prod.snd).sum ≤ E) :
    let upper := (1+u₀)*(1+u₁)*Real.exp U
    r3RelativeUpper ((d₀,e₀)::(d₁,e₁)::tail) ≤ upper ∧
    1-upper*(l₀+l₁+E+u₀*u₁+(u₀+u₁)*U+U^2/2) ≤ r3RelativeLower ((d₀,e₀)::(d₁,e₁)::tail) := by
  have hn₀ := h (d₀,e₀) (by simp)
  have hn₁ := h (d₁,e₁) (by simp)
  dsimp only at hn₀ hn₁
  have ht : ∀ b ∈ tail, 0 ≤ b.1 ∧ 0 ≤ b.2 := fun b hb =>
    h b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have hts : 0 ≤ (tail.map Prod.fst).sum := List.sum_nonneg (by
    rintro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact (ht b hb).1)
  have hte : 0 ≤ (tail.map Prod.snd).sum := List.sum_nonneg (by
    rintro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact (ht b hb).2)
  have htop := (r3_block_relative_upper_exp tail (fun b hb => (ht b hb).1)).trans
    (Real.exp_le_exp.mpr hU)
  have htu := zero_le_one.trans (r3Upper_relative_bounds tail (fun b hb => (ht b hb).1)).1
  have hfirst : 0 ≤ 1+u₀ := by linarith [hn₀.1]
  have hsecond : 0 ≤ 1+u₁ := by linarith [hn₁.1]
  dsimp only
  have hu : r3RelativeUpper ((d₀,e₀)::(d₁,e₁)::tail) ≤ (1+u₀)*(1+u₁)*Real.exp U := by
    simp only [r3RelativeUpper, mul_assoc]
    exact mul_le_mul (by linarith) (mul_le_mul (by linarith) htop htu hsecond)
      (mul_nonneg (by linarith [hn₁.1]) htu) hfirst
  refine ⟨hu, le_trans ?_ (r3Lower_relative_bound _ h)⟩
  apply sub_le_sub_left
  have hpairs : r3RelativePairs tail ≤ U^2/2 :=
    (r3_block_relative_pairs tail).trans (by gcongr)
  have hcost : (((d₀,e₀)::(d₁,e₁)::tail).map Prod.snd).sum +
      r3RelativePairs ((d₀,e₀)::(d₁,e₁)::tail) ≤ l₀+l₁+E+u₀*u₁+(u₀+u₁)*U+U^2/2 := by
    simp only [List.map_cons, List.sum_cons, r3RelativePairs]
    have h01 := mul_le_mul hd₀ hd₁ hn₁.1 (hn₀.1.trans hd₀)
    have hmix := mul_le_mul (add_le_add hd₀ hd₁) hU hts (add_nonneg (hn₀.1.trans hd₀) (hn₁.1.trans hd₁))
    nlinarith only [h01,hmix,hpairs,hE,he₀,he₁]
  have hpos : 0 ≤ l₀+l₁+E+u₀*u₁+(u₀+u₁)*U+U^2/2 := by
    have := hn₀.2.trans he₀
    have := hn₁.2.trans he₁
    have := hte.trans hE
    have := hn₀.1.trans hd₀
    have := hn₁.1.trans hd₁
    have := hts.trans hU
    positivity
  exact mul_le_mul_of_nonneg_right hu hpos |>.trans' (mul_le_mul_of_nonneg_left hcost
    (zero_le_one.trans (r3Upper_relative_bounds _ (fun b hb => (h b hb).1)).1))

theorem r3_block_main_large_numbers :
    (1+0.0356:ℝ)*(1+0.0614)*Real.exp 0.005 < 1.105 ∧
    0.974 < 1-((1+0.0356)*(1+0.0614)*Real.exp 0.005)*
      (0.0068+0.0127+0.00071+0.0356*0.0614+(0.0356+0.0614)*0.005+0.005^2/2) := by
  constructor <;> r3_decimal

theorem r3_block_main_short_numbers :
    (1+0.0614:ℝ)*(1+0.020) < 1.083 ∧
    (0.98 : ℝ) < 1-((1+0.0614)*(1+0.020))*(0.0127+0.003+0.0614*0.020) := by
  constructor <;> norm_num

end OnePlusThree

import OnePlusThree.R3SieveProgressions
import OnePlusThree.R3SieveGeometry

namespace OnePlusThree

noncomputable abbrev r3UpperCount (s : ℝ) := (r3UpperFamily (r3ExactSmall s) (r3ChosenBlocks s)).length
noncomputable abbrev r3LowerCount (s : ℝ) := (r3LowerFamily (r3ExactSmall s) (r3ChosenBlocks s)).length
noncomputable abbrev r3UpperCoefficient (s : ℝ) := r3RelativeUpper (r3DeficitList (r3ChosenBlocks s) finiteBinDensity)
noncomputable abbrev r3LowerCoefficient (s : ℝ) := r3RelativeLower (r3DeficitList (r3ChosenBlocks s) finiteBinDensity)

private theorem density_eq {p : ℕ} (hp : 1 ≤ p) :
    finiteBinDensity p = 1/((p:ℝ)-1) := by simp [finiteBinDensity, Nat.cast_sub hp, one_div]

theorem r3Chosen_volume {s : ℝ} (hs : 0 ≤ s) :
    rosserVolume finiteBinDensity (r3PrimeList (r3ExactSmall s) (r3ChosenBlocks s)) =
      tailSieveVolume (Real.exp s) := by
  obtain ⟨hn,hm⟩ := r3PrimeList_chosen hs
  unfold rosserVolume
  rw [← List.prod_toFinset _ hn, hm, tailSieveVolume_eq_prod]
  exact Finset.prod_congr rfl (fun p hp => by
    rw [density_eq (by have := (mem_oddPrimesBefore.mp hp).2.2; omega)])

theorem r3Chosen_models {s : ℝ} (hs : 0 ≤ s) :
    r3Value finiteBinDensity (r3UpperFamily (r3ExactSmall s) (r3ChosenBlocks s)) =
      tailSieveVolume (Real.exp s)*r3UpperCoefficient s ∧
    r3Value finiteBinDensity (r3LowerFamily (r3ExactSmall s) (r3ChosenBlocks s)) =
      tailSieveVolume (Real.exp s)*r3LowerCoefficient s := by
  rw [← r3Chosen_volume hs]
  apply r3Families_model _ _ _ (r3ChosenBlocks_nodup _)
  intro b hb
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  apply Finset.prod_pos
  intro p hp
  have hmem : p ∈ r3GeometricBlock s j := by simpa using hp
  have h3 := (mem_r3GeometricBlock.mp hmem).2.1
  have hr : (3:ℝ) ≤ p := by exact_mod_cast h3
  rw [density_eq (by omega)]
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

private theorem chosen_at {N b : ℕ} {s y : ℝ} (heven : Even N)
    (hL : 42.83 ≤ Real.log N) (hAP : PaperProgressionEstimate N) (hs : 0 ≤ s)
    (hy : Real.exp s ≤ y) (hb : b = 1 ∨ b.Prime ∧ Odd b ∧ (b:ℝ) ≤ y ∧ Real.exp s ≤ (b:ℝ)) :
    let X := (N:ℝ)/2/(b.totient:ℝ)
    let E := 0.27*Real.log N*Real.sqrt N
    X*(tailSieveVolume (Real.exp s)*r3LowerCoefficient s) - E*r3LowerCount s ≤
        paperSiftMass N (∏ p ∈ oddSievePrimesBelow (Real.exp s), p) b y ∧
      paperSiftMass N (∏ p ∈ oddSievePrimesBelow (Real.exp s), p) b y ≤
        X*(tailSieveVolume (Real.exp s)*r3UpperCoefficient s) + E*r3UpperCount s := by
  obtain ⟨hn,hm⟩ := r3PrimeList_chosen hs
  have hmem (p) (hp : p ∈ r3PrimeList (r3ExactSmall s) (r3ChosenBlocks s)) :
      (p:ℝ) < Real.exp s ∧ p.Prime ∧ Odd p := by
    apply mem_oddSievePrimesBelow.mp
    change p ∈ oddPrimesBefore (Real.exp s)
    rw [← hm]
    exact List.mem_toFinset.mpr hp
  have hb' : b = 1 ∨ b.Prime ∧ Odd b ∧ (b:ℝ) ≤ y := hb.imp_right fun h => ⟨h.1,h.2.1,h.2.2.1⟩
  have hcop (p) (hp : p ∈ r3PrimeList (r3ExactSmall s) (r3ChosenBlocks s)) : b.Coprime p := by
    rcases hb with rfl | h
    · simp
    · have hlt := (hmem p hp).1.trans_le h.2.2.2
      exact (Nat.coprime_primes h.1 (hmem _ hp).2.1).mpr (by intro h; subst p; exact hlt.false)
  have bounds := r3_paper_sift_estimates heven hL hAP hb' _ _ hn (r3ChosenBlocks_nodup _)
    (fun p hp => ⟨(hmem p hp).2.1,(hmem p hp).2.2,(hmem p hp).1.le.trans hy⟩) hcop
  dsimp only at bounds ⊢
  obtain ⟨hu,hl⟩ := r3Chosen_models hs
  rwa [hu,hl,r3PrimeList_chosen_prod hs] at bounds

/-- Lower estimate for the actual sift at the requested cutoff. -/
theorem r3_paper_lower {N : ℕ} {s y : ℝ} (heven : Even N) (hL : 42.83 ≤ Real.log N)
    (hAP : PaperProgressionEstimate N) (hs : 0 ≤ s) (hy : Real.exp s ≤ y) :
    (N:ℝ)/2 * (tailSieveVolume (Real.exp s)*r3LowerCoefficient s) -
        0.27*Real.log N*Real.sqrt N*r3LowerCount s ≤
      paperSiftMass N (∏ p ∈ oddSievePrimesBelow (Real.exp s), p) 1 y := by
  simpa using (chosen_at heven hL hAP hs hy (Or.inl rfl : (1:ℕ) = 1 ∨ _)).1

/-- Every admissible trial is an upper estimate for the full sift at z. -/
theorem r3_paper_upper_trial {N q : ℕ} {s z y : ℝ} (heven : Even N) (hL : 42.83 ≤ Real.log N)
    (hAP : PaperProgressionEstimate N) (hs : 0 ≤ s) (hv : Real.exp s ≤ z)
    (hq : q ∈ oddSievePrimesBelow y \ oddSievePrimesBelow z) :
    paperSiftMass N (∏ p ∈ oddSievePrimesBelow z, p) q y ≤
      (N:ℝ)/2/(q.totient:ℝ) * (tailSieveVolume (Real.exp s)*r3UpperCoefficient s) +
        0.27*Real.log N*Real.sqrt N*r3UpperCount s := by
  obtain ⟨hy,hz⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hqy,hp,ho⟩ := mem_oddSievePrimesBelow.mp hy
  have hzq : z ≤ (q:ℝ) := le_of_not_gt fun h => hz (mem_oddSievePrimesBelow.mpr ⟨h,hp,ho⟩)
  exact (paperSiftMass_antitone_dvd N q y (oddSieveProduct_dvd_of_le hv)).trans
    (chosen_at heven hL hAP hs (hv.trans (hzq.trans hqy.le))
      (Or.inr ⟨hp,ho,hqy.le,hv.trans hzq⟩)).2

end OnePlusThree

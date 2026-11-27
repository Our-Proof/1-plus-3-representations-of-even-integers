import OnePlusThree.R3PrimeMassDefs

noncomputable section

namespace OnePlusThree

structure R3MiddleRow where
  left : ℝ
  right : ℝ
  volumeLower : ℝ
  mainUpper : ℝ
  progressionUpper : ℝ
  squareUpper : ℝ
  resultLower : ℝ

def r3MiddleRow : Fin 6 → R3MiddleRow
  | 0 => ⟨70,78,10.43,0.8084,0.0520,0.0379,0.431⟩
  | 1 => ⟨78,90,10.52,0.8139,0.0540,0.0248,0.464⟩
  | 2 => ⟨90,110,10.62,0.8255,0.0492,0.0133,0.493⟩
  | 3 => ⟨110,145,11.56,0.8482,0.0376,0.0044,0.524⟩
  | 4 => ⟨145,178,11.65,0.8551,0.0091,0.0007,0.676⟩
  | _ => ⟨178,200,11.69,0.9015,0.0034,0.0002,0.443⟩

structure R3Five (α : Type) where
  first : α
  second : α
  third : α
  fourth : α
  fifth : α

/-- The five logarithmic inner sieve cutoffs. -/
noncomputable def r3MiddleTrials (L : ℝ) : R3Five ℝ :=
  ⟨min (0.06*L) (3*Real.log 41), (0.06*L+Real.log 41)/2, Real.log 41, Real.log 14, Real.log 6⟩

/-- The five logarithmic outer-prime endpoints, including b. -/
def r3MiddleEnds (L : ℝ) : R3Five ℝ :=
  ⟨L/4-6, 0.35*L-11.5, L/2-15, min (0.43*L) (L/2-9), 0.43*L⟩

noncomputable def r3MiddleVolume (A : ℝ) : ℝ :=
  let a := 0.06*A
  let first := 0.19746*Real.log 41/0.06 * Real.exp (-r3PrimeEta (Real.log 41) a-2/39)
  if Real.log 240 ≤ a then
    max first (0.133*Real.log 240/0.06 * Real.exp (-r3PrimeEta (Real.log 240) a-2/238))
  else first

noncomputable def r3MiddleG (u : ℝ) : ℝ :=
  let t := Real.log 41
  let h := Real.log (u/t) + r3PrimeEta t u + 1/40
  1 + min 0.0614 (r3PrimeVolumeBound t u * h^5/120 * (1-h/6+h^2/42+1/16))

def R3Five.prefixMax (g : R3Five ℝ) : R3Five ℝ :=
  let g2 := max g.first g.second
  let g3 := max g2 g.third
  let g4 := max g3 g.fourth
  ⟨g.first, g2, g3, g4, max g4 g.fifth⟩

/-- Main-term coefficients before taking their running maxima. At an equal
pair of endpoints the first volume ratio is exactly one. -/
noncomputable def r3MiddleCoefficients (A B : ℝ) : R3Five ℝ :=
  let aA := 0.06*A
  let aB := 0.06*B
  let t := Real.log 41
  let uA := (aA+t)/2
  let uB := (aB+t)/2
  let v := min aB (3*t)
  let ratio := r3PrimeVolumeBound t aB
  ⟨r3MiddleG v * (if aB ≤ 3*t then 1 else r3PrimeVolumeBound v aB),
    r3MiddleG uB * (aB/uB) * Real.exp (r3PrimeEta uA aA + 2/(Real.exp uA-2)),
    ratio, (0.2578125/0.19746)*ratio, (0.375/0.19746)*ratio⟩

noncomputable def r3MiddleMain (A B : ℝ) : ℝ :=
  let g := (r3MiddleCoefficients A B).prefixMax
  let s := r3MiddleEnds A
  let b := 0.43*A
  (g.first*r3PrimeW (0.06*A) b + (g.second-g.first)*r3PrimeW s.first b +
    (g.third-g.second)*r3PrimeW s.second b + (g.fourth-g.third)*r3PrimeW s.third b +
    (g.fifth-g.fourth)*r3PrimeW s.fourth b) / (72/43)

/-- The prime-count alternative is available from logarithmic cutoff eight. -/
noncomputable def r3MiddleP (c d : ℝ) : ℝ :=
  if 8 ≤ c then min ((1-23*Real.exp (-d))/3) (2/c+4*Real.exp (-c))
  else (1-23*Real.exp (-d))/3

noncomputable def r3MiddleQ (A B : ℝ) : R3Five ℝ :=
  let t := Real.log 41
  let aA := 0.06*A
  let aB := 0.06*B
  let p0 := r3MiddleP (min aA (3*t)) (min aB (3*t))
  let p1 := r3MiddleP ((aA+t)/2) ((aB+t)/2)
  ⟨(2^11/24)*p0^4*B^2*Real.exp (-0.01*B-6),
   (2^11/24)*41^2*p1^4*A^2*Real.exp (-0.03*A-11.5),
   2048*B^2*Real.exp (-15),
   32*B^2*min (Real.exp (-9)) (Real.exp (-0.07*A)),
   4*A^2*Real.exp (-0.07*A)⟩

noncomputable def r3MiddleC (s b : ℝ) : ℝ :=
  let first := 0.164*(1+(1-s)/b) + 256*Real.exp (-s)
  if 16 ≤ s then min first ((2/s)*(1-s/b+2/b)+Real.exp (-s/2)/b) else first

noncomputable def r3MiddleProgression (A B : ℝ) : ℝ :=
  let q := r3MiddleQ A B
  let s := r3MiddleEnds A
  let v := r3MiddleVolume A
  let b := 0.43*A
  0.54*(r3MiddleC s.first b*q.first + r3MiddleC s.second b*q.second +
    r3MiddleC s.third b*q.third + r3MiddleC s.fourth b*q.fourth +
    r3MiddleC s.fifth b*q.fifth)/((72/43)*v) +
    0.54*A^2*2^11*16*Real.exp (-0.2*A)/(v*3^5*120)

noncomputable def r3MiddleSquare (A : ℝ) : ℝ :=
  A/r3MiddleVolume A * (1/(3*(Real.exp (0.06*A)-2)) +
    2/(Real.exp (0.06*A)-2)^2 + 9*A*Real.exp (-A/4))

def R3MiddleRow.printedResult (r : R3MiddleRow) : ℝ :=
  r.volumeLower*(0.981-r.mainUpper-r.progressionUpper-r.squareUpper)/2

theorem r3Middle_printed (i : Fin 6) :
    (r3MiddleRow i).resultLower < (r3MiddleRow i).printedResult ∧
    (0.431 : ℝ) ≤ (r3MiddleRow i).resultLower := by
  fin_cases i <;> norm_num [r3MiddleRow, R3MiddleRow.printedResult]

def R3MiddleRow.Comparisons (r : R3MiddleRow) : Prop :=
  r.volumeLower < r3MiddleVolume r.left ∧ r3MiddleMain r.left r.right < r.mainUpper ∧
  r3MiddleProgression r.left r.right < r.progressionUpper ∧ r3MiddleSquare r.left < r.squareUpper ∧
  r.resultLower < r.printedResult

end OnePlusThree

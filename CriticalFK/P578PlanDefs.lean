import CriticalFK.I01StatementsActual10

/-! Lemma 10.15: finite marked words, the windows of the synthetic experiment, and
the independent statements from which the lemma is assembled in `P578Plan`. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P578
open CriticalFK.I01

abbrev Move := F14.Step × S08.Filling

def moveMass (m : Move) : ℝ≥0∞ := S20.markedContentLaw {m}

/-- Reference mass of a finite marked word with all its fillings. -/
def wordMass (w : List Move) : ℝ≥0∞ := (w.map moveMass).prod

/-- Total increment of coordinate `a`; the same summand as in `SegmentTrace.path`. -/
def wsum (w : List Move) (a : Fin 2) : ℤ :=
  (w.map fun x => if (S08.forgetStep x.1).1 = (if a = 0 then .left else .right)
    then (S08.forgetStep x.1).2 else 0).sum

/-- All partial sums of both coordinates are at most `ρ`. -/
def Stays (w : List Move) (ρ : ℝ) : Prop :=
  ∀ j ≤ w.length, ∀ a, |(wsum (w.take j) a : ℝ)| ≤ ρ

/-- The target slot `x` of a polygon with `p` slots is never reached or cut off. -/
def Survives (p x : ℕ) (w : List Move) : Prop := ∀ j ≤ w.length,
  1 ≤ (x : ℤ) + wsum (w.take j) 0 ∧ 1 ≤ (p : ℤ) - x + wsum (w.take j) 1

def coinTape {p : ℕ} (D : S03.Disk p) : Measure (List Bool) :=
  (Measure.pi fun _ : Fin (S03.diskLoops D) => coinLaw).map List.ofFn

/-- Law of a finite prefix of the targeted exploration, with complete fillings. -/
def PrefixLaw : Prop := ∀ (p x : ℕ) (w : List Move), Survives p x w →
  wordMass w * ENNReal.ofReal
      (S03.f ((p : ℤ) + wsum w 0 + wsum w 1).toNat / S03.f p) ≤
    ∫⁻ D, coinTape D {c | w <+: (targetedTrace ⟨p,D⟩ x c).steps} ∂S03.criticalDisk p

section Parameters
variable (e : PassageCase)
/-- Size of the prepared jump in units of `P`. -/
def jump : ℚ := 20 * (e.bound + e.regime.exterior + e.regime.separation + e.regime.D +
  e.regime.inset + 1)
/-- Allowed fluctuation of the preparation. -/
def slack : ℚ := e.regime.inset / 4
/-- Half width of the interval of sources. -/
def sourceWidth : ℚ := (e.regime.v / 10 - e.regime.inset) / 100
def design : TargetedDesign := ⟨100 * jump e, 101 * jump e, e.regime.outerBefore + 1⟩
def centre (r : ℝ) : ℕ := ⌊((design e).time : ℝ) * r⌋₊
def leadLength (r : ℝ) : ℕ := centre e r - outerCut e r false
def tailLength (r : ℝ) : ℕ := ⌈r⌉₊
end Parameters

def blockWord (B : S20.RawBlock S20.DiskPayload) : List Move :=
  B.moves.map fun m => (m.step, m.filling)

def PlainBlock (B : S20.RawBlock S20.DiskPayload) : Prop :=
  B.moves = (blockWord B).map plainMove

/-- No incidence names; all other records have reference mass zero. -/
def PlainRecord (R : PassageRecord) : Prop :=
  PlainBlock R.before ∧ PlainBlock R.after ∧ ∀ B, R.helper = some B → PlainBlock B

/-- The word up to the end of the main windows and the time after them. -/
def mainWord (R : PassageRecord) (A Gm Gp Z : List Move) : List Move :=
  A ++ (blockWord R.before ++ (Gm ++ (Gp ++ (blockWord R.after ++ Z))))

/-- The two omitted central gaps realize the four recorded offsets exactly. -/
def GapsFit (e : PassageCase) (r P : ℝ) (R : PassageRecord) (Gm Gp : List Move) : Prop :=
  (Gm.length = innerCut e r ∧ (∀ a, wsum Gm a = -R.mainOffsets 0 a) ∧
    Stays Gm ((e.regime.v : ℝ) / 20 * P)) ∧
  (Gp.length = innerCut e r ∧ (∀ a, wsum Gp a = R.mainOffsets 1 a) ∧
    Stays Gp ((e.regime.v : ℝ) / 20 * P))

/-- The sample has the design perimeter and its trace begins with `W`. -/
def MainSeen (e : PassageCase) (r P : ℝ) (y : TargetedSample) (W : List Move) : Prop :=
  100 * (jump e : ℝ) * P ≤ y.main.1 ∧ (y.main.1 : ℝ) ≤ 101 * (jump e : ℝ) * P ∧
  y.base = centre e r ∧ W <+: y.trace.steps

/-- Height of the recorded path at the outer cut of the protected half over the label. -/
def protectedCut (e : PassageCase) (r : ℝ) (R : PassageRecord) : ℤ :=
  cutValue R e.half (cutLength e r e.half.forward)

/-- The omitted initial gap of the helper which starts at the slot `s`, if the label
has the slot `y` and the anchors are `d₀` slots after and `d₁` slots before it. -/
def InnerFits (e : PassageCase) (r P : ℝ) (R : PassageRecord) (y d₀ d₁ : ℤ) (s : ℕ)
    (G : List Move) : Prop :=
  |((s : ℤ) - y : ℝ)| ≤ (sourceWidth e : ℝ) * P ∧ G.length = helperInner e r ∧
  wsum G 0 = R.helperOffsets 0 - d₀ + (s - y) ∧ wsum G 1 = R.helperOffsets 1 - d₁ - (s - y) ∧
  Stays G ((e.regime.v : ℝ) / 20 * P)

/-- The ordinary exploration of `J` from `s` shows the helper part of the record. -/
def InnerSeen (e : PassageCase) (r P : ℝ) (R : PassageRecord) (y d₀ d₁ : ℤ) (J : S08.Filling)
    (s x : ℕ) (coins : List Bool) : Prop :=
  ∃ E B G, reroot J.2 s = some E ∧ R.helper = some B ∧ InnerFits e r P R y d₀ d₁ s G ∧
    (G ++ blockWord B) <+: (targetedTrace ⟨J.1,E⟩ x coins).steps

def Shows (e : PassageCase) (r P : ℝ) (R : PassageRecord) (y : TargetedSample) : Prop :=
  y ∈ targetedBuffered e r P ∧ passageRecord e r P (targetedView e r y) = R

/-- Lattice mass of one omitted gap: every end point in a box, inside a larger box. -/
def OffsetMass : Prop := ∀ lam ζ κ : ℝ, 0 < lam → 0 < ζ → ζ < κ →
  ∃ c r₀ : ℝ, 0 < c ∧ ∀ r ≥ r₀, ∀ n : ℕ, |(n : ℝ) - lam * r| ≤ 1 →
    ∀ z : Fin 2 → ℤ, (∀ a, |(z a : ℝ)| ≤ ζ * unitPerimeter r) →
      ENNReal.ofReal (c / unitPerimeter r ^ 2) ≤
        ∑' w : List Move, if w.length = n ∧ (∀ a, wsum w a = z a) ∧
          Stays w (κ * unitPerimeter r) then wordMass w else 0

/-- Small fluctuations have probability bounded below. -/
def SmallMass : Prop := ∀ δ Λ : ℝ, 0 < δ → 0 < Λ → ∃ c r₀ : ℝ, 0 < c ∧ ∀ r ≥ r₀,
  ∀ n : ℕ, (n : ℝ) ≤ Λ * r → ENNReal.ofReal c ≤
    ∑' w : List Move, if w.length = n ∧ Stays w (δ * unitPerimeter r) then wordMass w else 0

/-- One step makes a prescribed large loss with probability of order `1/r`. -/
def LossMass : Prop := ∀ a b : ℝ, 0 < a → a < b → ∃ c r₀ : ℝ, 0 < c ∧ ∀ r ≥ r₀,
  ∀ side : F14.Side, ENNReal.ofReal (c / r) ≤
    ∑' j : ℕ, if a * unitPerimeter r ≤ j ∧ (j : ℝ) ≤ b * unitPerimeter r
      then S20.markedMass (.bridge side j) else 0

def ringStep (side : F14.Side) (runs : List ℕ) : F14.Step :=
  .face side (if side = .left then runs else runs.reverse)
def sideOf (a : Fin 2) : F14.Side := if a = 0 then .left else .right

def chunkLength (e : PassageCase) (P : ℝ) : ℕ := seamFar e P - seamNear e P + 1
def ChunkFits (e : PassageCase) (P : ℝ) (X : List ℕ) : Prop :=
  X.length = chunkLength e P ∧
    ∀ i ≤ X.length, |((X.take i).sum : ℝ) - i| < (e.regime.v : ℝ) / 1000 * P
def chunkMass (X : List ℕ) : ℝ≥0∞ := ENNReal.ofReal ((1/2 : ℝ) ^ (X.length + X.sum))

/-- A ring whose runs, read from corner `m`, contain both recorded chunks; the anchors
are at nearly the right distance from the label. -/
def RingFits (e : PassageCase) (P : ℝ) (X Y runs : List ℕ) (m : ℕ) : Prop :=
  (jump e : ℝ) * P ≤ runs.length ∧ (runs.length : ℝ) ≤ 2 * jump e * P ∧
  (runs.length : ℝ) / 2 ≤ runs.sum ∧ (runs.sum : ℝ) ≤ 2 * runs.length ∧
  (runs.drop (m - seamFar e P)).take (chunkLength e P) = X ∧
  (runs.drop (m + seamNear e P)).take (chunkLength e P) = Y ∧
  |((runs.take m).sum : ℝ) - (runs.take (m - seamNear e P)).sum - seamNear e P| ≤
    (e.regime.v : ℝ) / 250 * P ∧
  |((runs.take (m + seamNear e P)).sum : ℝ) - (runs.take m).sum - seamNear e P| ≤
    (e.regime.v : ℝ) / 250 * P

/-- One step is a large ring with prescribed chunks, with probability of order `1/r`
times the geometric mass of the chunks, uniformly in the place of the chunks. -/
def RingMass : Prop := ∀ e : PassageCase, e.regime.Valid → 0 < e.bound →
  ∃ c r₀ : ℝ, 0 < c ∧ ∀ r ≥ r₀, let P := unitPerimeter r
    ∀ (side : F14.Side) (m : ℕ → ℕ),
      (∀ k : ℕ, (jump e : ℝ) * P ≤ k → (k : ℝ) ≤ 2 * jump e * P →
        seamFar e P ≤ m k ∧ m k + seamFar e P + 1 ≤ k) →
      ∀ X Y, ChunkFits e P X → ChunkFits e P Y →
        ENNReal.ofReal (c / r) * (chunkMass X * chunkMass Y) ≤
          ∑' runs : List ℕ, if RingFits e P X Y runs (m runs.length)
            then S20.markedMass (ringStep side runs) else 0

/-- Windows, sizes and conclusion which the three readings have in common. -/
def Windows (e : PassageCase) (r P : ℝ) (R : PassageRecord) (A Gm Gp Z : List Move) : Prop :=
  A.length = leadLength e r ∧ Z.length = tailLength r ∧ GapsFit e r P R Gm Gp

def Wide (e : PassageCase) (P : ℝ) (W : List Move) : Prop := Stays W (10 * (jump e : ℝ) * P)

/-- No aperture, or the initial wall: a quiet preparation shows the record. -/
def QuietReading : Prop := ∀ (e : PassageCase) (d : ℕ), e.Valid d →
  (e.kind = .none ∨ e.kind = .initialWall) → ∃ r₀ : ℝ, ∀ r ≥ r₀, let P := unitPerimeter r
    ∀ R, RegularRecord e r P R → PlainRecord R → ∀ A Gm Gp Z, Windows e r P R A Gm Gp Z →
      Stays A ((slack e : ℝ) * P) → Stays Z ((slack e : ℝ) * P) →
      Wide e P (mainWord R A Gm Gp Z) ∧
      ∀ y, MainSeen e r P y (mainWord R A Gm Gp Z) → Shows e r P R y

/-- Corner of the label in the prepared ring (`a₁`: what the preparation adds later). -/
def ringIndex (e : PassageCase) (r : ℝ) (R : PassageRecord) (a₁ : ℤ) (k : ℕ) : ℕ :=
  if e.half.coordinate = 0 then (1 + protectedCut e r R - a₁).toNat
  else ((k : ℤ) - 2 + a₁ - protectedCut e r R).toNat

/-- A past positive aperture: the large ring in the preparation. -/
def GainReading : Prop := ∀ (e : PassageCase) (d : ℕ), e.Valid d → e.kind = .positive →
  ∃ r₀ : ℝ, ∀ r ≥ r₀, let P := unitPerimeter r
    ∀ R X Y, RegularRecord e r P R → PlainRecord R → R.seam = some (X,Y) →
    ∀ A₀ A₁ Gm Gp Z runs J,
      let A := A₀ ++ (ringStep (sideOf e.half.coordinate) runs, J) :: A₁
      let m := ringIndex e r R (wsum A₁ e.half.coordinate) runs.length
      let at' := fun i => ((runs.take i).sum : ℤ)
      Windows e r P R A Gm Gp Z → Stays A₀ ((slack e : ℝ) * P) → Stays A₁ ((slack e : ℝ) * P) →
      Stays Z ((slack e : ℝ) * P) → RingFits e P X.runs Y.runs runs m → J.1 = runs.sum →
      Wide e P (mainWord R A Gm Gp Z) ∧
      ∀ y, MainSeen e r P y (mainWord R A Gm Gp Z) → y.offspring e r = J ∧
        (InnerSeen e r P R (runs.sum - at' m) (at' m - at' (m - seamNear e P))
          (at' (m + seamNear e P) - at' m) J y.source y.innerTarget y.innerCoins →
          Shows e r P R y)

/-- Slot of the label in the disk which is lost (`z₀`: movement after the outer cut). -/
def lossSlot (e : PassageCase) (r : ℝ) (R : PassageRecord) (z₀ : ℤ) (j : ℕ) : ℤ :=
  if e.half.coordinate = 0 then protectedCut e r R + z₀ else j - (protectedCut e r R + z₀)

/-- A future loss (it also represents a final survivor): the large bridge after the windows. -/
def LossReading : Prop := ∀ (e : PassageCase) (d : ℕ), e.Valid d → e.kind = .negative →
  ∃ r₀ : ℝ, ∀ r ≥ r₀, let P := unitPerimeter r
    ∀ R, RegularRecord e r P R → PlainRecord R → ∀ A Gm Gp Z₀ Z₁ j J,
      let Z := Z₀ ++ (F14.Step.bridge (sideOf e.half.coordinate) j, J) :: Z₁
      Windows e r P R A Gm Gp Z → Stays A ((slack e : ℝ) * P) → Stays Z₀ ((slack e : ℝ) * P) →
      Stays Z₁ ((slack e : ℝ) * P) → (jump e : ℝ) * P ≤ j → (j : ℝ) ≤ 2 * jump e * P → J.1 = j →
      Wide e P (mainWord R A Gm Gp Z) ∧
      ∀ y, MainSeen e r P y (mainWord R A Gm Gp Z) → y.offspring e r = J ∧
        (InnerSeen e r P R (lossSlot e r R (wsum Z₀ e.half.coordinate) j)
          (seamNear e P) (seamNear e P) J y.source y.innerTarget y.innerCoins →
          Shows e r P R y)

end CriticalFK.P578

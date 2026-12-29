import CriticalFK.S48DefsNear
import CriticalFK.S09DefsReservoir
import CriticalFK.P191CutLaw
import CriticalFK.P191Sides

/-! S48: the open small piece, the pair of disks beside the marked loop, and the darts of a cut sphere. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S48

/-- One disk of perimeter `k` and one critical disk with a small open piece each. Everything outside of the piece is
a function of `Out`; only the place `R` of the hole is read in the chart of the whole disk and may move with the sample
in the hole. `p` perimeter and `s` relative length of the hole, `N` triangles and `a` area outside. -/
structure Outside (Ω : Type) where
  Out : Type
  space : MeasurableSpace Out
  law : @Measure Out space
  p : Out → ℕ
  N : Out → ℕ
  s : Out → ℝ
  a : Out → ℝ
  R : Out → Ω → Set ℂ
  fill : Out → S08.Filling → S08.Filling
  limit : Out → Ω → LoopDisk
attribute [instance] Outside.space

variable {Ω : Type} [MeasurableSpace Ω]

/-- An independent critical filling of the hole. This is `S09.outsideFillings`, written for `S08.Filling`, whose
sigma-algebra is `⊤` by definition; the two are equal (`filling_space`). -/
def filled {O : Type} [MeasurableSpace O] (ρ : Measure O) (p : O → ℕ) : Measure (O × S08.Filling) :=
  ρ.bind fun o => (S03.criticalDisk (p o)).map fun D : S03.Disk (p o) => (o, (⟨p o, D⟩ : S08.Filling))

theorem filling_space : (Sigma.instMeasurableSpace : MeasurableSpace (Σ k, S03.Disk k)) = ⊤ := by
  refine top_unique fun s _ => ?_
  exact MeasurableSpace.measurableSet_iInf.2 fun k => trivial

/-- The other direction of `AreaNear`: the limit area off the hole is not lost (P494). -/
def AreaBack {D : S08.Filling} (ε : ℝ) (R : Set ℂ) (F : Frame D) (y : LoopDisk) : Prop :=
  ∀ S : Set ST3.Sphere, IsClosed S →
    (y.area.map OnePoint.some) (S \ Metric.thickening ε (OnePoint.some '' R)) ≤
      F.area (Metric.thickening ε S) + ENNReal.ofReal ε

/-- Nearness outside of `R`: boundary, flags, loops, areas in both directions. -/
def NearOff (ε : ℝ) (R : Set ℂ) (D : S08.Filling) (y : LoopDisk) : Prop :=
  ∃ F : Frame D, SpatialNear ε {R} F y ∧ AreaNear ε R F y ∧ AreaBack ε R F y

/-- Everything resolved, for one disk. -/
def ResolvedNear (ε : ℝ) (D : S08.Filling) (y : LoopDisk) : Prop :=
  ∃ F : Frame D, SpatialNear ε ∅ F y ∧ AreaNear ε ∅ F y

/-- The outside is near up to probability `ε`. There are TWO bad events: `U` does not see the finite filling, `W` does
not see the sample in the limit hole. So each can be bounded in the exact law with the disk at the other side of the
marked loop as the free one. One event for "all fillings" would be wrong: a filling with many tiny pinches,
interlaced with tiny pinches of the outside, makes a large pinch. The numbers are near up to `δ`, chosen after the lower
bound `c` of the hole: the area density of the hole has width of order `s²`. -/
def Outside.Good (O : Outside Ω) (T : TreeSpace Ω) (ε c δ : ℝ) (k : ℕ) : Prop :=
  StandardBorelSpace O.Out ∧ IsProbabilityMeasure O.law ∧ Measurable O.p ∧ Measurable O.N ∧ Measurable O.s ∧ Measurable O.a ∧
  Measurable (Function.uncurry O.fill) ∧ Measurable (Function.uncurry O.limit) ∧
  (filled O.law O.p).map (Function.uncurry O.fill) =
    (S03.criticalDisk k).map (Sigma.mk k : S03.Disk k → S08.Filling) ∧
  (O.law.prod T.law).map (Function.uncurry O.limit) = unitLaw ∧
  (∀ᵐ o ∂O.law, (O.N o + O.p o) % 2 = k % 2 ∧ ∀ C : S08.Filling, C.1 = O.p o →
    (O.fill o C).1 = k ∧ S03.diskVolume (O.fill o C).2 = O.N o + S03.diskVolume C.2) ∧
  (∀ᵐ z ∂O.law.prod T.law,
    (O.limit z.1 z.2).totalArea = O.a z.1 + O.s z.1 ^ 2 * (T.disk z.2).totalArea) ∧
  O.law {o | ¬ (c ≤ O.s o ∧ O.s o ≤ ε ∧ |(O.p o : ℝ) / k - O.s o| < δ ∧
    |O.N o * areaUnit k - O.a o| < δ)} ≤ ENNReal.ofReal ε ∧
  ∃ (U : Set (O.Out × Ω)) (W : Set (O.Out × S08.Filling)), MeasurableSet U ∧ MeasurableSet W ∧
    (O.law.prod T.law) U ≤ ENNReal.ofReal ε ∧ filled O.law O.p W ≤ ENNReal.ofReal ε ∧
    ∀ o ω C, C.1 = O.p o → (o, ω) ∉ U → (o, C) ∉ W → O.R o ω ⊆ Metric.closedBall 0 1 ∧
      Metric.diam (O.R o ω) < ε ∧ NearOff ε (O.R o ω) (O.fill o C) (O.limit o ω)

/-! The pair beside the marked loop. Side `false` is the blue filling and the first disk of the pair. -/

abbrev PairSample := S08.QuantumPair × (Bool → ST3.LoopCollection)

/-- The window law of the pairs: perimeter in `[a,b]`, total area 1, independent nested loops. -/
def pairWindow (a b : ℝ) : Measure PairSample :=
  (S08.decoratedPairLaw (S08.quantumPairLaw 2 S08.criticalPalmConstant)
    (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection)).restrict {z | a ≤ z.1.1.1 ∧ z.1.1.1 ≤ b}

/-- The window law of the codes; `side` tells which of the two perimeters is tested (`S09.markedDegree`). -/
def codeWindow (a b : ℝ) (side : Bool) (n : ℕ) : Measure P191.CutCode :=
  (P191.fillingIntensity n).restrict {c | S03.scaleWindow a b n (if side then c.1.2 else c.1.1)}

def pairDisk (z : PairSample) (side : Bool) : S04.DiskState := if side then z.1.2.1.2 else z.1.2.1.1

/-- One disk of the pair with its loops, scaled to length 1, rooted at the label `t`. -/
def sideDisk (z : PairSample) (side : Bool) (t : ℝ) : LoopDisk :=
  ((S08.scaleDisk (z.1.1.1 ^ 2)⁻¹ (pairDisk z side), S04.boundaryLabel (pairDisk z side).2.2 (-1) t), z.2 side)

def codeDisk (c : P191.CutCode) (side : Bool) : S08.Filling :=
  if side then ⟨c.1.2, c.2.2.2⟩ else ⟨c.1.1, c.2.2.1⟩

/-- Both sides near at the same time. The ring starts at the label `u` of the first disk, which is the label
`phase - u` of the second (`S08.ActualPair`); blue slots run forward, red slots backward from there. -/
def PairNear (ε : ℝ) (n : ℕ) (c : P191.CutCode) (z : PairSample) : Prop :=
  ∃ u : ℝ, ResolvedNear ε (codeDisk c false) (sideDisk z false u) ∧
    ResolvedNear ε (codeDisk c true) (sideDisk z true (z.1.2.2 - u)) ∧
    |(c.1.1 : ℝ) / S03.B n - z.1.1.1| < ε ∧ |(c.1.2 : ℝ) / S03.B n - z.1.1.1| < ε ∧
    |(S03.diskVolume c.2.2.1 : ℝ) / (2 * n) - z.1.1.2| < ε ∧
    |(S03.diskVolume c.2.2.2 : ℝ) / (2 * n) - (1 - z.1.1.2)| < ε ∧
    ∀ i : Fin (c.1.1 + c.1.2),
      |(S03.wordRank c.2.1 i true : ℝ) / c.1.1 - (i : ℝ) / (c.1.1 + c.1.2 : ℕ)| < ε ∧
      |(S03.wordRank c.2.1 i false : ℝ) / c.1.2 - (i : ℝ) / (c.1.1 + c.1.2 : ℕ)| < ε

/-! The darts of a sphere which is cut along the marked loop. -/

/-- `e` identifies the Tutte map of `x` with the ring and its fillings; `t` is the start (`S03.IsRingCut`);
its bit is `false`, otherwise the ring can be read backward with the colours exchanged. -/
def CutDarts (x : S09.FiniteMarked) (t : ST1.Flag x.1.1) (c : P191.CutCode)
    (e : S03.TutteSide (ST1.representative x.1.2.1) ≃ S03.RingDart c.2.2.1 c.2.2.2) : Prop :=
  t.2 = false ∧ 0 < c.1.1 + c.1.2 ∧
  c.1 = (S03.bluePerimeter (ST1.representative x.1.2.1) x.2.1, S03.redPerimeter (ST1.representative x.1.2.1) x.2.1) ∧
  (ST1.interfaceGraph (ST1.representative x.1.2.1).1.val (ST1.representative x.1.2.1).2).connectedComponentMk t =
    x.2.1 ∧
  (∀ a, e (S03.tutteFlip _ a) = S03.ringFlip c.2.2.1 c.2.2.2 (e a)) ∧
  (∀ a, e (S03.tutteNext _ a) = S03.ringNext c.2.1 c.2.2.1 c.2.2.2 (e a)) ∧
  (∀ a, (∃ s, a = Sum.inl s) ↔ S03.ringCrossed c.2.2.1 c.2.2.2 (e a)) ∧
  ∃ i : Fin (c.1.1 + c.1.2), i.val = 0 ∧ e (.inl t) = .inr (i, true)

/-- A dart of one filling inside the cut sphere. -/
def sideDart (c : P191.CutCode) : (side : Bool) → S03.DiskDart (codeDisk c side).2 → S03.RingDart c.2.2.1 c.2.2.2
  | false, a => .inl (.inl a)
  | true, a => .inl (.inr a)

/-- The slot of a filling which is met at the ring position `i` (`S03.ringBase`: red slots run backward). -/
def ringSlot (c : P191.CutCode) (side : Bool) (i : Fin (c.1.1 + c.1.2)) : ℕ :=
  if side then (c.1.2 - S03.wordRank c.2.1 i false) % c.1.2 else S03.wordRank c.2.1 i true

/-- The union of the flags of a frame which meet `S` in the closed disc. -/
def flagStar {D : S08.Filling} (F : Frame D) (S : Set ST3.Sphere) : Set ST3.Sphere :=
  ⋃ t ∈ {t | (range (fun p => F.place (spot F.cap t p)) ∩ (S ∩ closedDisc)).Nonempty},
    range (fun p => F.place (spot F.cap t p))

/-- `G` places the cut sphere so that the side `side` fills the closed unit disc and looks there like the frame `F`:
equal flags and tours inside of the filling; a ring flag lies in the ring flags of `F` at a slot at distance ≤ 1; the
areas differ by the ring only, up to the flags which meet the set (the interface divides a flag into other shares when the
colours are exchanged). In the frame of the red filling the colours are exchanged. -/
def Collar (x : S09.FiniteMarked) (c : P191.CutCode)
    (e : S03.TutteSide (ST1.representative x.1.2.1) ≃ S03.RingDart c.2.2.1 c.2.2.2) (side : Bool)
    (F : Frame (codeDisk c side)) (G : S09.Source x.1 ≃ₜ ST3.Sphere)
    (η : S09.SourceLoop x.1 → ST3.ParametrizedLoop) : Prop :=
  (∀ i, Function.Injective (η i) ∧ range (η i) = G '' P191.sourceTrace x.1 i) ∧
  (S09.PositivePlacement (capSample F.cap) F.place → S09.PositivePlacement x.1 G) ∧
  G '' P191.sourceTrace x.1 x.2.1 = OnePoint.some '' Metric.sphere (0 : ℂ) 1 ∧
  (G '' S03.blueSide (ST1.representative x.1.2.1) x.2.1 =
    if side then closedDiscᶜ else OnePoint.some '' Metric.ball (0 : ℂ) 1) ∧
  (∀ t' a, e (.inl t') = sideDart c side a → ∃ t₀, F.cap.darts (.inl t₀) = .inl (.inl a) ∧
    range (fun p => G (ST1.flagInclusion _ t' p)) = range (fun p => F.place (spot F.cap t₀ p)) ∧
    let i := (ST1.interfaceGraph (ST1.representative x.1.2.1).1.val
      (ST1.representative x.1.2.1).2).connectedComponentMk t'
    let i₀ := (ST1.interfaceGraph (ST1.representative F.cap.sample.1).1.val
      (ST1.representative F.cap.sample.1).2).connectedComponentMk t₀
    η i = F.tour i₀ ∧ i ≠ x.2.1 ∧ i₀ ≠ capLoop F.cap ∧
      (S03.bluePerimeter (ST1.representative x.1.2.1) i, S03.redPerimeter (ST1.representative x.1.2.1) i) =
      if side then (S03.redPerimeter (ST1.representative F.cap.sample.1) i₀,
          S03.bluePerimeter (ST1.representative F.cap.sample.1) i₀)
        else (S03.bluePerimeter (ST1.representative F.cap.sample.1) i₀,
          S03.redPerimeter (ST1.representative F.cap.sample.1) i₀)) ∧
  (∀ t' i b p, e (.inl t') = .inr (i, b) → G (ST1.flagInclusion _ t' p) ∈ closedDisc →
    ∃ m ≤ 2, ∃ s t₀, ringFlag F.cap
        ((ringSlot c side i + (codeDisk c side).1 - 1 + m) % (codeDisk c side).1) s = some t₀ ∧
      G (ST1.flagInclusion _ t' p) ∈ range fun q => F.place (spot F.cap t₀ q)) ∧
  ∀ S : Set ST3.Sphere, MeasurableSet S →
    ENNReal.ofReal (2 * (x.1.1 : ℕ)) * S09.placedArea x.1 G (S ∩ closedDisc) ≤
      ENNReal.ofReal (2 * ((capSample F.cap).1 : ℕ)) *
          S09.placedArea (capSample F.cap) F.place (flagStar F S ∩ closedDisc) +
        ENNReal.ofReal (c.1.1 + c.1.2 : ℕ)

end CriticalFK.S48

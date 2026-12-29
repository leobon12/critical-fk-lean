import CriticalFK.S07DefsCanonical
import CriticalFK.S10DefsLayers

/-! Full signed exploration of the auxiliary scalar GFF. The local-set
conditional law is a characteristic-function identity on the entire test
space, including through the revealed set. No LQG law is in this definition. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07
open S44

structure SignedRecord where
  geometry : S05.Geometry
  revealed : ℝ≥0 → S10.Layer

instance : MeasurableSpace SignedRecord := MeasurableSpace.comap
  (fun e => (e.geometry, e.revealed)) inferInstance

def signedPast (t : ℝ≥0) : MeasurableSpace SignedRecord :=
  MeasurableSpace.comap (fun e =>
    (fun s : ℝ≥0 => (e.geometry.full (min s t), e.revealed (min s t)))) inferInstance

def SignedStop (τ : SignedRecord → ℝ≥0) : Prop :=
  Measurable τ ∧ ∀ t, MeasurableSet[signedPast t] {e | τ e ≤ t}

def signedStopPast (τ : SignedRecord → ℝ≥0) : MeasurableSpace SignedRecord :=
  MeasurableSpace.comap (fun e =>
    (τ e, fun s : ℝ≥0 => (e.geometry.full (min s (τ e)), e.revealed (min s (τ e))))) inferInstance

/-- Only used for the endpoint chart, which does not inspect its dummy field. -/
def geometricMarks (x y : ℂ) : S05.MarkedD := (((0, 0, 0), x), y)

/-- A completed encountered loop, in the fixed disk chart. -/
def CompletedPositive (x y : ℂ) (g : S05.Geometry) (t : ℝ≥0) (U : Window) : Prop :=
  ∃ j a b, g.excursion j = some (a, b) ∧ b ≤ t ∧
    frontier (points U) = S05.parentTrace (geometricMarks x y) g '' Icc a b

/-- Same independent Liouville input and ONE scalar GFF, before any launch. -/
def signedInputLaw (z : ℝ × ℝ) (c : ℝ) : Measure (S05.MarkedD × Fld dWin) :=
  (S05.J 2 z).prod (gffLaw dWin (fun _ => c))

/-! ## The revealed layer -/

/-- A completed loop, with the side on which it lies: `true` = left of the trunk (clockwise, driver - force < 0), as in `S05.birthSide`.
(Word for word `P166.CompletedSide`.) -/
def CompletedSide (x y : ℂ) (g : S05.Geometry) (t : ℝ≥0) (U : Window) (i : Bool) : Prop :=
  ∃ j a b, g.excursion j = some (a, b) ∧ b ≤ t ∧
    frontier (points U) = S05.parentTrace (geometricMarks x y) g '' Icc a b ∧
    i = decide (g.driver ((a + b) / 2) - g.force ((a + b) / 2) < 0)

/-- The label of a cell follows the direction of the loop. (Word for word `P166.LabelRule`.) -/
def LabelRule (c : ℝ) (x y : ℂ) (g : S05.Geometry) (t : ℝ≥0) (A : S10.Layer) (n : ℕ) : Prop :=
  (∀ i, CompletedSide x y g t (S10.cell dWin A n) i →
    A.label n = if i then c - 2 * S10.heightGap else c + 2 * S10.heightGap) ∧
  (¬ CompletedPositive x y g t (S10.cell dWin A n) → A.label n = c)

/-- What is explored up to the time `t`, with the circle. -/
def exploredSet (x y : ℂ) (g : S05.Geometry) (t : ℝ≥0) : TopologicalSpace.Closeds ℂ :=
  ⟨closure (frontier IGBlueprint.D ∪ S05.parentTrace (geometricMarks x y) g '' Icc 0 t), isClosed_closure⟩

/-- This set with the heights `c - 2λ`, `c + 2λ` in the completed loops and `c` elsewhere. -/
def revealedLayer (c : ℝ) (x y : ℂ) (g : S05.Geometry) (t : ℝ≥0) : S10.Layer where
  closed := exploredSet x y g t
  label n :=
    let U := S10.cell dWin ⟨exploredSet x y g t, fun _ => 0⟩ n
    if CompletedSide x y g t U true then c - 2 * S10.heightGap
    else if CompletedSide x y g t U false then c + 2 * S10.heightGap else c

/-! ## The exploration in the disk -/

/-- `J - c` in the chart `ℍ → 𝔻`, `0 ↦ x`, `∞ ↦ y`. -/
def chordField (c : ℝ) (x y : ℂ) (J : Fld dWin) : HField :=
  pullAdd hWin (localCoord (S05.parentChart (geometricMarks x y))) (fun _ => -c) J

def signedRecord (c : ℝ) (x y : ℂ) (J : Fld dWin) : SignedRecord :=
  let g := crit (chordField c x y J)
  ⟨g, revealedLayer c x y g⟩

/-- Two different points of the circle. -/
def GoodMarks (x y : ℂ) : Prop := x ∈ S04.boundaryCircle ∧ y ∈ S04.boundaryCircle ∧ x ≠ y

/-- **New `S07.signedExplorationFamily`.** -/
def signedExplorationFamily : ℝ × ℂ × ℂ × Fld dWin → SignedRecord := fun p =>
  if GoodMarks p.2.1 p.2.2.1 then signedRecord p.1 p.2.1 p.2.2.1 p.2.2.2
  else ⟨S05.emptyGeometry, fun _ => S10.emptyLayer⟩

def signedExploration (c : ℝ) (x y : ℂ) (J : Fld dWin) : SignedRecord :=
  signedExplorationFamily (c, x, y, J)

/-- A loop begins at the time `t`. -/
def StartsTour (g : S05.Geometry) (t : ℝ≥0) : Prop := ∃ j b, g.excursion j = some (t, b)

/-- **New `S07.SignedExplorationSpec`** (P5.7a, pp. 63, 64). Changes: the law is `critLaw`; the label clause is `LabelRule`; in the last clause the stopping time is almost surely not the start of a loop. (At a
start the gap is 0 too, but approximation from the right gives the state after the loop. No stopping time is a start with positive
probability, but this would be a theorem of its own, and nobody uses the clause for such times.) It is a theorem now: `S44.P5_7a`. -/
def SignedExplorationSpec (c : ℝ) (x y : ℂ) (F : Fld dWin → SignedRecord) : Prop :=
  Measurable F ∧
  ((gffLaw dWin (fun _ => c)).map (fun h => (F h).geometry)) = critLaw ∧
  (∃ G : S10.Layer → SignedRecord, Measurable G ∧
    ∀ᵐ h ∂gffLaw dWin (fun _ => c),
      F h = G (S10.twoValued dWin c (2 * S10.heightGap) (2 * S10.heightGap) h)) ∧
  (∀ τ, SignedStop τ →
    (∀ᵐ h ∂gffLaw dWin (fun _ => c), S05.ZeroGap (F h).geometry (τ (F h))) →
    (∀ᵐ h ∂gffLaw dWin (fun _ => c), ¬ StartsTour (F h).geometry (τ (F h))) →
    (∀ᵐ h ∂gffLaw dWin (fun _ => c),
      let A := (F h).revealed (τ (F h))
      S10.ValidLayer dWin A ∧
      A.trace = closure (frontier IGBlueprint.D ∪
        S05.parentTrace (geometricMarks x y) (F h).geometry '' Icc 0 (τ (F h))) ∧
      ∀ n, S10.CellIndex dWin A n → LabelRule c x y (F h).geometry (τ (F h)) A n) ∧
    ∀ B, MeasurableSet[signedStopPast τ] B → ∀ φ : Test dWin,
      (∫ h in F ⁻¹' B, cis (h φ) ∂gffLaw dWin (fun _ => c)) =
        ∫ h in F ⁻¹' B,
          charGaussian (∫ z, S10.layerMean dWin ((F h).revealed (τ (F h))) z * φ z)
            (greenCov (IGBlueprint.D \ ((F h).revealed (τ (F h))).trace) φ φ)
            ∂gffLaw dWin (fun _ => c))

/-! ## The cut of the critical disk -/

/-- The same for a random split. -/
def cutMix (ρ : Measure (ℝ × ℝ)) : Measure CutSample := ρ.bind cutLaw

/-- A probability law of splits. -/
def SplitLaw (ρ : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure ρ ∧ ∀ᵐ z ∂ρ, z ∈ F04.positiveQuadrant

def signedSample (c : ℝ) (w : S05.MarkedD × Fld dWin) : CutSample :=
  (w.1, (signedExploration c w.1.1.2 w.1.2 w.2).geometry)

def branchInField (d : S05.MarkedD) (c : ℝ) (J : Fld dWin) : CriticalBranch :=
  cutReadout 2 (signedSample c (d, J))



/-! ## First consequences -/

/-- The label rule holds by construction, as soon as no cell is the filling of loops on both sides. -/
theorem labelRule_revealed {c : ℝ} {x y : ℂ} {g : S05.Geometry} {t : ℝ≥0} {n : ℕ}
    (h : ¬ (CompletedSide x y g t (S10.cell dWin (revealedLayer c x y g t) n) true ∧
      CompletedSide x y g t (S10.cell dWin (revealedLayer c x y g t) n) false)) :
    LabelRule c x y g t (revealedLayer c x y g t) n := by
  set U := S10.cell dWin (revealedLayer c x y g t) n with hU
  have e : (revealedLayer c x y g t).label n =
      if CompletedSide x y g t U true then c - 2 * S10.heightGap
      else if CompletedSide x y g t U false then c + 2 * S10.heightGap else c := rfl
  refine ⟨fun i hi => ?_, fun hn => ?_⟩
  · rw [e]
    cases i
    · have h1 : ¬ CompletedSide x y g t U true := fun h1 => h ⟨h1, hi⟩
      simp [h1, show CompletedSide x y g t U false from hi]
    · simp [show CompletedSide x y g t U true from hi]
  · have h1 : ∀ i, ¬ CompletedSide x y g t U i := fun i ⟨j, a, b, hj, hb, hf, _⟩ => hn ⟨j, a, b, hj, hb, hf⟩
    rw [e]; simp [h1]

theorem revealed_trace (c : ℝ) (x y : ℂ) (J : Fld dWin) (t : ℝ≥0) (h : GoodMarks x y) :
    ((signedExploration c x y J).revealed t).trace = closure (frontier IGBlueprint.D ∪
      S05.parentTrace (geometricMarks x y) (signedExploration c x y J).geometry '' Icc 0 t) := by
  simp only [signedExploration, signedExplorationFamily, h, ite_true]; rfl

theorem geometry_eq (c : ℝ) (x y : ℂ) (J : Fld dWin) (h : GoodMarks x y) :
    (signedExploration c x y J).geometry = crit (chordField c x y J) := by
  simp only [signedExploration, signedExplorationFamily, h, ite_true]; rfl

/-- Every value has continuous paths, for all marks, constants and fields. -/
theorem steady_signed (c : ℝ) (x y : ℂ) (J : Fld dWin) : Steady (signedExploration c x y J).geometry := by
  by_cases h : GoodMarks x y
  · rw [geometry_eq c x y J h]; exact steady_crit _
  · simp only [signedExploration, signedExplorationFamily, h, ite_false]; exact steady_empty

example (d : S05.MarkedD) (c : ℝ) (J : Fld dWin) : (branchInField d c J).exploration =
    S05.pinchRun 2 d (signedExploration c d.1.2 d.2 J).geometry := rfl
example (d : S05.MarkedD) (c : ℝ) (J : Fld dWin) : (branchInField d c J).parent.target = d.2 := rfl

end CriticalFK.S07

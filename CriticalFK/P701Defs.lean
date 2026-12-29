import CriticalFK.I01StatementsActualConversion

/-! P701: Lemma 7.26, its form for the conversion of p.139 and Lemma 7.27, in the chart `marks`, and the notions used by
the plan. In the chart `sphere` the clauses of `IsSurface` leave the conditional law of the embedding given tree and marked
sphere free, up to the measure class of the marked sphere alone: two surfaces may show different colours, or different
sources, over the same fields. In the chart `marks` the three area marks fix the embedding. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P701
open I01

abbrev Fields := PlaneField × S10.AuxiliaryField

/-- Law of the two fields of a surface on the whole plane, marks at 0, 1, ∞. -/
def fieldsLaw {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) : Measure Fields :=
  (fieldInputLaw .marks x).map (inputFields .marks)

/-! The three statements, repaired. -/

/-- L7.26, repaired: chart `marks`, and every full input over the fields of P is reached. -/
def L7_26_repaired : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T : CostUnits) (r : ℝ),
    IsSurface κ x → IsSurface κ' y → T.Positive → HasSurfaceLimits x T → HasSurfaceLimits y T →
    0 < r → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 r) →
    ∀ (K : Set ℂ) (U : Window), IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ P : Measure (Fields × Fields), IsProbabilityMeasure P →
      P.map Prod.fst ≪ fieldsLaw x → P.map Prod.snd ≪ fieldsLaw y →
      (∀ᵐ p ∂P, p.1.2 = p.2.2 ∧
        ∃ f, IsWeylChange U (-Real.log r) f ∧ p.2.1 = p.1.1 + regular ⊤ f) →
      ∃ Q : Measure (FieldInput × FieldInput),
        Q.map (fun q => (inputFields .marks q.1,inputFields .marks q.2)) = P ∧
        Q.map Prod.fst ≪ fieldInputLaw .marks x ∧ Q.map Prod.snd ≪ fieldInputLaw .marks y ∧
        (fieldsLaw x ≪ P.map Prod.fst → fieldInputLaw .marks x ≪ Q.map Prod.fst) ∧
        (fieldsLaw y ≪ P.map Prod.snd → fieldInputLaw .marks y ≪ Q.map Prod.snd) ∧
        ∀ᵐ q ∂Q, ∀ a, (profileExperiment .marks x T K U).fullKernel a q.1 =
          (profileExperiment .marks y T K U).fullKernel a q.2

/-- U8.2-conversion, repaired: chart `marks`. -/
def U8_2_conversion_repaired : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω) (y : RawSurfaceData Ω')
    (T : CostUnits) (t : ℝ), IsSurface .free x → IsSurface .free y → T.Positive → HasSurfaceLimits x T →
    HasSurfaceLimits y T → 0 < t →
    Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t) →
    ∀ [IsFiniteMeasure (surfaceLaw .marks x)] [IsFiniteMeasure (surfaceLaw .marks y)],
    ∀ (z a : ℂ) (K : Set ℂ) (c : ℂ) (R : ℝ), a ≠ 0 → IsCompact K → K ⊆ Metric.ball c R → FreeDisk z a c R →
      let U : Window := ⟨Metric.ball c R,Metric.isOpen_ball⟩
      let X := fun s : Ω × S10.WallSample => movedProfiles z a K (surfaceProfiles .marks x T s.1)
      let Y := fun s : Ω' × S10.WallSample => restrictProfiles K (surfaceProfiles .marks y T s.1)
      ∃ Q : Measure (FieldInput × FieldInput),
        Q.map Prod.fst ≪ fieldInputLaw .marks x ∧ fieldInputLaw .marks x ≪ Q.map Prod.fst ∧
        Q.map Prod.snd ≪ fieldInputLaw .marks y ∧
        ∀ᵐ q ∂Q, S16.localFields U (inputFields .marks q.2) =
            S16.localFields U (zoomFields z a (-Real.log t) (inputFields .marks q.1)) ∧
          condDistrib Y (fieldInput y) (surfaceLaw .marks y) q.2 =
            condDistrib X (fieldInput x) (surfaceLaw .marks x) q.1

/-- L7.27, repaired: chart `marks`. -/
def L7_27_repaired : Prop :=
  ∀ (n : ℕ → ℕ) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (T : CostUnits), IsSurface .free x → IsSurface (.unit n) y →
    T.Positive → HasSurfaceLimits x T → HasSurfaceLimits y T → x.primary.scale = y.primary.scale →
    ∀ (K : Set ℂ) (U : Window), IsCompact K → K ⊆ (U : Set ℂ) → LeavesRoom U →
      let D := profileExperiment .marks x T K U
      let D' := profileExperiment .marks y T K U
      ∀ E : Set (S15.LocalPair U × S14.KernelVector ℕ (fun _ => LocalProfiles)), MeasurableSet E →
        (∀ᵐ v ∂D.inputLaw, (D.localData v,D.vector v) ∈ E) →
        ∀ᵐ v ∂D'.inputLaw, (D'.localData v,D'.vector v) ∈ E

/-! Pairs of surfaces with their fields and chart marks. -/

/-- w ↦ z + a w on the sphere, ∞ ↦ ∞. -/
def affineSphere (z a : ℂ) : ST1.Sphere → ST1.Sphere := OnePoint.map fun w => z + a * w

section Points
variable {Ω : Type} [MeasurableSpace Ω]

/-- Sample, auxiliary field with walls, marks of a chart. -/
abbrev Pt (Ω : Type) := (Ω × S10.WallSample) × MosaicMarks

def ptLaw (x : RawSurfaceData Ω) : Measure (Pt Ω) := (surfaceLaw .marks x).prod mosaicMarkLaw
def ptInput (x : RawSurfaceData Ω) (p : Pt Ω) : FieldInput := fieldInput x p.1
def ptFields (x : RawSurfaceData Ω) (p : Pt Ω) : Fields := inputFields .marks (ptInput x p)
def ptChart (p : Pt Ω) : Ω × MosaicMarks := (p.1.1,p.2)

/-- Place of refined piece r of block b in the limit, in the chart `marks`. -/
def pieceSet (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (s : Ω × MosaicMarks)
    (r : ℕ) : Set ST1.Sphere :=
  spatialUpperLimit fun j => gaugePlacement .marks x s.1 j ''
    refinedCell c b (x.primary.finite j s.1) (x.primary.scale j) s.2 (refineCode r)

/-- Place of the whole piece k of block b in the limit, in the chart `marks`. -/
def wholePiece (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (s : Ω × MosaicMarks)
    (k : ℕ) : Set ST1.Sphere :=
  spatialUpperLimit fun j => gaugePlacement .marks x s.1 j ''
    ((blockPiece c b (x.primary.finite j s.1) (x.primary.scale j) s.2 k).map (·.cell)).getD ∅

theorem blockPlaces_eq (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks)
    (s : Ω × MosaicMarks) :
    blockPlaces .marks x c b s = fun r i => decide (pieceSet x c b s r ∩ ballUnion i).Nonempty := rfl

/-- The chart c is stable at s and its block b covers K. -/
def GoodChart (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (K : Set ℂ)
    (s : Ω × MosaicMarks) : Prop :=
  s ∈ (⋃ bound, stableChartEvent x.primary c bound) ∧ BlockProtects .marks x c b K s

end Points

section Pairs
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- One chart code serves both inputs: its block b covers z + a K in x and K in y, the refined pieces of b in y lie in U
and are those of x seen through w ↦ z + a w, and all whole pieces of the chart are the same in this sense. (The refined
parts of other blocks need not agree: they are cut by clocks which the change of the field changes.) -/
def SamePieces (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (z a : ℂ) (K : Set ℂ) (U : Window)
    (c : FiniteChartCode) (b : Fin c.blocks) (q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)) : Prop :=
  c.Separable ∧ c.HasReservoir ∧ GoodChart x c b ((fun w => z + a * w) '' K) q.1 ∧ GoodChart y c b K q.2 ∧
  (∃ C : Set ℂ, IsCompact C ∧ C ⊆ (U : Set ℂ) ∧ ∀ r, pieceSet y c b q.2 r ⊆ pt '' C) ∧
  (∀ r, pieceSet y c b q.2 r = affineSphere z a ⁻¹' pieceSet x c b q.1 r) ∧
  ∀ (b' : Fin c.blocks) (k : ℕ), wholePiece y c b' q.2 k = affineSphere z a ⁻¹' wholePiece x c b' q.1 k

/-- A node without its perimeter, area and route: these three depend on the unit P. -/
def nodeNames (v : S12.PrimaryNode) : S12.PrimaryNode :=
  (v.1,v.2.1,v.2.2.1,v.2.2.2.1,0,0,stepWordPath 0 [],v.2.2.2.2.2.2.2)

/-- The entries of block b have the same modes (kinds, signs, directions, positions and names of the labels on the rim),
and their trees have the same callers, signs and labels. -/
def SameNames (L : BlockLimits Ω) (N : BlockLimits Ω') (c : FiniteChartCode) (b : Fin c.blocks)
    (q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)) : Prop :=
  let e := entryData c b (L.cut c q.1)
  let e' := entryData c b (N.cut c q.2)
  e'.2.1 = e.2.1 ∧ ∀ i a, (e'.2.2 i a).map id nodeNames = (e.2.2 i a).map id nodeNames

/-- All values S_b, I_b, G_b of y are those of x in the unit t P. -/
def SameEntries (t : ℝ) (L : BlockLimits Ω) (N : BlockLimits Ω') (c : FiniteChartCode) (b : Fin c.blocks)
    (q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)) : Prop :=
  entryData c b (N.cut c q.2) = convertEntry t (entryData c b (L.cut c q.1))

end Pairs

/-! Couplings of the fields. -/

/-- F' is F seen through w ↦ z + a w in the unit t P, except on the closed balls of radius ρ about the points of S.
The auxiliary field is the same everywhere. -/
def BallChange (S : Finset ℂ) (ρ : ℝ) (z a : ℂ) (t : ℝ) (F F' : Fields) : Prop :=
  F'.2 = (zoomFields z a (-Real.log t) F).2 ∧
    ∀ W : Window, (∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (W : Set ℂ)) →
      restrictField W F'.1 = restrictField W (zoomFields z a (-Real.log t) F).1

/-- The real field with its height, marks at 0, 1, ∞. -/
def realMarks {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ω : Ω) : PlaneField :=
  shift (ST2.localField 2 (gaugeTarget .marks (x.sphere ω).1).1.1) (x.height ω)

theorem ptFields_fst {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (p : Pt Ω) :
    (ptFields x p).1 = realMarks x (ptChart p).1 := rfl

/-- A coupling of the points of x and y over a coupling P of their fields. -/
structure IsLift {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (P : Measure (Fields × Fields)) (Λ : Measure (Pt Ω × Pt Ω')) : Prop where
  prob : IsProbabilityMeasure Λ
  fields : Λ.map (fun q => (ptFields x q.1,ptFields y q.2)) = P
  left : Λ.map Prod.fst ≪ ptLaw x
  right : Λ.map Prod.snd ≪ ptLaw y

/-! The fields of the critical sphere with its marks at 0, 1, ∞. -/

def unitRealLaw : Measure PlaneField :=
  (ST2.Pcrit : Measure ST2.State).map fun s => ST2.localField 2 s.1

def freeRealLaw : Measure PlaneField :=
  (unitRealLaw.prod (gaussianReal 0 1)).map fun p => shift p.1 p.2

end CriticalFK.P701

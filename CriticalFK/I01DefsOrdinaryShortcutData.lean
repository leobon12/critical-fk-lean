import CriticalFK.I01DefsOrdinaryWitness
import CriticalFK.I01DefsOrdinaryBorel
import CriticalFK.S17DefsShortcuts

/-! A Borel version of the endpoints and budget of an actual prototype
shortcut. Its rectangle is retained; no deterministic rational endpoints are
substituted for the endpoints of a graph certificate. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.I01

structure OrdinaryShortcutDatum where
  center : ℂ
  width : ℝ
  direction : Fin 4
  source : OrdinaryPoint
  target : OrdinaryPoint
  budget : ℝ≥0

def OrdinaryShortcutDatum.code (v : OrdinaryShortcutDatum) :=
  (v.center,v.width,v.direction,v.source,v.target,v.budget)

instance : MeasurableSpace OrdinaryShortcutDatum :=
  MeasurableSpace.comap OrdinaryShortcutDatum.code inferInstance

def OrdinaryShortcutDatum.rectangle (v : OrdinaryShortcutDatum) : S17.HalfRectangle :=
  ⟨v.center,v.width,v.direction⟩

def emptyShortcutDatum : OrdinaryShortcutDatum :=
  ⟨0,0,0,ordinaryAnchor 0,ordinaryAnchor 0,0⟩

def OrdinaryShortcutDatum.Valid {Ω : Type} [MeasurableSpace Ω]
    (v : OrdinaryShortcutDatum) (x : OrdinaryData Ω)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (d δ : ℝ) (c₁ : ℝ≥0)
    (i : ℤ) (ω : Ω) : Prop :=
  S17.PermittedRectangle (O := prototypeChart.1) (S17.middle shellGeometry prototypeShell)
    (S17.buffer shellGeometry prototypeShell) d δ v.rectangle ∧
    v.source.val ∈ v.rectangle.face false ∧
    v.target.val ∈ v.rectangle.face true ∧
    S17.ProtectedCertificate (x.passage ξ.val i) ω
      (Subtype.val ⁻¹' v.rectangle.carrier) v.source v.target v.budget ∧
    (v.budget : ℝ≥0∞) ≤ (c₁ : ℝ≥0∞) *
      P02.internalDistance (x.metric ξ D ω)
        (S17.buffer shellGeometry prototypeShell) v.source v.target

def ordinaryShortcutEvent {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (d δ : ℝ) (c₁ : ℝ≥0) (i : ℤ) : Set Ω :=
  S17.ShortcutEvent (x.passage ξ.val i) (x.metric ξ D)
    (S17.middle shellGeometry prototypeShell) (S17.buffer shellGeometry prototypeShell)
    d δ c₁

/-- Only existence, Borel versions and the defining certificate relation are
used to select the endpoints. No positive probability or metric cutoff is
part of this selection specification. -/
def OrdinaryShortcutSelectionSpec {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (d δ : ℝ) (c₁ : ℝ≥0) (i : ℤ) (f : Ω → OrdinaryShortcutDatum) : Prop :=
  Measurable f ∧ ∀ᵐ ω ∂x.law, ω ∈ ordinaryShortcutEvent x ξ D d δ c₁ i →
    (f ω).Valid x ξ D d δ c₁ i ω

def ordinaryShortcutDatum {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (d δ : ℝ) (c₁ : ℝ≥0) (i : ℤ) : Ω → OrdinaryShortcutDatum :=
  if h : ∃ f, OrdinaryShortcutSelectionSpec x ξ D d δ c₁ i f
    then h.choose else fun _ => emptyShortcutDatum

def ordinaryShortcutLength {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (d δ : ℝ) (c₁ : ℝ≥0) (i : ℤ) (ω : Ω) : ℝ≥0∞ :=
  let v := ordinaryShortcutDatum x ξ D d δ c₁ i ω
  P02.internalDistance (x.metric ξ D ω)
    (S17.buffer shellGeometry prototypeShell) v.source v.target

def robustPrototypeShortcutRaw {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (d δ : ℝ) (c₁ : ℝ≥0) (a A : ℝ) (i : ℤ) : Set Ω :=
  {ω | (ordinaryShortcutDatum x ξ D d δ c₁ i ω).Valid x ξ D d δ c₁ i ω ∧
    ENNReal.ofReal a ≤ ordinaryShortcutLength x ξ D d δ c₁ i ω ∧
    ordinaryShortcutLength x ξ D d δ c₁ i ω ≤ ENNReal.ofReal A}

def robustPrototypeShortcut {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (d δ : ℝ) (c₁ : ℝ≥0) (a A : ℝ) (i : ℤ) : Set Ω :=
  measurableCore x.law (robustPrototypeShortcutRaw x ξ D d δ c₁ a A i)

theorem robustPrototypeShortcut_measurable {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (d δ : ℝ) (c₁ : ℝ≥0) (a A : ℝ) (i : ℤ) :
    MeasurableSet (robustPrototypeShortcut x ξ D d δ c₁ a A i) :=
  measurableCore_measurable _ _

theorem robustPrototypeShortcut_valid {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (d δ : ℝ) (c₁ : ℝ≥0) (a A : ℝ) (i : ℤ) (ω : Ω)
    (h : ω ∈ robustPrototypeShortcut x ξ D d δ c₁ a A i) :
    (ordinaryShortcutDatum x ξ D d δ c₁ i ω).Valid x ξ D d δ c₁ i ω :=
  (measurableCore_subset x.law _ h).1

end CriticalFK.I01

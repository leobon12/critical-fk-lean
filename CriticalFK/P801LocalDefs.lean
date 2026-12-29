import CriticalFK.P801Defs
import CriticalFK.X6Lemmas
import CriticalFK.P38BoundaryAlignment
import CriticalFK.P203SignedLocalCoupling

/-! Full-record and boundary interfaces, on the original sample space. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P801
open S10

def nodeWindow (T : Hierarchy) (s : Address) : Window := (T.state s).1
def nodeHeight (T : Hierarchy) (s : Address) : ℝ := (T.state s).2

/-- Earlier addressed layers, the selected cell, and exterior tests.
No strict descendant layer is retained. The indicator is necessary when
the domain is random; it does not observe the field inside that domain. -/
def cellRecord {Ω : Type} (V : Window) (h : Ω → Fld V)
    (T : Ω → Hierarchy) (s : Address) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => ((T ω).state s, (T ω).2.2 s)) inferInstance ⊔
  (⨆ t : {t : Address // ∃ a : Address, a ≠ [] ∧ a ++ t = s},
    MeasurableSpace.comap (fun ω => (T ω).layer t) inferInstance) ⊔
  ⨆ φ : Test V, MeasurableSpace.comap (fun ω =>
    if Disjoint (tsupport φ) (points (nodeWindow (T ω) s)) then h ω φ else 0)
    inferInstance

def jointCellRecord {Ω : Type} (flags : MeasurableSpace Ω)
    (U V : Window) (h : Ω → Fld U) (k : Ω → Fld V)
    (T R : Ω → Hierarchy) (s t : Address) : MeasurableSpace Ω :=
  flags ⊔ cellRecord U h T s ⊔ cellRecord V k R t

def cellEvent {Ω : Type} (O : Window) (G : Set Ω)
    (T R : Ω → Hierarchy) (s t : Address) : Set Ω :=
  {ω | ω ∈ G ∧ (T ω).active s ∧ (R ω).active t ∧
    nodeWindow (T ω) s ≤ O ∧ nodeWindow (R ω) t ≤ O}

/-- The full mean, including tests across the random boundaries.
Harmonic representation is required only in the open intersection.
The record is specified, not existentially shrunk to germs. -/
def IntersectionRecord {Ω : Type} (flags : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (U V O : Window)
    (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
    (G : Set Ω) (s t : Address) (g : Ω → Fld U) (v : Ω → ℂ → ℝ) : Prop :=
  FullRecordOn (jointCellRecord flags U V h k T R s t) P U
    (cellEvent O G T R s t) h g
    (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) ∧
  ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
    Harmonic (points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t)) (v ω) ∧
    ∀ φ : Test U,
      tsupport φ ⊆ points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) →
      g ω φ = ∫ z, v ω z * φ z

/-- Union with the complete records. Simple connectivity of union
components is an explicit geometric hypothesis. -/
def FullRecordUnion : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistOn InteractingSLE.upperHalfPlaneOpens)
    (A B : Ω → Set ℂ) (gA gB : Ω → LQGMetric.DistOn InteractingSLE.upperHalfPlaneOpens)
    (vA vB : Ω → ℂ → ℝ),
    LQGMetric.IsZeroBoundaryGFF InteractingSLE.upperHalfPlaneOpens h P →
    P25.LSet 𝒢 P h A gA vA → P25.LSet 𝒦 P h B gB vB →
    LQGMetric.CondIndepEv (MeasurableSpace.comap h inferInstance) 𝒢 𝒦 P →
    (∀ᵐ ω ∂P, ∀ z ∈ QuantumZipper.H \ (A ω ∪ B ω),
      IsSimplyConnected (connectedComponentIn (QuantumZipper.H \ (A ω ∪ B ω)) z)) →
    ∃ g v, P25.LSet (𝒢 ⊔ 𝒦) P h (fun ω => A ω ∪ B ω) g v

def JointLocality : Prop := FullRecordUnion ∧
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ s t : Address, ∃ g v,
      IntersectionRecord flags P U V O h k T R G s t g v ∧
      ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
        ∀ a : AlignedRealLift U V O (h ω) (k ω),
        nodeWindow (R ω) t ≤ nodeWindow (T ω) s →
        ∀ z ∈ points (nodeWindow (R ω) t),
          v ω z = a.alignedHeight (nodeHeight (R ω) t)

/-- Trace only on compact open boundary arcs lying in the other cell.
The chart includes prime ends; no Euclidean boundary regularity is imposed. -/
def BoundaryTraceOn (U : Window) (g : Fld U) (E Q : Window) (e : ℝ) : Prop :=
  ∀ f : SphereMap, Extended f disc (onSphere E) → InjOn f (closure disc) →
    ∀ θ : ℝ, ∀ ψ : ℝ → ℝ, AngularTest ψ →
      (∀ t ∈ tsupport ψ, f (cis (θ + t)) ∈ onSphere Q) →
      Tendsto (fun n => g (transportedSleeve U f θ n ψ)) atTop (𝓝 (e * ∫ t, ψ t))

def TreeStar (T R : Hierarchy) (O : Window) (shift : ℝ) : Prop :=
  ∀ s t, T.active s → R.active t → nodeWindow T s ≤ O → nodeWindow R t ≤ O →
    nodeWindow R t ≤ nodeWindow T s →
    2 * heightGap ≤ |nodeHeight T s - (nodeHeight R t - shift)| →
    ∃ i, T.active (i :: s) ∧ nodeWindow R t ≤ nodeWindow T (i :: s)

def BoundaryComparison : Prop :=
  (∀ (U : Window), S43.BoundedDisk U → ∀ c : ℝ,
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ s, S43.ActiveNode U c h s →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      Set.Infinite {i : ℕ | S43.ActiveNode U c h (i :: s) ∧
        (S43.nodeState U c h (i :: s)).2 = (S43.nodeState U c h s).2 + σ * (2 * heightGap)}) ∧
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    (∀ᵐ ω ∂P, ω ∈ G → ∀ a : AlignedRealLift U V O (h ω) (k ω),
      TreeStar (T ω) (R ω) O ((a.shift : ℝ) * commonPeriod) ∧
      TreeStar (R ω) (T ω) O (-((a.shift : ℝ) * commonPeriod)) ∧
      ∀ s t, (T ω).active s → (R ω).active t →
        nodeWindow (T ω) s ≤ O → nodeWindow (R ω) t ≤ O →
        nodeWindow (T ω) s = nodeWindow (R ω) t →
          nodeHeight (T ω) s = a.alignedHeight (nodeHeight (R ω) t)) ∧
    ∀ s t, ∃ g v, IntersectionRecord flags P U V O h k T R G s t g v ∧
      ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
        ∀ a : AlignedRealLift U V O (h ω) (k ω),
        (∀ z ∈ points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t),
          min (nodeHeight (T ω) s) (a.alignedHeight (nodeHeight (R ω) t)) ≤ v ω z ∧
          v ω z ≤ max (nodeHeight (T ω) s) (a.alignedHeight (nodeHeight (R ω) t))) ∧
        BoundaryTraceOn U (g ω) (nodeWindow (R ω) t) (nodeWindow (T ω) s)
          (a.alignedHeight (nodeHeight (R ω) t))

/-- An open boundary arc with endpoints on the other boundary, including
the full circle minus ONE physical contact. The latter is encoded by a
parameter interval of length 2π and must not be silently discarded. -/
def ProperBoundaryComponent (Q E : Set ST3.Sphere) : Prop :=
  ∃ f : SphereMap, Extended f disc E ∧ InjOn f (closure disc) ∧
    ∃ I : Set ℝ, IsOpen I ∧ IsConnected I ∧ I.Nonempty ∧
      Bornology.IsBounded I ∧
      (∀ t ∈ I, f (cis t) ∈ Q) ∧
      f (cis (sInf I)) ∈ frontier Q ∧ f (cis (sSup I)) ∈ frontier Q ∧
      sSup I - sInf I ≤ 2 * Real.pi

def CrosscutExclusion : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ᵐ ω ∂P, ω ∈ G → ∀ a : AlignedRealLift U V O (h ω) (k ω),
      ∀ s t, (T ω).active s → (R ω).active t →
        nodeWindow (T ω) s ≤ O → nodeWindow (R ω) t ≤ O →
        2 * heightGap ≤ |nodeHeight (T ω) s - a.alignedHeight (nodeHeight (R ω) t)| →
        ¬ ProperBoundaryComponent (onSphere (nodeWindow (T ω) s))
          (onSphere (nodeWindow (R ω) t))

end CriticalFK.P801

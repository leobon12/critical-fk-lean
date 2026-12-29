import CriticalFK.P801Plan

/-! Quantitative repair of P801's STAR. The other clauses retain exactly P801's sample spaces and records. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1019
open S10 P801

def TreeStar (T R : Hierarchy) (O : Window) (shift : ℝ) : Prop :=
  ∀ s t, T.active s → R.active t → nodeWindow T s ≤ O → nodeWindow R t ≤ O →
    nodeWindow R t ≤ nodeWindow T s →
    2 * heightGap ≤ |nodeHeight T s - (nodeHeight R t - shift)| →
    ∃ i, T.active (i :: s) ∧ nodeWindow R t ≤ nodeWindow T (i :: s)

def BothSigns : Prop :=
  ∀ (U : Window), S43.BoundedDisk U → ∀ c : ℝ,
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ s, S43.ActiveNode U c h s →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      Set.Infinite {i : ℕ | S43.ActiveNode U c h (i :: s) ∧
        (S43.nodeState U c h (i :: s)).2 =
          (S43.nodeState U c h s).2 + σ * (2 * heightGap)}

def StarComparison : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ᵐ ω ∂P, ω ∈ G → ∀ a : AlignedRealLift U V O (h ω) (k ω),
      TreeStar (T ω) (R ω) O ((a.shift : ℝ) * commonPeriod) ∧
      TreeStar (R ω) (T ω) O (-((a.shift : ℝ) * commonPeriod))

def EqualDomainRigidity : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ᵐ ω ∂P, ω ∈ G → ∀ a : AlignedRealLift U V O (h ω) (k ω),
      ∀ s t, (T ω).active s → (R ω).active t →
        nodeWindow (T ω) s ≤ O → nodeWindow (R ω) t ≤ O →
        nodeWindow (T ω) s = nodeWindow (R ω) t →
          nodeHeight (T ω) s = a.alignedHeight (nodeHeight (R ω) t)

def MeanBounds : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ s t, ∃ g v, IntersectionRecord flags P U V O h k T R G s t g v ∧
      ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
        ∀ a : AlignedRealLift U V O (h ω) (k ω),
        ∀ z ∈ points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t),
          min (nodeHeight (T ω) s) (a.alignedHeight (nodeHeight (R ω) t)) ≤ v ω z ∧
          v ω z ≤ max (nodeHeight (T ω) s) (a.alignedHeight (nodeHeight (R ω) t))

def TraceIdentification : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ (s t : Address) (g : Ω → Fld U) (v : Ω → ℂ → ℝ),
      IntersectionRecord flags P U V O h k T R G s t g v →
      ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
        ∀ a : AlignedRealLift U V O (h ω) (k ω),
        BoundaryTraceOn U (g ω) (nodeWindow (R ω) t) (nodeWindow (T ω) s)
          (a.alignedHeight (nodeHeight (R ω) t))

/-- Exact BoundaryComparison with quantitative STAR and no lattice restriction. -/
def BoundaryComparison : Prop :=
  BothSigns ∧
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [MeasurableSpace Ω]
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

def Gap3Repaired : Prop :=
  S43.U6_1a → JointLocality → X6.Extremal → BoundaryComparison

theorem boundaryComparison_of (hs : BothSigns) (hst : StarComparison)
    (hr : EqualDomainRigidity) (hb : MeanBounds) (ht : TraceIdentification) :
    BoundaryComparison := by
  refine ⟨hs, ?_⟩
  intro Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp
  constructor
  · filter_upwards [hst Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp,
      hr Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp] with ω hstar hrig
    intro hg a
    exact ⟨(hstar hg a).1, (hstar hg a).2, hrig hg a⟩
  · intro s t
    obtain ⟨g, v, hrec, hbound⟩ := hb Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t
    refine ⟨g, v, hrec, ?_⟩
    filter_upwards [hbound,
      ht Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t g v hrec]
      with ω hbound htrace
    exact fun he a => ⟨hbound he a, htrace he a⟩

end CriticalFK.P1019

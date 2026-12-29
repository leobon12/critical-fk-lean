import CriticalFK.P801Plan

/-! P1012: separate the two locality constructions from identification of
the harmonic representative in a contained cell. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1012
open S10 P801

/-- The distribution-valued character law, before choosing a harmonic
representative on the random intersection. -/
def IntersectionCharacters : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ s t : Address, ∃ g : Ω → Fld U,
      FullRecordOn (jointCellRecord flags U V h k T R s t) P U
        (cellEvent O G T R s t) h g
        (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t)

/-- Harmonic representation of any mean satisfying the full intersection
characters. Values off the successful intersection are unrestricted. -/
def IntersectionHarmonic : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ (s t : Address) (g : Ω → Fld U),
      FullRecordOn (jointCellRecord flags U V h k T R s t) P U
        (cellEvent O G T R s t) h g
        (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) →
      ∃ v : Ω → ℂ → ℝ, IntersectionRecord flags P U V O h k T R G s t g v

def IntersectionExistence : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ s t : Address, ∃ g v, IntersectionRecord flags P U V O h k T R G s t g v

def ContainedMean : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ (s t : Address) (g : Ω → Fld U) (v : Ω → ℂ → ℝ),
      IntersectionRecord flags P U V O h k T R G s t g v →
      ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
        ∀ a : AlignedRealLift U V O (h ω) (k ω),
        nodeWindow (R ω) t ≤ nodeWindow (T ω) s →
        ∀ z ∈ points (nodeWindow (R ω) t),
          v ω z = a.alignedHeight (nodeHeight (R ω) t)

theorem intersectionExistence_of (hi : IntersectionCharacters)
    (hh : IntersectionHarmonic) : IntersectionExistence := by
  intro Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp s t
  obtain ⟨g, hg⟩ := hi Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t
  obtain ⟨v, hv⟩ := hh Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t g hg
  exact ⟨g, v, hv⟩

theorem jointLocality_of (hu : FullRecordUnion) (hi : IntersectionExistence)
    (hc : ContainedMean) : JointLocality := by
  refine ⟨hu, ?_⟩
  intro Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp s t
  obtain ⟨g, v, hv⟩ := hi Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t
  exact ⟨g, v, hv, hc Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t g v hv⟩

theorem Gap1_outline (hu : S43.U6_1a → FullRecordUnion)
    (hi : S43.U6_1a → IntersectionExistence)
    (hc : S43.U6_1a → ContainedMean) : P801.Gap1 :=
  fun hF => jointLocality_of (hu hF) (hi hF) (hc hF)

end CriticalFK.P1012

import CriticalFK.P1072Records
import CriticalFK.P1072Mean

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1072
open S10 P801

def ScalarIntersection : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ s t : Address,
      ScalarCharacters (jointCellRecord flags U V h k T R s t) P U
        (cellEvent O G T R s t) h
        (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t)

theorem intersectionCharacters_of_scalar (hs : ScalarIntersection) :
    P1012.IntersectionCharacters := by
  intro Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp s t
  haveI := hp.probability
  have hJ := jointRecord_le hp.flags_le hp.left.1 hp.right.1
    hp.left.2.1 hp.right.2.1 s t
  have hE := cellEvent_measurable U V O h k T R hp.success s t
  have hW := jointWindow_measurable flags U V h k T R s t
  have hsub := intersection_sub hp s t
  have hsub' : ∀ᵐ ω ∂P.restrict (cellEvent O G T R s t),
      nodeWindow (T ω) s ⊓ nodeWindow (R ω) t ≤ U :=
    (ae_restrict_iff' (hJ _ hE)).2 hsub
  have hc := hs Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t
  exact fullRecordOn_of_scalar hJ hp.left.1 hW hE hsub hc
    (meanVersion_of_scalar hU.2 hJ hp.left.1 hsub' hc)

theorem Gap2_outline
    (hs : S43.U6_1a → FullRecordUnion → ScalarIntersection) : P1012.Gap2 := by
  intro hF hu
  exact intersectionCharacters_of_scalar (hs hF hu)

end CriticalFK.P1072

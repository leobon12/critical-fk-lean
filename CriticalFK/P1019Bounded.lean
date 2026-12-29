import CriticalFK.P1019Rigidity
import CriticalFK.P1019Signs

/-! Assembly with the weakest trace input: only the record which already
satisfies the two-sided mean bound has to have the open-arc trace. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1019
open S10 P801

/-- The two-sided bound of an intersection mean, on the success event. -/
def BoundedOn {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (U V O : Window)
    (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy) (G : Set Ω)
    (s t : Address) (v : Ω → ℂ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
    ∀ a : AlignedRealLift U V O (h ω) (k ω),
    ∀ z ∈ points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t),
      min (nodeHeight (T ω) s) (a.alignedHeight (nodeHeight (R ω) t)) ≤ v ω z ∧
      v ω z ≤ max (nodeHeight (T ω) s) (a.alignedHeight (nodeHeight (R ω) t))

/-- Open-arc trace of a full intersection mean which is KNOWN to be bounded. -/
def BoundedTrace : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ (s t : Address) (g : Ω → Fld U) (v : Ω → ℂ → ℝ),
      IntersectionRecord flags P U V O h k T R G s t g v →
      BoundedOn P U V O h k T R G s t v →
      ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
        ∀ a : AlignedRealLift U V O (h ω) (k ω),
        BoundaryTraceOn U (g ω) (nodeWindow (R ω) t) (nodeWindow (T ω) s)
          (a.alignedHeight (nodeHeight (R ω) t))

theorem comparison_of_bounded (hF : S43.U6_1a) (hS : S43.U6_1a_signs)
    (hst : StarComparison) (hb : MeanBounds) (ht : BoundedTrace) :
    P801.BoundaryComparison := by
  refine ⟨bothSigns_of hF hS, ?_⟩
  intro Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp
  constructor
  · filter_upwards [hst Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp,
      equalDomainRigidity_of hF Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp]
      with ω hstar hrig
    exact fun hg a => ⟨(hstar hg a).1, (hstar hg a).2, hrig hg a⟩
  · intro s t
    obtain ⟨g, v, hrec, hbound⟩ := hb Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t
    refine ⟨g, v, hrec, ?_⟩
    filter_upwards [hbound,
      ht Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t g v hrec hbound]
      with ω hbound htrace
    exact fun he a => ⟨hbound he a, htrace he a⟩

end CriticalFK.P1019

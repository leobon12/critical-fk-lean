import CriticalFK.P1072Assembly
import CriticalFK.P1072Limit

/-! Two independent locality steps; the measurable exhaustion, scalar limit,
distributional mean, and exact target assembly are already proved. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1072
open S10 P801

/-- Prove the full scalar law on each finite union of rational balls inside
the intersection, with the exterior of that finite union additionally revealed.
Use P201.fill/fill_fin, P38.ae_cell_property and P203Generations to retain
the two finite ancestral records. Apply the union interface after localization;
AdmissiblePair.markov retains flags. stageWindow reveals the field on failure. -/
def Gap1 : Prop := S43.U6_1a → FullRecordUnion →
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ s t : Address, ∀ n : ℕ,
      let J := jointCellRecord flags U V h k T R s t
      let E := cellEvent O G T R s t
      let W := fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t
      @ScalarCharacters Ω (stageRecord J U E h W n) mΩ P U E h (stageWindow E W n)

/-- Descend the first moments from the decreasing exterior records to the
EXACT joined cell record. Use Martingale.exists_seq_ae_tendsto_condExp_iInf
(InteractingSLE/Stochastic/Martingale/Backward.lean) for a subsequence,
the union interface's recorded mean, P25.germ_eq, and the full single-cell
kernel transferred by P38CellTransfer/P203Generations. Identify the limiting
mean; do not assume the intersection of sigma-algebras equals J. -/
def Gap2 : Prop := S43.U6_1a → FullRecordUnion →
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ s t : Address,
      let J := jointCellRecord flags U V h k T R s t
      let E := cellEvent O G T R s t
      let W := fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t
      ∀ φ : Test U, ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ᵐ ω ∂P.restrict E,
          Tendsto (fun n => P[fun ω => h ω φ | stageRecord J U E h W (ns n)] ω)
            atTop (𝓝 (P[fun ω => h ω φ | J] ω))

theorem scalarIntersection_plan (h1 : Gap1) (h2 : Gap2)
    (hF : S43.U6_1a) (hu : FullRecordUnion) : ScalarIntersection := by
  intro Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp s t
  haveI := hp.probability
  have hJ := jointRecord_le hp.flags_le hp.left.1 hp.right.1
    hp.left.2.1 hp.right.2.1 s t
  have hE := cellEvent_measurable U V O h k T R hp.success s t
  have hW := jointWindow_measurable flags U V h k T R s t
  have hsub : ∀ᵐ ω ∂P.restrict (cellEvent O G T R s t),
      nodeWindow (T ω) s ⊓ nodeWindow (R ω) t ≤ U :=
    (ae_restrict_iff' (hJ _ hE)).2 (intersection_sub hp s t)
  exact scalarCharacters_of_stages hU.2 hJ hp.left.1 hE hW hsub
    (h1 hF hu Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t)
    (h2 hF hu Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t)

/-- Assembly of the original target, with its exact record and all tests. -/
theorem Gap2_plan (h1 : Gap1) (h2 : Gap2) : P1012.Gap2 :=
  Gap2_outline (scalarIntersection_plan h1 h2)

end CriticalFK.P1072

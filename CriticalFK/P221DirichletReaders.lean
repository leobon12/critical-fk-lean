import CriticalFK.P221LayerFrame
import CriticalFK.P221AllSideReaders

/-! Actual component readers without a bounded-side assumption. -/
noncomputable section
open MeasureTheory Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

def RawDirichletReads (N : HalfNode) : Prop :=
  ∀ a : List ℕ, (points (sweepNode N.domain N.mean N.field a).domain).Nonempty →
    IsDirichletDomain (sweepNode N.domain N.mean N.field a).domain ∧
    LayerFrame (sweepNode N.domain N.mean N.field a).domain
      (halfLayer (sweepNode N.domain N.mean N.field a).domain
        (sweepNode N.domain N.mean N.field a).mean
        (sweepNode N.domain N.mean N.field a).field)
      ((sweepNode N.domain N.mean N.field a).mean * heightGap) ∧
    P211.Reads (sweepNode N.domain N.mean N.field a).domain
      ((sweepNode N.domain N.mean N.field a).mean * heightGap)
      (sweepNode N.domain N.mean N.field a).field

theorem all_caller_raw_readers_of (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ d root C, CanonicalCaller d J root C →
      RawDirichletReads C.node := by
  filter_upwards [caller_rawProperty_of h1 hb hh scalar_dirichlet_meas scalar_dirichlet_ae,
    caller_rawProperty_of h1 hb hh (scalar_frame_meas h1.1) (scalar_frame_ae h1.1),
    all_caller_raw_means_of h1 hb hh] with J hd hf hr d root C hC a ha
  exact ⟨hd d root C hC a ha, hf d root C hC a ha, hr d root C hC a ha⟩

theorem stage_dirichlet_reader (C : UnroutedCaller)
    (hconn : IsPreconnected (points C.node.domain))
    (hgood : ∀ a : List ℕ,
      (points (sweepNode C.node.domain C.node.mean C.node.field a).domain).Nonempty →
      IsDirichletDomain (sweepNode C.node.domain C.node.mean C.node.field a).domain ∧
        LayerFrame (sweepNode C.node.domain C.node.mean C.node.field a).domain
          (halfLayer (sweepNode C.node.domain C.node.mean C.node.field a).domain
            (sweepNode C.node.domain C.node.mean C.node.field a).mean
            (sweepNode C.node.domain C.node.mean C.node.field a).field)
          ((sweepNode C.node.domain C.node.mean C.node.field a).mean * heightGap))
    (hread : ∀ a : List ℕ,
      (points (sweepNode C.node.domain C.node.mean C.node.field a).domain).Nonempty →
      P211.Reads (sweepNode C.node.domain C.node.mean C.node.field a).domain
        ((sweepNode C.node.domain C.node.mean C.node.field a).mean * heightGap)
        (sweepNode C.node.domain C.node.mean C.node.field a).field)
    (k : Fin 2) {x : ℂ} (hx : x ∈ points C.node.domain \ stageTrace C k) :
    ∃ D : Window, IsDirichletDomain D ∧
      points D = connectedComponentIn (points C.node.domain \ stageTrace C k) x ∧
      P211.Reads D (stageMean C k x + C.node.mean * heightGap)
        (restrictField D C.node.field) := by
  have hC : (points C.node.domain).Nonempty := ⟨x, hx.1⟩
  have hl : ∀ i, CellIndex C.node.domain (halfLayer C.node.domain C.node.mean C.node.field) i →
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean - 1) * heightGap ∨
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean + 1) * heightGap := by
    intro i hi
    have hh := (hgood [] hC).2.lab i hi
    simpa only [sweepNode, List.foldl_nil, rootNode, sub_mul, add_mul, one_mul] using hh
  have htrace : rawDrawing C.node.domain C.node.mean C.node.field (k.val + 1) =
      stageTrace C k := rawDrawing_eq_drawn_two _ _ _ hC hl _ (by omega)
  have hxraw : x ∈ points C.node.domain \
      rawDrawing C.node.domain C.node.mean C.node.field (k.val + 1) := htrace ▸ hx
  obtain ⟨a, ha, hxa⟩ := raw_complement_covered _ _ _ _ x hxraw
  obtain ⟨y, hy, he⟩ := raw_node_is_component C.node.domain C.node.mean C.node.field
    hconn (fun a ha => (hgood a ha).2.closure)
    (fun a ha => (hgood a ha).2.frontier) a ⟨x, hxa⟩
  have hxy : x ∈ connectedComponentIn
      (points C.node.domain \ rawDrawing C.node.domain C.node.mean C.node.field a.length) y :=
    he ▸ hxa
  have he' := he.trans (connectedComponentIn_eq hxy)
  rw [ha, htrace] at he'
  refine ⟨_, (hgood a ⟨x, hxa⟩).1, he', ?_⟩
  have hr := hread a ⟨x, hxa⟩
  rw [P211.field_restrict] at hr
  have hm := stageMean_of_raw_cell C k a ha hxa
  have hm' : stageMean C k x + C.node.mean * heightGap =
      (sweepNode C.node.domain C.node.mean C.node.field a).mean * heightGap := by linarith
  rw [hm']
  exact hr

/-- Each full remaining component is Dirichlet; only components internal to
an observation buffer will later require planar boundedness. -/
def StageDirichletReadable (C : UnroutedCaller) : Prop :=
  ∀ k : Fin 2, ∀ x ∈ points C.node.domain \ stageTrace C k,
    ∃ D : Window, IsDirichletDomain D ∧
      points D = connectedComponentIn (points C.node.domain \ stageTrace C k) x ∧
      P211.Reads D (stageMean C k x + C.node.mean * heightGap)
        (restrictField D C.node.field)

theorem connected_of_dirichlet {V : Window} (hV : IsDirichletDomain V) :
    IsConnected (points V) := by
  rcases hV with h | h
  · exact (P201.dirichlet_iff1.mp h).1
  · exact (P201.dirichlet_iff2.mp h).1

theorem stageDirichletReadable_of_raw (C : UnroutedCaller)
    (hR : RawDirichletReads C.node) : StageDirichletReadable C := by
  intro k x hx
  have hD := (hR [] ⟨x, hx.1⟩).1
  exact stage_dirichlet_reader C (connected_of_dirichlet hD).isPreconnected
    (fun a ha => ⟨(hR a ha).1, (hR a ha).2.1⟩) (fun a ha => (hR a ha).2.2) k hx

theorem all_caller_stage_readers_of (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ d root C, CanonicalCaller d J root C →
      StageDirichletReadable C := by
  filter_upwards [all_caller_raw_readers_of h1 hb hh] with J hJ d root C hC
  exact stageDirichletReadable_of_raw C (hJ d root C hC)

end CriticalFK.P221

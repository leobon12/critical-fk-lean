import CriticalFK.P221DirichletReaders
import CriticalFK.P221NestedPatterns

/-! The three complementary levels belonging to an actual caller. These
identities do not identify a raw history with a wall-depth sublevel. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

def callerLevel (C : UnroutedCaller) (k : Fin 3) : Set ℂ :=
  points C.root.domain \ rawDrawing C.root.domain C.root.mean C.root.field
    (C.address.length + k.val)

theorem callerLevel_open (C : UnroutedCaller) (k : Fin 3) :
    IsOpen (callerLevel C k) := C.root.domain.isOpen.sdiff isClosed_closure

theorem callerLevel_antitone (C : UnroutedCaller) : Antitone (callerLevel C) := by
  intro i j hij z hz
  exact ⟨hz.1, fun h => hz.2
    (rawDrawing_mono _ _ _ (Nat.add_le_add_left hij _) h)⟩

theorem rawDirichletReads_restart {N : HalfNode} (hN : RawDirichletReads N)
    (a : List ℕ) : RawDirichletReads (sweepNode N.domain N.mean N.field a) := by
  exact rawProperty_restart (Q := fun D m h => IsDirichletDomain D ∧
    LayerFrame D (halfLayer D m h) (m * heightGap) ∧
      P211.Reads D (m * heightGap) h) hN a

theorem callerLevel_component (C : UnroutedCaller)
    (hR : RawDirichletReads C.root) (hne : (points C.node.domain).Nonempty) :
    ∃ x, x ∈ points C.node.domain ∧
      points C.node.domain = connectedComponentIn (callerLevel C 0) x := by
  have hroot : (points C.root.domain).Nonempty := hne.mono
    (P214.sweepNode_domain_subset_root C.root.domain C.root.mean C.root.field C.address)
  simpa only [callerLevel, Fin.val_zero, Nat.add_zero, UnroutedCaller.node] using
    raw_node_is_component C.root.domain C.root.mean C.root.field
      (connected_of_dirichlet (hR [] hroot).1).isPreconnected
      (fun a ha => (hR a ha).2.1.closure)
      (fun a ha => (hR a ha).2.1.frontier) C.address hne

theorem stageTrace_eq_callerLevel (C : UnroutedCaller)
    (hR : RawDirichletReads C.root) (hne : (points C.node.domain).Nonempty)
    (k : Fin 2) :
    stageTrace C k = frontier (points C.node.domain) ∪
      (points C.node.domain \ callerLevel C ⟨k.val + 1, by omega⟩) := by
  have hl : ∀ i, CellIndex C.node.domain (halfLayer C.node.domain C.node.mean C.node.field) i →
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean - 1) * heightGap ∨
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean + 1) * heightGap := by
    intro i hi
    simpa only [UnroutedCaller.node, sub_mul, add_mul, one_mul] using
      (hR C.address hne).2.1.lab i hi
  rw [stageTrace_eq_raw_history C (fun a ha => (hR a ha).2.1.closure) hne hl k]
  congr 1
  ext z
  have hsub := P214.sweepNode_domain_subset_root
    C.root.domain C.root.mean C.root.field C.address
  constructor
  · rintro ⟨hzT, hzD⟩
    exact ⟨hzD, fun hz => hz.2 hzT⟩
  · rintro ⟨hzD, hz⟩
    exact ⟨by by_contra hzT; exact hz ⟨hsub hzD, hzT⟩, hzD⟩

/-- The event is simultaneous in the depth reader, comparison root, base
wall, side and raw address. It includes the caller's original root data. -/
theorem all_caller_root_readers_of (h1 : U6_1a) (hb : U6_1b) (hh : U6_1h) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ d root C, CanonicalCaller d J root C →
      RawDirichletReads C.root := by
  filter_upwards [ae_all_iff.mpr fun p =>
      wall_rawProperty_of h1 hb hh scalar_dirichlet_meas scalar_dirichlet_ae p,
    ae_all_iff.mpr fun p => wall_rawProperty_of h1 hb hh
      (scalar_frame_meas h1.1) (scalar_frame_ae h1.1) p,
    ae_all_iff.mpr fun p => wall_rawProperty_of h1 hb hh
      scalar_reads_meas scalar_reads_ae p]
    with J hd hf hr d root C hC
  obtain ⟨n, s, a, W, hW, _, _, rfl, _⟩ := hC
  obtain ⟨p, hp⟩ := (occurs_comparisonWalls_iff J W).mp ⟨n, hW⟩
  rw [callerFrom_root d J root n s a W hW]
  exact fun e he => ⟨hd p W hp s e he, hf p W hp s e he, hr p W hp s e he⟩

end CriticalFK.P221

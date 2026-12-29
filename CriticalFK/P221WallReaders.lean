import CriticalFK.P221RawRegular
import CriticalFK.P221ConditionalSupport
import CriticalFK.P212Final
import CriticalFK.P208Traces

/-! Transfer of the measurable raw-node event to bounded wall sides.
The two named probabilistic inputs are explicit; this is not a P6.11 wrapper. -/
noncomputable section
open MeasureTheory Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem wall_rawReads_of (h1 : S10.U6_1a) (h2 : S10.P6_1) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ p W, Occurs (walls p J) W → ∀ s : Side,
      IsJordanWindow (sideWindow W s) → RawReads (P211.sideNode J W s) := by
  refine ae_all_iff.mpr fun p => ?_
  apply P211.walls_all (q := RawReads)
    (fun Ω _ V h N hh _ hN => measurableSet_rawReads h1.1 hh hN)
    (fun V hV c => ae_rawReads h1.1 ⟨P212.isDirichlet_of_jordan hV, hV.2⟩
      (P212.nonempty_jordan hV) c) h2.1 h2.2.1 p

theorem caller_readers_of_root (C : UnroutedCaller)
    (hr : RawReads C.root) (hD : P211.DW C.root.domain)
    (hconn : IsPreconnected (points C.root.domain))
    (hne : (points C.node.domain).Nonempty) :
    RawReads C.node ∧ StageMeanReadable C := by
  have hc : RawReads C.node := rawReads_restart hr C.address
  have hd : P211.DW C.node.domain := rawReads_domains hr hD C.address hne
  exact ⟨hc, stageMeanReadable_of_rawReads C hc hd
    (raw_node_preconnected C.root.domain C.root.mean C.root.field hconn C.address)⟩

theorem caller_field_restrict (C : UnroutedCaller) (h : PlaneField)
    (hroot : C.root.field = restrictField C.root.domain h) :
    C.node.field = restrictField C.node.domain h := by
  calc
    C.node.field = restrictField C.node.domain C.root.field :=
      P211.field_restrict C.root.domain C.root.mean C.root.field C.address
    _ = restrictField C.node.domain (restrictField C.root.domain h) :=
      congrArg (restrictField C.node.domain) hroot
    _ = restrictField C.node.domain h := by
      change restrictField (sweepNode C.root.domain C.root.mean C.root.field C.address).domain
        (restrictField C.root.domain h) = _
      rw [Lib.N28_2Fin.restrict_restrict
        (P214.sweepNode_domain_subset_root C.root.domain C.root.mean C.root.field C.address)
        le_top]
      rfl

theorem callerFrom_root (d : DepthReader) (J : AuxiliaryField)
    (root n : ℕ) (s : Side) (a : List ℕ) (W : S10.Wall)
    (hW : comparisonWalls J n = some W) :
    (callerFrom d J root n s a).root = P211.sideNode J W s := by
  simp [callerFrom, selectedWall, hW, P211.sideNode, baseMean, baseField]
  rw [hW]
  rfl

theorem bounded_caller_readers_of (h1 : S10.U6_1a) (h2 : S10.P6_1) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ d root C, CanonicalCaller d J root C →
      IsJordanWindow C.root.domain → (points C.node.domain).Nonempty →
      RawReads C.node ∧ StageMeanReadable C ∧
        ∃ h : PlaneField, IsRealLift J h ∧ C.node.field = restrictField C.node.domain h := by
  filter_upwards [wall_rawReads_of h1 h2,
    ae_all_iff.mpr fun p => P208.selected_liftAtWall_of h2.1 h2.2.1 p]
    with J hJ hL
  intro d root C hC hCJ hne
  obtain ⟨n, s, a, W, hW, _, _, rfl, _⟩ := hC
  obtain ⟨p, hp⟩ := (occurs_comparisonWalls_iff J W).mp ⟨n, hW⟩
  have hr := callerFrom_root d J root n s a W hW
  have hs : IsJordanWindow (sideWindow W s) := by
    simpa only [hr, P211.sideNode, rootNode] using hCJ
  have hh := caller_readers_of_root (callerFrom d J root n s a)
    (hr.symm ▸ hJ p W hp s hs)
    ⟨P212.isDirichlet_of_jordan hCJ, hCJ.2⟩ (P212.preconn_jordan hCJ) hne
  refine ⟨hh.1, hh.2, liftAtWall J W, (hL p W hp).1, ?_⟩
  apply caller_field_restrict
  rw [hr]
  rfl

end CriticalFK.P221

import CriticalFK.P221CanonicalAssembly
import CriticalFK.P221RawShift

/-! Assembly of the actual canonical caller readout from the base-side
wall-ball identity. The restart includes every later raw generation. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem caller_rawDrawing_eq_graph (S : WallSystem) (root : ℕ)
    (C : UnroutedCaller) (hR : RawDirichletReads C.root)
    (offset : ℕ) (hdepth : C.depth = offset + C.address.length)
    (hraw : ∀ n, rawDrawing C.root.domain C.root.mean C.root.field n ∩
      points C.root.domain =
      (pt ⁻¹' fullWallBall S root (offset + n)) ∩ points C.root.domain)
    (n : ℕ) :
    rawDrawing C.node.domain C.node.mean C.node.field n ∩ points C.node.domain =
      (pt ⁻¹' fullWallBall S root (C.depth + n)) ∩ points C.node.domain := by
  have he := raw_restart_restrict C.root.domain C.root.mean C.root.field
    (fun a ha => (hR a ha).2.1.closure) C.address n
  change rawDrawing C.node.domain C.node.mean C.node.field n ∩ points C.node.domain =
    rawDrawing C.root.domain C.root.mean C.root.field (C.address.length + n) ∩
      points C.node.domain at he
  rw [he, hdepth, Nat.add_assoc]
  have hs := P214.sweepNode_domain_subset_root
    C.root.domain C.root.mean C.root.field C.address
  ext x
  have hh := Set.ext_iff.mp (hraw (C.address.length + n)) x
  constructor
  · rintro ⟨hx, hd⟩
    exact ⟨(hh.mp ⟨hx, hs hd⟩).1, hd⟩
  · rintro ⟨hx, hd⟩
    exact ⟨(hh.mpr ⟨hx, hs hd⟩).1, hd⟩

theorem callerFrom_graphReadout {d : DepthReader} (hd : IsGraphDepth d)
    (J : AuxiliaryField) (hS : P220.Planar (comparisonWalls J))
    (root base : ℕ) (W : S10.Wall) (hbase : comparisonWalls J base = some W)
    (s : Side) (a : List ℕ) (hr : (wallTrace (comparisonWalls J) root).Nonempty)
    (hsep : base = root ∨ Disjoint (wallTrace (comparisonWalls J) root) (W.side s))
    (hfin : d (comparisonWalls J) root base < ⊤)
    (hR : RawDirichletReads (P211.sideNode J W s))
    (hraw : ∀ n, rawDrawing (sideWindow W s) (baseMean W s) (baseField J W s) n ∩
      points (sideWindow W s) =
      (pt ⁻¹' fullWallBall (comparisonWalls J) base n) ∩ points (sideWindow W s))
    (hfront : frontier (points (sideWindow W s)) ⊆
      pt ⁻¹' wallTrace (comparisonWalls J) base)
    (hne : (points (callerFrom d J root base s a).node.domain).Nonempty) :
    CallerGraphReadout (comparisonWalls J) root (callerFrom d J root base s a) := by
  let C := callerFrom d J root base s a
  have he : C.root = P211.sideNode J W s := callerFrom_root d J root base s a W hbase
  have hR' : RawDirichletReads C.root := he.symm ▸ hR
  have hcs := callerFrom_global_readout hd J hS root base W hbase s a hr
    hsep hfin hR hraw hfront hne
  refine ⟨rawDirichletReads_restart hR' a, hcs.1, hcs.2, ?_⟩
  have hshift := rawDrawing_shift_in_side hd hS hbase hr hsep hfin
    (P211.sideNode J W s) (P209.points_sideWindow (hS.valid base W hbase) s) hraw
  intro n
  exact (caller_rawDrawing_eq_graph (comparisonWalls J) root C hR'
    (d (comparisonWalls J) root base).toNat rfl (he.symm ▸ hshift) n).symm

end CriticalFK.P221

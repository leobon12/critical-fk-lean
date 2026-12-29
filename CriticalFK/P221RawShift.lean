import CriticalFK.P221CallerSublevels

/-! Local form of the raw/full-wall identity and its canonical-root shift. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem rawDrawing_restrict_of_image_eq (R : HalfNode) (S : WallSystem)
    (base n : ℕ)
    (he : pt '' rawDrawing R.domain R.mean R.field n =
      fullWallBall S base n ∩ pt '' closure (points R.domain)) :
    rawDrawing R.domain R.mean R.field n ∩ points R.domain =
      (pt ⁻¹' fullWallBall S base n) ∩ points R.domain := by
  ext x
  constructor
  · rintro ⟨hx, hxR⟩
    exact ⟨(he ▸ mem_image_of_mem pt hx).1, hxR⟩
  · rintro ⟨hx, hxR⟩
    have hm : pt x ∈ pt '' rawDrawing R.domain R.mean R.field n :=
      he.symm ▸ ⟨hx, mem_image_of_mem pt (subset_closure hxR)⟩
    obtain ⟨y, hy, hxy⟩ := hm
    exact ⟨OnePoint.coe_injective hxy ▸ hy, hxR⟩

theorem rawDrawing_shift_in_side {d : DepthReader} (hd : IsGraphDepth d)
    {S : WallSystem} (hS : P220.Planar S) {root base : ℕ} {W : S10.Wall}
    (hbase : S base = some W) {s : Side} (hr : (wallTrace S root).Nonempty)
    (hsep : base = root ∨ Disjoint (wallTrace S root) (W.side s))
    (hfin : d S root base < ⊤) (R : HalfNode)
    (hside : points R.domain = pt ⁻¹' W.side s)
    (hraw : ∀ n, rawDrawing R.domain R.mean R.field n ∩ points R.domain =
      (pt ⁻¹' fullWallBall S base n) ∩ points R.domain) (n : ℕ) :
    rawDrawing R.domain R.mean R.field n ∩ points R.domain =
      (pt ⁻¹' fullWallBall S root ((d S root base).toNat + n)) ∩ points R.domain := by
  rw [hraw n, hside]
  have he := fullWallBall_shift_canonical hd hS hbase hr hsep hfin n
  exact (congrArg (fun A : Set Sph => pt ⁻¹' A) he).symm

theorem root_frontier_subset_shifted_ball {d : DepthReader} (hd : IsGraphDepth d)
    (S : WallSystem) (root base : ℕ) (R : HalfNode)
    (hfront : frontier (points R.domain) ⊆ pt ⁻¹' wallTrace S base)
    (hfin : d S root base < ⊤) (n : ℕ) :
    frontier (points R.domain) ⊆
      pt ⁻¹' fullWallBall S root ((d S root base).toNat + n) := by
  intro x hx
  rw [fullWallBall_eq_depth hd]
  refine mem_iUnion₂.mpr ⟨base, ?_, hfront hx⟩
  rw [Nat.cast_add, ENat.natCast_toNat (ne_of_lt hfin)]
  exact le_add_right le_rfl

/-- A concrete canonical caller has the global component and layer readers
as soon as its base-side raw identity is available. No extra ancestor data
is retained in these readers. -/
theorem callerFrom_global_readout {d : DepthReader} (hd : IsGraphDepth d)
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
    let C := callerFrom d J root base s a
    (∃ x, x ∈ points C.node.domain ∧ points C.node.domain =
      connectedComponentIn (callerGraphLevel (comparisonWalls J) root C 0) x) ∧
    (∀ k : Fin 2, stageTrace C k = frontier (points C.node.domain) ∪
      (points C.node.domain \ callerGraphLevel (comparisonWalls J) root C
        ⟨k.val + 1, by omega⟩)) := by
  let C := callerFrom d J root base s a
  have he : C.root = P211.sideNode J W s := callerFrom_root d J root base s a W hbase
  have hraw' := rawDrawing_shift_in_side hd hS hbase hr hsep hfin
    (P211.sideNode J W s) (P209.points_sideWindow (hS.valid base W hbase) s) hraw
  have hlevel : ∀ k, callerLevel C k =
      points C.root.domain ∩ callerGraphLevel (comparisonWalls J) root C k := by
    apply callerLevel_eq_graphLevel (comparisonWalls J) root C
      (d (comparisonWalls J) root base).toNat rfl
    exact he.symm ▸ hraw'
  refine ⟨caller_graph_component _ root C (he.symm ▸ hR) hne (hlevel 0) ?_,
    stageTrace_eq_graphLevel _ root C (he.symm ▸ hR) hne hlevel⟩
  have hdepth : C.depth = (d (comparisonWalls J) root base).toNat + a.length := rfl
  rw [hdepth, he]
  exact root_frontier_subset_shifted_ball hd
    (comparisonWalls J) root base (P211.sideNode J W s) hfront hfin a.length

end CriticalFK.P221

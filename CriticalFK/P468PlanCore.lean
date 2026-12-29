import CriticalFK.P468LoopRoot
import CriticalFK.P468Unique
import CriticalFK.P468RootIntegral
import CriticalFK.S44Splits

/-! Interfaces and completed deterministic assembly for the independent P468 gaps. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped Classical ENNReal NNReal
namespace CriticalFK.P468
open S44 P25

abbrev NodesGood (x : Duo) : Prop :=
  ∀ s σ v, bead s x σ = some v → GoodNode s σ.length v

structure GeometryData (d : S05.MarkedD) (x : Duo) (g : S05.Geometry) : Prop where
  marks : P112.Marks d
  gen : P106.Gen g
  tour : IsTour x.2 g
  domains : LoopDomains x.2
  disjoint : DisjointRings x.2

structure TreeData (x : Duo) (ω : Om) : Prop where
  loops : LoopMatch ω x.2
  geometry : TreeGeometry ω
  pockets : TreePockets ω
  noTouch : TreeNoTouch ω
  lines : TreeLines x.1 x.2 ω
  full : volume (H \ cuttingTree.rg beadInterior ω) = 0

abbrev CellRegular (x : Duo) : Prop := ∀ s σ v, cell s x σ = some v →
  P47.CriticalGood v.duo.1 ∧ CriticalBoundaryFull2 v.duo.1

abbrev sampleGeometry (c : ℝ) (w : S05.MarkedD × Fld dWin) : S05.Geometry :=
  (signedExploration c w.1.1.2 w.1.2 w.2).geometry

/-- The endpoint is expressed on the sphere, so the infinity mark has no junk value. -/
def RootAt (d : S05.MarkedD) (v : Node) (e : Bool) (ch : S05.PinchDisk S05.D) : Prop :=
  pt ch.root = S05.parentChart d (v.chart (if e then pt 0 else pole))

theorem cell_parent_image {d : S05.MarkedD} {x : Duo} {s : Side} {σ : List ℕ}
    {v : Node} (hd : P112.Marks d) (hv : cell s x σ = some v) :
    localCoord (S05.parentChart d) '' v.region = P114.Ma d '' v.region := by
  apply image_congr
  intro z hz
  exact P114.ma_chart hd ((cell_charted hv).region_subset hz).le

theorem raw_positive_root {d : S05.MarkedD} {x : Duo} {g : S05.Geometry} {ω : Om}
    (h : GeometryData d x g) (T : TreeData x ω) (N : NodesGood x)
    {s : Side} {σ : List ℕ} {v : Node} (hv : cell s x σ = some v)
    (heven : Even σ.length) {j : ℕ} {ch : S05.PinchDisk S05.D}
    (hj : S05.rawCut 2 d g j = some ch)
    (he : ch.chart '' IGBlueprint.D = P114.Ma d '' v.region) : RootAt d v true ch := by
  obtain ⟨τ, k, hm⟩ := cell_match_forward (N s) T.loops.1 T.lines T.pockets hv
  obtain ⟨a, ha, hh⟩ := hm.chart
  have hr : v.region = V (cuttingTree.ch ((s, k) :: beadAddress s τ) ω) := hh.region ha
  obtain ⟨B, -⟩ := raw_born h.marks h.gen hj
  rw [he, hr] at B
  have hp := positive_birth_mark h.marks T.loops T.geometry T.pockets h.tour
    h.domains h.disjoint hm.nonempty (hm.length ▸ heven) hm.occupied B
  have hz : v.chart (pt 0) = cuttingTree.ch ((s, k) :: beadAddress s τ) ω (pt 0) := by
    simpa only [Function.comp_apply, MoT.S16RB.mul_zero'] using
      hh (show pt (0 : ℂ) ∈ closure half from S26B.ends_frontier.1 |> frontier_subset_closure)
  have hroot : ch.root = S05.parentTrace d g (S05.birthTime d g (S05.rationalPoint j)).toNNReal := by
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hj
    rfl
  change pt ch.root = S05.parentChart d (v.chart (pt 0))
  rw [hroot, P114.ma_trace h.marks h.gen.tame, hz, ← hp]
  exact (P100.parent_pt h.marks (h.gen.tame.2 _)).symm

/-- Domain, side and parity give the literal child record; pinchChild preserves these three. -/
theorem raw_isChild {d : S05.MarkedD} {c : ℝ} {J : Fld dWin} {x : Duo}
    (hd : P112.Marks d) {s : Side} {σ : List ℕ} {v : Node}
    (hv : cell s x σ = some v) {j : ℕ} {ch : S05.PinchDisk S05.D}
    (hj : S05.rawCut 2 d (signedExploration c d.1.2 d.2 J).geometry j = some ch)
    (he : ch.chart '' IGBlueprint.D = P114.Ma d '' v.region)
    (hs : ch.side = sideNo s) (hp : ch.positive = true ↔ Even σ.length) :
    IsChildOf d (branchInField d c J) s x σ j := by
  refine ⟨v, S05.pinchChild 2 d (signedExploration c d.1.2 d.2 J).geometry ch, hv, ?_, ?_, hs, hp⟩
  · change (S05.rawCut 2 d (signedExploration c d.1.2 d.2 J).geometry j).map
      (S05.pinchChild 2 d (signedExploration c d.1.2 d.2 J).geometry) = _
    rw [hj]; rfl
  · change ch.chart '' IGBlueprint.D = _
    rw [cell_parent_image hd hv]
    exact he

/-- All the existence and both uniqueness clauses reduce to the remaining side lemma. -/
theorem children_from_sides {c : ℝ} {w : S05.MarkedD × Fld dWin} {ω : Om}
    (h : GeometryData w.1 (duoOf c w) (sampleGeometry c w))
    (T : TreeData (duoOf c w) ω) (N : NodesGood (duoOf c w))
    (hs : ∀ s σ v, cell s (duoOf c w) σ = some v → ∀ j ch,
      S05.rawCut 2 w.1 (sampleGeometry c w) j = some ch →
      ch.chart '' IGBlueprint.D = P114.Ma w.1 '' v.region → ch.side = sideNo s) :
    (∀ s σ, (cell s (duoOf c w) σ).isSome →
      ∃! j, IsChildOf w.1 (branchInField w.1 c w.2) s (duoOf c w) σ j) ∧
    ∀ j, ((branchInField w.1 c w.2).exploration.offspring j).isSome →
      ∃! p : Side × List ℕ, IsChildOf w.1 (branchInField w.1 c w.2) p.1 (duoOf c w) p.2 j := by
  apply (children_iff_exists h.marks ⟨h.gen.tame, h.gen.full0⟩ N).2
  constructor
  · intro s σ hv
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hv
    obtain ⟨j, ch, hj, he⟩ := cell_raw_domain h.marks h.gen T.loops T.geometry
      T.pockets T.noTouch h.tour N T.lines hv 2
    exact ⟨j, raw_isChild h.marks hv hj he (hs s σ v hv j ch hj he) (raw_cell_positive h.marks T.loops T.geometry T.pockets T.noTouch
      h.tour h.domains h.disjoint N T.lines hv hj he)⟩
  · intro j hj
    obtain ⟨ch', hj⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨ch, hc, -⟩ := Option.map_eq_some_iff.1 hj
    obtain ⟨s, σ, v, hv, he⟩ := raw_cell_domain h.marks h.gen T.loops T.geometry
      T.pockets T.noTouch h.tour N T.lines T.full hc
    exact ⟨(s, σ), raw_isChild h.marks hv hc he (hs s σ v hv j ch hc he) (raw_cell_positive h.marks T.loops T.geometry T.pockets T.noTouch
      h.tour h.domains h.disjoint N T.lines hv hc he)⟩

end CriticalFK.P468
#print axioms CriticalFK.P468.raw_positive_root
#print axioms CriticalFK.P468.children_from_sides

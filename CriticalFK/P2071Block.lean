import CriticalFK.P2071Solid
import CriticalFK.P2071Typical
import CriticalFK.P1994Cells
import CriticalFK.P1995Read

/-! P2071: a block covers K and stays in W, if the limits of the pieces outside of it miss K and the limits of its own pieces lie in W. Also: what a
good chart says about the limits of its pieces. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2071
open I01 P598 P1995
open ST1 (flagInclusion representative triangleCorner)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {m : MosaicMarks}

/-- The limit of piece i before the chart is applied. -/
def rawAt (x : RawSurfaceData Ω) (h : ℕ) (ω : Ω) (m : MosaicMarks) (i : ℕ) : Set ST1.Sphere :=
  spatialUpperLimit fun j => retainedCell x.primary j ω h m i

theorem rawAt_closed (h i : ℕ) : IsClosed (rawAt x h ω m i) := P591.upperLimit_closed _

theorem retained_image (h i j : ℕ) : retainedCell x.primary j ω h m i = x.primary.placement ω j ''
    ((((finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) h m)[i]?).map (·.cell)).getD ∅) := by
  unfold retainedCell mosaicPieceAt
  cases (finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) h m)[i]? with
  | none => simp
  | some p => rfl

theorem pieceAt_raw (h i : ℕ) : pieceAt x h (ω, m) i = gaugeMap .marks (x.sphere ω).1 '' rawAt x h ω m i := by
  unfold pieceAt rawAt
  rw [P591.gaugePlacement_image]
  simp only [retained_image]

/-- A compact set which the limits of some pieces miss: from some size on their cells stay away from it. -/
theorem avoid {h : ℕ} {S : Set ℕ} {C : Set ST1.Sphere} (hC : IsCompact C) (hd : ∀ i ∈ S, i < (mosaicRequests h).length → Disjoint C (rawAt x h ω m i)) :
    ∃ ε > 0, ∀ᶠ j in atTop, ∀ i ∈ S, ∀ y ∈ retainedCell x.primary j ω h m i, y ∉ Metric.thickening ε C := by
  have h1 : ∀ i, ∃ U, IsOpen U ∧ C ⊆ U ∧ ∀ᶠ j in atTop, i ∈ S → ¬ (retainedCell x.primary j ω h m i ∩ U).Nonempty := fun i => by
    by_cases hi : i ∈ S ∧ i < (mosaicRequests h).length
    · obtain ⟨U, a1, a2, a3⟩ := (P591.disjoint_upperLimit_iff _ C hC).1 (hd i hi.1 hi.2)
      exact ⟨U, a1, a2, a3.mono fun j hj _ => hj⟩
    · refine ⟨univ, isOpen_univ, subset_univ _, .of_forall fun j hs => ?_⟩
      rw [cell_none (List.getElem?_eq_none (not_lt.1 fun h' => hi ⟨hs, h'⟩))]
      simp
  choose U u1 u2 u3 using h1
  have o1 : IsOpen (⋂ i ∈ Finset.range (mosaicRequests h).length, U i) := isOpen_biInter_finset fun i _ => u1 i
  obtain ⟨ε, hε, h2⟩ := hC.exists_thickening_subset_open o1 (subset_iInter₂ fun i _ => u2 i)
  refine ⟨ε, hε, ?_⟩
  filter_upwards [(eventually_all_finite (finite_Iio (mosaicRequests h).length)).2 fun i _ => u3 i] with j hj i hi y hy hyt
  have hl : i < (mosaicRequests h).length := by
    by_contra hl
    rw [cell_none (List.getElem?_eq_none (not_lt.1 hl))] at hy
    exact hy
  exact hj i hl hi ⟨y, hy, mem_iInter₂.1 (h2 hyt) i (Finset.mem_range.2 hl)⟩

theorem near_out {ε : ℝ} {C : Set ST1.Sphere} {y z : ST1.Sphere} (hz : z ∉ Metric.thickening ε C) (h : dist y z < ε / 2) :
    y ∉ Metric.thickening (ε / 2) C := fun hy => by
  obtain ⟨c, hc, hd⟩ := Metric.mem_thickening_iff.1 hy
  exact hz (Metric.mem_thickening_iff.2 ⟨c, hc, by linarith [dist_triangle z y c, dist_comm z y]⟩)

section block
variable {c : FiniteChartCode} (T : Typical x (ω, m)) (hR : P1824.Real x c (ω, m)) (b : Fin c.blocks)
include T hR

/-- **The block covers K.** -/
theorem protects_of_apart {K : Set ℂ} (hK : IsCompact K) (hd : ∀ i < (mosaicRequests c.key.requests).length, i ∉ c.groups.getD b.val [] →
    Disjoint (pt '' K) (pieceAt x c.key.requests (ω, m) i)) : BlockProtects .marks x c b K (ω, m) := by
  let G := gaugeMap .marks (x.sphere ω).1
  let C : Set ST1.Sphere := G.symm '' (pt '' K)
  have hC : IsCompact C := (hK.image OnePoint.continuous_coe).image G.symm.continuous
  obtain ⟨ε, hε, h1⟩ := avoid (x := x) (ω := ω) (m := m) (h := c.key.requests) (S := {i | i ∉ c.groups.getD b.val []}) hC fun i hi hl => by
    have h2 := hd i hl hi
    rw [pieceAt_raw] at h2
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ h3
    exact disjoint_left.1 h2 hu ⟨_, h3, G.apply_symm_apply u⟩
  let O : Set ℂ := pt ⁻¹' (G.symm ⁻¹' Metric.thickening (ε / 2) C)
  have hO : IsOpen O := (Metric.isOpen_thickening.preimage G.symm.continuous).preimage OnePoint.continuous_coe
  have hKO : K ⊆ O := fun w hw => Metric.self_subset_thickening (half_pos hε) C ⟨pt w, ⟨w, hw, rfl⟩, rfl⟩
  have hin : ∀ {j} {y : ST1.FlagSphere (representative (x.primary.finite j ω).2.1.1.1).1.val},
      gaugePlacement .marks x ω j y ∈ pt '' O → x.primary.placement ω j y ∈ Metric.thickening (ε / 2) C := by
    rintro j y ⟨w, hw, he⟩
    have hw : G.symm (pt w) ∈ Metric.thickening (ε / 2) C := hw
    rw [he] at hw
    change G.symm (G (x.primary.placement ω j y)) ∈ _ at hw
    rwa [G.symm_apply_apply] at hw
  have hf := T.sample.fine.flags (ε / 2) (half_pos hε)
  refine ⟨⟨O, hO, hKO, ?_⟩, O, hO, hKO, ?_⟩
  · filter_upwards [h1, hf, T.covers c hR] with j g1 g2 g3 t
    rintro - ⟨_, ⟨y, ⟨p, rfl⟩, rfl⟩, hy⟩
    by_contra hn
    obtain ⟨i, hi, r, hr, -, k, hk⟩ := P1824.uncovered_corner g3 hn
    refine near_out (g1 i hi _ ?_) (g2 t p (triangleCorner k)) (hin hy)
    rw [cell_eq hr]
    exact mem_image_of_mem _ hk
  · filter_upwards [h1, hf] with j g1 g2 i p hp
    rintro ⟨_, ⟨y, hy, rfl⟩, hyO⟩
    by_contra hi
    obtain ⟨r, hr, rfl⟩ := P1159.piece_request hp
    obtain ⟨t, ⟨q, hq⟩, q', rfl⟩ := mem_iUnion₂.1 (union_subset (P538.cell_subset_star _) subset_rfl hy)
    refine near_out (g1 i hi _ ?_) (g2 t q' (triangleCorner q)) (hin hyO)
    rw [cell_eq hr]
    exact mem_image_of_mem _ hq

omit hR in
/-- The region of a block has the limit of its pieces. -/
theorem region_limit : (spatialUpperLimit fun j => x.primary.placement ω j '' blockRegion c b (x.primary.finite j ω) (x.primary.scale j) m) ⊆
    ⋃ i ∈ c.groups.getD b.val [], rawAt x c.key.requests ω m i := by
  intro u hu
  by_contra hn
  simp only [mem_iUnion, not_exists] at hn
  obtain ⟨ε, hε, h1⟩ := avoid (x := x) (ω := ω) (m := m) (h := c.key.requests) (S := {i | i ∈ c.groups.getD b.val []}) (isCompact_singleton (x := u))
    fun i hi _ => disjoint_singleton_left.2 (hn i hi)
  refine disjoint_left.1 ((P591.disjoint_upperLimit_iff _ {u} isCompact_singleton).2 ⟨Metric.thickening (ε / 2) {u}, Metric.isOpen_thickening,
    Metric.self_subset_thickening (half_pos hε) _, ?_⟩) rfl hu
  filter_upwards [h1, T.sample.fine.flags (ε / 2) (half_pos hε)] with j g1 g2
  rintro ⟨_, ⟨y, hy, rfl⟩, hyO⟩
  obtain ⟨i, hi, r, hr, t, ⟨q', rfl⟩, q, hq⟩ := P1824.region_near hy
  refine near_out (g1 i hi _ ?_) (g2 t q' q) hyO
  rw [cell_eq hr]
  exact mem_image_of_mem _ hq

/-- **The block stays in W.** -/
theorem inside_of_pieces {W : Set ℂ} (hW : IsOpen W) (hd : ∀ i ∈ c.groups.getD b.val [], pieceAt x c.key.requests (ω, m) i ⊆ pt '' W) :
    PlacesInside W (blockPlaces .marks x c b (ω, m)) := by
  let G := gaugeMap .marks (x.sphere ω).1
  have h1 : IsCompact ((pt '' W : Set ST1.Sphere)ᶜ) := (OnePoint.isOpenEmbedding_coe.isOpenMap W hW).isClosed_compl.isCompact
  have h2 : IsClosed (⋃ i ∈ c.groups.getD b.val [], pieceAt x c.key.requests (ω, m) i) :=
    (List.finite_toSet _).isClosed_biUnion fun i _ => limit_closed _
  obtain ⟨l, l1, l2⟩ := P591.exists_ballUnion h1 h2.isOpen_compl (compl_subset_compl.2 (iUnion₂_subset hd))
  refine ⟨l, l1, fun r hr => ?_⟩
  simp only [blockPlaces, decide_eq_false_iff_not]
  rintro ⟨y, hy, hyl⟩
  refine l2 hyl ?_
  rw [P591.gaugePlacement_image] at hy
  obtain ⟨u, hu, rfl⟩ := hy
  obtain ⟨N, hN⟩ := eventually_atTop.1 hR
  have hu' : u ∈ spatialUpperLimit fun j => x.primary.placement ω j '' blockRegion c b (x.primary.finite j ω) (x.primary.scale j) m := by
    refine mem_iInter.2 fun k => closure_mono (iUnion₂_subset fun j hj => ?_) (mem_iInter.1 hu (max k N))
    exact (image_mono (P1994.whole_region (hN j ((le_max_right _ _).trans hj)) hr)).trans
      (subset_iUnion₂ (s := fun j (_ : j ≥ k) => x.primary.placement ω j '' blockRegion c b (x.primary.finite j ω) (x.primary.scale j) m) j ((le_max_left _ _).trans hj))
  obtain ⟨i, hi, hui⟩ := mem_iUnion₂.1 (region_limit T b hu')
  exact mem_iUnion₂.2 ⟨i, hi, by rw [pieceAt_raw]; exact mem_image_of_mem _ hui⟩

end block

section chart
variable {c : FiniteChartCode}

/-- The pieces of a stable chart cover the sphere. -/
theorem raw_cover (hR : P1824.Real x c (ω, m)) (u : ST1.Sphere) : ∃ i < (mosaicRequests c.key.requests).length, u ∈ rawAt x c.key.requests ω m i := by
  let V : Ultrafilter ℕ := Ultrafilter.of atTop
  have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hR' : ∀ᶠ j in (V : Filter ℕ), c.Realized (x.primary.finite j ω) (x.primary.scale j) m := hV hR
  have h2 : ∀ᶠ j in (V : Filter ℕ), ∃ i ∈ Iio (mosaicRequests c.key.requests).length, u ∈ retainedCell x.primary j ω c.key.requests m i := by
    refine hR'.mono fun j hj => ?_
    obtain ⟨i, r, hr, hy⟩ := (P865.adm_of hj.1).cover ((x.primary.placement ω j).symm u)
    exact ⟨i, (List.getElem?_eq_some_iff.1 hr).1, by rw [cell_eq hr]; exact ⟨_, hy, Homeomorph.apply_symm_apply _ _⟩⟩
  obtain ⟨i, hi, h3⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_Iio _)).1 h2
  obtain ⟨u', hu', ht⟩ := P1824.limit_point (A := fun j => retainedCell x.primary j ω c.key.requests m i) (V := V) (J := id) hV (w := fun _ => u) h3
  exact ⟨i, hi, by rwa [tendsto_nhds_unique ht tendsto_const_nhds] at hu'⟩

theorem cover_at (hR : P1824.Real x c (ω, m)) (u : ST1.Sphere) :
    ∃ i < (mosaicRequests c.key.requests).length, u ∈ pieceAt x c.key.requests (ω, m) i := by
  obtain ⟨i, hi, h⟩ := raw_cover hR ((gaugeMap .marks (x.sphere ω).1).symm u)
  exact ⟨i, hi, by rw [pieceAt_raw]; exact ⟨_, h, Homeomorph.apply_symm_apply _ _⟩⟩

/-- The limit of cells which are not empty is not empty. -/
theorem raw_nonempty {h i : ℕ} (hn : ∀ᶠ j in atTop, (retainedCell x.primary j ω h m i).Nonempty) : (rawAt x h ω m i).Nonempty := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hn
  choose w hw using fun j => hN (max j N) (le_max_right _ _)
  have hJ : Tendsto (fun k => max k N) (Ultrafilter.of (atTop : Filter ℕ)) atTop :=
    (tendsto_atTop_mono (fun k => le_max_left k N) tendsto_id).mono_left (Ultrafilter.of_le _)
  obtain ⟨u, hu, -⟩ := P1824.limit_point (A := fun j => retainedCell x.primary j ω h m i) hJ (w := w) (.of_forall fun k => hw k)
  exact ⟨u, hu⟩

/-- Pieces outside of the block miss K. -/
theorem apart_of_near {b : Fin c.blocks} {K : Set ℂ} (hK : IsCompact K) (h : PiecesNear .marks x c b K (ω, m)) {i : ℕ}
    (hi : i ∉ c.groups.getD b.val []) : Disjoint (pt '' K) (pieceAt x c.key.requests (ω, m) i) := by
  obtain ⟨O, hO, hKO, h⟩ := h
  refine (P591.disjoint_upperLimit_iff _ _ (hK.image OnePoint.continuous_coe)).2 ⟨pt '' O, OnePoint.isOpenEmbedding_coe.isOpenMap O hO, image_mono hKO, ?_⟩
  filter_upwards [h] with j hj hn
  cases hp : (finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) c.key.requests m)[i]? with
  | none => rw [hp] at hn; simp at hn
  | some p =>
    rw [hp] at hn
    exact hi (hj i p hp (hn.mono (inter_subset_inter_left _ (image_mono subset_union_left))))

/-- A piece is its own part from 0 to 1. -/
theorem whole_part {x : PalmSample} {P : ℝ} {m : MosaicMarks} {p : MosaicPiece x} {q : MosaicRequests} (h : p.Valid P q m) : p.cell ⊆ p.part 0 1 := by
  have h := h.2.2.2
  have key : ∀ (r : MosaicRequest) (lo hi : ℕ), p.request = r → lo = 0 → hi = p.events.length →
      ({ p with request := r, before := p.eventBefore lo, events := (p.events.drop lo).take (hi - lo) } : MosaicPiece x) = p := by
    rintro _ _ _ rfl rfl rfl
    obtain ⟨q, i, j, z, w, l, s, e⟩ := p
    simp [MosaicPiece.eventBefore]
  cases hr : p.request with
  | sweep a t u =>
    unfold MosaicPiece.part
    rw [hr]
    refine (congrArg MosaicPiece.cell (key _ _ _ hr ?_ ?_)).symm.subset <;> simp
  | chunk =>
    unfold MosaicPiece.part MosaicPiece.cell
    rw [hr] at h ⊢
    have h : p.outerStart ≤ p.outerStop := h.2.2.2.2.2.2.2.1.le
    simp only [Rat.cast_zero, zero_mul, Nat.floor_zero, Rat.cast_one, one_mul, Nat.floor_natCast, add_zero]
    rw [Nat.add_sub_cancel' h]
  | face =>
    unfold MosaicPiece.part MosaicPiece.cell
    rw [hr]
    simp
  | central =>
    unfold MosaicPiece.part MosaicPiece.cell
    rw [hr] at h ⊢
    have h : p.outerStart ≤ p.outerStop := h.2.2.2.2.2.2.1.le
    simp only [Rat.cast_zero, zero_mul, Nat.floor_zero, Rat.cast_one, one_mul, Nat.floor_natCast, add_zero]
    rw [Nat.add_sub_cancel' h]
  | _ => unfold MosaicPiece.part; rw [hr]

/-- The pieces of a good block lie in W. -/
theorem pieces_inside (hR : P1824.Real x c (ω, m)) {b : Fin c.blocks} {W : Set ℂ} (h : PlacesInside W (blockPlaces .marks x c b (ω, m))) {i : ℕ}
    (hi : i ∈ c.groups.getD b.val []) : pieceAt x c.key.requests (ω, m) i ⊆ pt '' W := by
  obtain ⟨l, l1, l2⟩ := h
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hi
  let r := Encodable.encode (Sum.inr (k, 0, 1) : RefineCode)
  have er : refineCode r = .inr (k, 0, 1) := by unfold refineCode; rw [Encodable.encodek]; rfl
  have hl := l2 r (by unfold wholePart; rw [er]; exact ⟨rfl, rfl⟩)
  simp only [blockPlaces, decide_eq_false_iff_not] at hl
  intro y hy
  by_contra hn
  refine hl ⟨y, ?_, l1 hn⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hR
  refine mem_iInter.2 fun n => closure_mono (iUnion₂_subset fun j hj => ?_) (mem_iInter.1 hy (max n N))
  refine Subset.trans (image_mono ?_) (subset_iUnion₂ (s := fun j (_ : j ≥ n) => gaugePlacement .marks x ω j ''
    refinedCell c b (x.primary.finite j ω) (x.primary.scale j) m (refineCode r)) j ((le_max_left _ _).trans hj))
  have hv := (hN j ((le_max_right _ _).trans hj)).1.2.1
  rw [er]
  dsimp only [refinedCell, blockPiece]
  rw [hk]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  cases hp : (finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) c.key.requests m)[i]? with
  | none => simp
  | some p => exact whole_part (hv p (List.mem_of_getElem? hp))

end chart
end CriticalFK.P2071
#print axioms CriticalFK.P2071.protects_of_apart
#print axioms CriticalFK.P2071.inside_of_pieces
#print axioms CriticalFK.P2071.pieces_inside

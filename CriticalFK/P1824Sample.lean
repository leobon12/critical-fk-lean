import CriticalFK.P1824Defs
import CriticalFK.P1822Kids
import CriticalFK.P1587Outside
import CriticalFK.P1621Pairs

/-! P1824: what is used of one sample, for surfaces of both kinds. Near an interior point of the limit cell of a positive node
all flags lie in the finite cell (`Sample.inner`, from the barrier of P1587). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1824
open I01 P1587 P1822
open ST3 (Occurrence occurrenceLoop)

variable {Ω : Type} [MeasurableSpace Ω]

/-- What is used of one sample. -/
structure Sample (x : RawSurfaceData Ω) (ω : Ω) : Prop where
  fine : Fine x.primary ω
  tree : P1159.TreeGood (x.primary.limit ω).tree
  kid : ∀ a, ∃ n w, (x.primary.limit ω).tree (P873.child a n) = .inr w ∧ w.2.1 = true
  small : ∀ ε > 0, ∃ K, ∀ e : S12.Address, K ≤ Encodable.encode e → ∀ᶠ j in atTop,
    ∀ y ∈ finitePrimaryCell x.primary ω j e, ∀ y' ∈ finitePrimaryCell x.primary ω j e, dist y y' < ε
  inner : ∀ e, Node (x.primary.limit ω).tree e → ∀ z ∈ interior (limitCell x ω e), ∃ ε > 0, ∀ᶠ j in atTop,
    ∀ t p, dist (x.primary.placement ω j (ST1.flagInclusion _ t p)) z < ε → ∀ c, finiteCaller (x.primary.finite j ω) e = some c →
      range (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val t) ⊆ c.disk.cell

/-- Late cells of the limit tree are small. -/
def Mesh (x : RawSurfaceData Ω) (ω : Ω) : Prop := S12.UniformCellMeshExact ((primaryExperiment x.primary).cell ω)
  ((primaryExperiment x.primary).remaining ω)

theorem mesh_ae {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) : (∀ᵐ ω ∂x.primary.law, Mesh x ω) ∧
    PrimaryCellComparison x.primary ∧ PrimaryRequests x.primary ∧ ∀ᵐ ω ∂x.primary.law, x.SpatialComparison ω := by
  cases κ with
  | free =>
    have h := hx.1.1.1
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, hx.1.2.2.2.2.2⟩
  | unit n =>
    have h := hx.1
    exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.1⟩

theorem sphere_marked {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) {P : S09.SphereMarked → Prop}
    (h : ∀ᵐ y ∂S09.sphereMarkedLaw, P y) : ∀ᵐ ω ∂x.primary.law, P (x.sphere ω) := by
  cases κ with
  | free => exact P1673.ae_sphere hx h
  | unit n => exact ae_of_ae_map hx.2.2.1.aemeasurable (hx.2.2.2.2.2.1.ae_le (ae_restrict_of_ae h))

/-- The finite cells of late nodes are small from some size on. -/
theorem small_of {x : RawSurfaceData Ω} {ω : Ω} (H : Fine x.primary ω) (hm : Mesh x ω)
    (hc : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell x.primary ω j a,
      ∃ w ∈ (x.primary.limit ω).cell a, dist z w < ε) : ∀ ε > 0, ∃ K, ∀ e : S12.Address, K ≤ Encodable.encode e →
    ∀ᶠ j in atTop, ∀ y ∈ finitePrimaryCell x.primary ω j e, ∀ y' ∈ finitePrimaryCell x.primary ω j e, dist y y' < ε := by
  intro ε hε
  obtain ⟨A, hA⟩ := hm (ε/4) (by positivity)
  obtain ⟨n, hn⟩ := (A.finite_toSet.image (Encodable.encode (α := S12.Address))).bddAbove
  refine ⟨n+1, fun e he => ?_⟩
  have hnA : e ∉ A := fun h => by have := hn (mem_image_of_mem _ h); omega
  filter_upwards [hc e (ε/4) (by positivity)] with j hj y hy y' hy'
  obtain ⟨u, hu, h1⟩ := hj y hy
  obtain ⟨u', hu', h2⟩ := hj y' hy'
  have h3 := hA e ⟨hnA, P1160.present_all H.good e⟩ u hu u' hu'
  have := dist_triangle4 y u u' y'
  rw [dist_comm u' y'] at this
  linarith

/-- The core of a node is filled by the finite cells along all sizes. -/
theorem fill_of {x : RawSurfaceData Ω} {ω : Ω} (H : Fine x.primary ω) (hs : ∀ ε > 0, ∃ K, ∀ e : S12.Address, K ≤ Encodable.encode e →
      ∀ y ∈ (x.primary.limit ω).cell e, ∀ y' ∈ (x.primary.limit ω).cell e, dist y y' < ε)
    (hc : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell x.primary ω j a,
      ∃ w ∈ (x.primary.limit ω).cell a, dist z w < ε) : ∀ a, ∀ z ∈ rawCore (surfaceInput x ω) a, ∀ ε > 0,
    ∀ᶠ j in atTop, ∃ w ∈ finitePrimaryCell x.primary ω j a, dist z w < ε := by
  intro a z hz ε hε
  obtain ⟨K, hK⟩ := hs (ε/4) (by positivity)
  have hfin : {e : S12.Address | Encodable.encode (P598.below' a e) < K}.Finite :=
    ((finite_lt_nat K).preimage Encodable.encode_injective.injOn).preimage (below_injective a).injOn
  obtain ⟨n, hn⟩ := (hfin.image (Encodable.encode (α := S12.Address))).bddAbove
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz (n+1)) (ε/4) (by positivity)
  obtain ⟨e, ⟨he, -⟩, hwe⟩ := mem_iUnion₂.1 hw
  rw [placed_closure] at hwe
  obtain ⟨y, hy, hwy⟩ := Metric.mem_closure_iff.1 hwe (ε/4) (by positivity)
  have hKe : K ≤ Encodable.encode (P598.below' a e) := by
    by_contra h
    have := hn (mem_image_of_mem _ (show e ∈ {e : S12.Address | _} from not_le.1 h))
    omega
  filter_upwards [hc (P598.below' a e) (ε/4) (by positivity), H.full (P598.below' a e)] with j hj1 ⟨d, hd, _⟩
  obtain ⟨q, hq⟩ := P1374.cell_nonempty d.disk
  have hq' : x.primary.placement ω j q ∈ finitePrimaryCell x.primary ω j (P598.below' a e) := by
    unfold finitePrimaryCell; rw [hd]; exact mem_image_of_mem _ hq
  obtain ⟨u, hu, hqu⟩ := hj1 _ hq'
  refine ⟨_, cell_below _ _ _ _ _ hq', ?_⟩
  have h1 := hK _ hKe y hy u hu
  have := dist_triangle4 z w y u
  have := dist_triangle z u (x.primary.placement ω j q)
  rw [dist_comm u] at this
  linarith

/-- Near an interior point of the limit cell all flags lie in the cell. -/
theorem inner_of {x : RawSurfaceData Ω} {ω : Ω} {e : S12.Address} (h1 : limitCell x ω e ⊆ rawCore (surfaceInput x ω) e)
    (h2 : Disjoint (interior (rawCore (surfaceInput x ω) e))
      (spatialUpperLimit fun j => x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) e)) :
    ∀ z ∈ interior (limitCell x ω e), ∃ ε > 0, ∀ᶠ j in atTop,
    ∀ t p, dist (x.primary.placement ω j (ST1.flagInclusion _ t p)) z < ε → ∀ c, finiteCaller (x.primary.finite j ω) e = some c →
      range (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val t) ⊆ c.disk.cell := by
  intro z hz
  have h3 := disjoint_left.1 h2 (interior_mono h1 hz)
  obtain ⟨k, hk⟩ := not_forall.1 (fun h => h3 (mem_iInter.2 h))
  rw [Metric.mem_closure_iff] at hk
  push Not at hk
  obtain ⟨ε, hε, hk⟩ := hk
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop k] with j hj t p hd c hc
  by_contra hn
  refine absurd (hk _ (mem_iUnion₂.2 ⟨j, hj, mem_image_of_mem _ (mem_iUnion₂.2 ⟨t, ⟨c, hc, hn⟩, p, rfl⟩)⟩)) (not_le.2 ?_)
  rwa [dist_comm]

/-- **Almost every sample is good**, for both kinds. -/
theorem sample_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1)
    (h9 : CriticalFK.S08.P5_9) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, Sample x ω := by
  have hk := P1621.kind_of_surface hx
  obtain ⟨m1, m2, m3, m4⟩ := mesh_ae hx
  have m5 : ExplorationMesh x.primary := (P1159.labels_ring hx).2.2
  filter_upwards [P1692.base_ae hk h1 h3, m1, m2, m3, m4, m5, hk.basic.2.2.2.2.2.2, positive_kid h1 h3 hk,
    P1159.good_ae (P1159.FreeTree_of h1 h3) (P1159.UnitTree_of h1 h3) hx,
    sphere_marked hx (P192.marked_of_sample (P192.goodSphere_ae hC h9)), sphere_marked hx P192.marked_is_loop] with
    ω hb hm hc hr hsp he hw hkid ht hg hmk
  have H : Fine x.primary ω := ⟨hb.1, hb.2, fun ε hε => hc.2 ε hε, he.1, he.2.1, hr⟩
  refine ⟨H, ht, hkid, small_of H hm hc.1, fun e hn => ?_⟩
  obtain ⟨hn1, hn2, v, hv, hv'⟩ := hn
  refine inner_of (H.limit_subset hc.1 e) (outside_at H (fun j => (P659.weight_support (hw j)).1) (fill_of H (fun ε hε => ?_) hc.1)
    H.base.node hsp hg.1 hmk hn1 hn2 hv hv')
  obtain ⟨A, hA⟩ := hm ε hε
  obtain ⟨n, hn⟩ := (A.finite_toSet.image (Encodable.encode (α := S12.Address))).bddAbove
  refine ⟨n+1, fun e he => ?_⟩
  have hnA : e ∉ A := fun h => by have := hn (mem_image_of_mem _ h); omega
  exact hA e ⟨hnA, P1160.present_all H.good e⟩

end CriticalFK.P1824
#print axioms CriticalFK.P1824.sample_ae

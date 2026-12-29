import CriticalFK.P1848Jump
import CriticalFK.P1848Lists
import CriticalFK.P1691
import CriticalFK.P1824Sample

/-! P1848: `P1823.Gap7`, the limits of an active edge before a jump and of a part of a ring. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1848
open I01 P1153 P701 P1621 P1823 P1374
open P560 (LabelFine labelAt Present Inherits)
open P1697 (Rooted)

variable {Ω : Type} [MeasurableSpace Ω]

/-- Almost every sample is good, for both kinds of surfaces. -/
theorem sam_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, Sam x ω := by
  have hk := kind_of_surface hx
  obtain ⟨-, m2, m3, -⟩ := P1824.mesh_ae hx
  have m5 : ExplorationMesh x.primary := (P1159.labels_ring hx).2.2
  obtain ⟨D, -, hD, aD⟩ := P1691.Gap2_of h1 h3 Ω x.primary hk
  have X : P964.Ext x.primary := by
    rcases hk with hp | ⟨n, hp⟩
    exacts [P964.ext_raw h1 h3 hp, P964.ext_exact h1 h3 hp]
  filter_upwards [P1692.base_ae hk h1 h3, m2, m3, m5, P1822.positive_kid h1 h3 hk, P1159.good_ae (P1159.FreeTree_of h1 h3) (P1159.UnitTree_of h1 h3) hx,
    aD, P964.base_ae X, X.conv, P964.keyed_ae h1 h3 X] with ω hb hc hr he hkid ht hl a1 a2 a3
  exact ⟨⟨hb.1, hb.2, fun ε hε => hc.2 ε hε, he.1, he.2.1, hr⟩, ⟨a1, a2, a3⟩, ht, (hD _ hl).labels, hkid⟩

/-- A target edge converges to the germ at the end of the disk where it is the target. -/
theorem rest_germ {x : RawSurfaceData Ω} {ω : Ω} (S : Sam x ω) (hL : LoopsFit x ω) {b d : S12.Address} {n : ℕ}
    (hb : Rooted x.primary ω b b) (hd : IsRest (treeView x ω).2 b n d) :
    ∃ w, germ (treeView x ω) d (lifeAt (treeView x ω).2 d) = {w} ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ listEdge (x.primary.finite j ω) b n, dist (gaugePlacement .marks x ω j y) w < ε := by
  have H := S.fine
  obtain ⟨⟨l, rfl⟩, h1, h2, h3⟩ := hd
  have hst := edge_stays S.typ hb (rooted_route S.typ H.full hb l h1) h2 h3
  obtain ⟨v, hv⟩ := P1160.present_all H.good (b ++ l)
  have hG := P1160.node_good H.good hv
  have hlife : lifeAt (treeView x ω).2 (b ++ l) = ((life v).toNNReal : ℝ) := by
    change ((x.primary.limit ω).tree (b ++ l)).elim _ _ = _; rw [hv]; rfl
  rw [hlife]
  refine germ_point S hL hv (ENNReal.toNNReal_pos hG.life_pos.ne' hG.life_top) le_rfl (A := fun j => listEdge (x.primary.finite j ω) b n)
    (hst.mono fun j hj => hj.1) fun ε hε => ?_
  obtain ⟨-, t, ht, htl, hend⟩ := H.stop (b ++ l) ε hε v hv
  refine ⟨t, (ENNReal.ofReal_lt_iff_lt_toReal ht.le hG.life_top).1 htl, fun σ h4 h5 h6 K hK => ?_⟩
  filter_upwards [hst, hend, (at_tendsto H.base hv hK).eventually_const_lt h4, (T_atTop H.base.scale).eventually_gt_atTop 0,
    H.full (b ++ l)] with j ⟨_, k1⟩ k2 k3 k4 ⟨c, hc, _⟩ e he y hy y' hy'
  obtain ⟨z, z1, z2, z3, -⟩ := P1479.state_before hc he
  exact k2 (K j) z ((lt_div_iff₀ k4).1 k3).le z1 _ (mem_image_of_mem _ (k1 _ z z1 hy)) _ (mem_image_of_mem _ ((event_cells z3 z2).1 hy'))

theorem mem_upper {A : ℕ → Set ST1.Sphere} {w : ST1.Sphere} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ y ∈ A j, dist y w < ε) :
    w ∈ spatialUpperLimit A := by
  refine mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨j, ⟨y, hy, hd⟩, hj⟩ := ((h ε hε).and (eventually_ge_atTop k)).exists
  exact ⟨y, mem_iUnion₂.2 ⟨j, hj, hy⟩, by rwa [dist_comm]⟩

theorem of_upper {A : ℕ → Set ST1.Sphere} {U : Set ST1.Sphere} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ A j, ∃ w ∈ U, dist y w < ε) :
    spatialUpperLimit A ⊆ closure U := by
  intro z hz
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := eventually_atTop.1 (h (ε / 2) (half_pos hε))
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz k) (ε / 2) (half_pos hε)
  obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
  obtain ⟨w, hw, h1⟩ := hk j hj y hy
  exact ⟨w, hw, by linarith [dist_triangle z y w]⟩

/-- **Kind 4**: a part of a ring. -/
theorem arc_limit {x : RawSurfaceData Ω} {ω : Ω} (S : Sam x ω) (hL : LoopsFit x ω) {A : Parts x.primary ω} {b : S12.Address} {α β : ℝ}
    (hF : FollowsArc x.primary ω A b α β) :
    spatialUpperLimit (fun j => gaugePlacement .marks x ω j '' A j) = closure (arcRaw (treeView x ω) b α β) := by
  obtain ⟨h0, h1, h2⟩ := hF
  have hb := rooted_fresh S.typ S.fine.full h0
  refine Subset.antisymm (of_upper fun ε hε => ?_) (closure_minimal ?_ (P591.upperLimit_closed _))
  · obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous (gaugeMap .marks (x.sphere ω).1).continuous) (ε / 2) (half_pos hε)
    obtain ⟨F, f1, f2⟩ := h2 δ hδ
    have key : ∀ᶠ j in atTop, ∀ n ∈ F, ∃ w ∈ arcRaw (treeView x ω) b α β, ∀ y ∈ listEdge (x.primary.finite j ω) b n,
        dist (gaugePlacement .marks x ω j y) w < ε / 2 := by
      refine (eventually_all_finset _).2 fun n hn => ?_
      obtain ⟨d, hd⟩ := rest_exists S.labels (all_present S.typ hb n)
      obtain ⟨w, w1, w2⟩ := rest_germ S hL hb hd
      refine (w2 (ε / 2) (half_pos hε)).mono fun j hj => ⟨w, ?_, hj⟩
      exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨f1 n hn, mem_iUnion.2 ⟨d, mem_iUnion.2 ⟨hd, w1 ▸ mem_singleton w⟩⟩⟩⟩
    filter_upwards [f2, key] with j j1 j2
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, hn, y', hy', hd⟩ := j1 y hy
    obtain ⟨w, hw, h3⟩ := j2 n hn
    have h4 : dist (gaugePlacement .marks x ω j y) (gaugePlacement .marks x ω j y') < ε / 2 := hg hd
    exact ⟨w, hw, by linarith [dist_triangle (gaugePlacement .marks x ω j y) (gaugePlacement .marks x ω j y') w, h3 y' hy']⟩
  · intro z hz
    obtain ⟨n, hz⟩ := mem_iUnion.1 hz
    obtain ⟨hn, hz⟩ := mem_iUnion.1 hz
    obtain ⟨d, hz⟩ := mem_iUnion.1 hz
    obtain ⟨hd, hz⟩ := mem_iUnion.1 hz
    obtain ⟨w, w1, w2⟩ := rest_germ S hL hb hd
    rw [w1, mem_singleton_iff] at hz
    subst hz
    refine mem_upper fun ε hε => ?_
    filter_upwards [h1 n hn.1 hn.2, w2 ε hε] with j ⟨y, y1, y2⟩ h3
    exact ⟨_, mem_image_of_mem _ y2, h3 y y1⟩

/-- **`P1823.Gap7`.** -/
theorem Gap7_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1823.Gap7 := by
  intro κ Ω _ x hx
  filter_upwards [sam_ae h1 h3 hx] with ω S hL A q hq hF
  rcases hq with hq | hq
  · simp only [Follows, shapeSet, hq, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ite_false, ite_true] at hF ⊢
    obtain ⟨w, w1, w2, w3⟩ := point_edge S hL hF
    rw [w1]
    refine Subset.antisymm ?_ (singleton_subset_iff.2 (mem_upper fun ε hε => ?_))
    · refine (of_upper (U := {w}) fun ε hε => ?_).trans closure_singleton.subset
      filter_upwards [w3 ε hε] with j hj
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨w, rfl, hj y hy⟩
    · filter_upwards [w2, w3 ε hε] with j ⟨y, hy⟩ hj
      exact ⟨_, mem_image_of_mem _ hy, hj y hy⟩
  · simp only [Follows, shapeSet, hq, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ite_false, ite_true] at hF ⊢
    exact arc_limit S hL hF

end CriticalFK.P1848
#print axioms CriticalFK.P1848.Gap7_of
#check (CriticalFK.P1848.Gap7_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P1823.Gap7)

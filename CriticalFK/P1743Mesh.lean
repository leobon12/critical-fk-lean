import CriticalFK.P502Interpolation
import CriticalFK.P502Reader
import CriticalFK.P546Clauses

/-! P1743, first half of `P546.Gap1`: small flags of the uniformized maps give small drawn edges near every
compact of the prototype chart. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1743
open I01 S17 P502

/-- One edge consists of two flag sides with the common midpoint. -/
theorem liftEdge_near {k : ℕ} (c : ST1.F (ST4.size k)) {φ : ST1.FlagSphere (ST1.representative c).1.val → ST1.Sphere}
    {m : ℝ} (h : FlagMeshAt (ST1.representative c).1 φ m) (d : DartCode) (t : ℝ) :
    dist (φ (liftEdge c d t)) (φ (liftEdge c d (1 / 2))) ≤ m := by
  have hhalf : liftEdge c d (1 / 2) = ST1.flagInclusion (ST1.representative c).1.val (dartOf k d, false)
      (ST1.triangleCorner 1) := by
    simp [liftEdge]
  have hside : liftEdge c d (1 / 2) = ST1.flagInclusion (ST1.representative c).1.val
      (ST1.across (ST1.representative c).1.val 0 (dartOf k d, false)) (ST1.triangleCorner 1) := by
    rw [hhalf]
    exact (P368.side _ 0 _ _ (by simp [ST1.barycentric, ST1.triangleCorner])).symm
  by_cases ht : t ≤ 1 / 2
  · rw [hhalf]
    refine h (dartOf k d, false) _ ⟨edgeTriangle (2 * t), ?_⟩ _ ⟨_, rfl⟩
    simp only [liftEdge, ite_eq_left ht]
  · rw [hside]
    refine h (ST1.across (ST1.representative c).1.val 0 (dartOf k d, false)) _ ⟨edgeTriangle (2 - 2 * t), ?_⟩ _ ⟨_, rfl⟩
    simp only [liftEdge, ite_eq_right ht]

/-- A walk with one edge runs inside this edge. -/
theorem liftWalk_one {k : ℕ} (x : FiniteSample k) {w : WalkCode} (hw : w.Valid x) (h1 : w.steps.length = 1) (t : ℝ) :
    ∃ s, liftWalk x.1.1 w t = liftEdge x.1.1 (w.at 0) s := by
  have he : w.steps.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; intro h; simp [h] at h1
  by_cases h0 : t ≤ 0
  · exact ⟨0, by simp [liftWalk, he, h0]⟩
  by_cases h2 : 1 ≤ t
  · refine ⟨1, ?_⟩
    have := hw.2.2.2 0 (by omega)
    rw [liftEdge_one]
    simp only [liftWalk, he, h0, h2, h1, ite_true, ite_false, Bool.false_eq_true]
    exact congrArg (ST1.vertexPoint (ST1.representative x.1.1).1.val) this.symm
  · refine ⟨t, ?_⟩
    have hf : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.2 (not_le.1 h2)
    simp [liftWalk, he, h0, h2, h1, hf]

theorem walkPoint_near {k : ℕ} (x : FiniteSample k) {m : ℝ}
    (h : FlagMeshAt (ST1.representative x.1.1).1 (ST4.uniformization (ST1.representative x.1.1).1 x.1.2) m)
    {w : WalkCode} (hw : w.Valid x) (h1 : w.steps.length = 1) (s t : ℝ) :
    dist (walkPoint x w s) (walkPoint x w t) ≤ 2 * m := by
  obtain ⟨a, ha⟩ := liftWalk_one x hw h1 s
  obtain ⟨b, hb⟩ := liftWalk_one x hw h1 t
  rw [walkPoint_eq, walkPoint_eq, ha, hb]
  have h2 := liftEdge_near x.1.1 h (w.at 0) a
  have h3 := liftEdge_near x.1.1 h (w.at 0) b
  exact (dist_triangle_right _ _ _).trans (by linarith)

/-- The flags of the uniformized maps become small (as in `P520.cost_eventually`, at every offset). -/
theorem flag_mesh {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ω : Ω} {i : ℤ}
    (h : x.NormalizedComparison i ω) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ j in atTop, FlagMeshAt (ST1.representative (x.finite i j ω).2.1.1.1).1
      (ST4.uniformization (ST1.representative (x.finite i j ω).2.1.1.1).1 (x.finite i j ω).2.1.1.2) m := by
  obtain ⟨H, -, hmesh, -, -, -, hunif⟩ := h
  have hm3 : 0 < m / 3 := by positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous
    (S16.prescribedNormalization (x.limit ω).1.2).continuous) (m / 3) hm3
  filter_upwards [hmesh δ hδ, Metric.tendstoUniformly_iff.1 hunif (m / 3) hm3] with j h1 h2
  have hnear : ∀ y, dist (S16.prescribedNormalization (x.limit ω).1.2 (H j y))
      (ST4.uniformization (ST1.representative (x.finite i j ω).2.1.1.1).1 (x.finite i j ω).2.1.1.2 y) < m / 3 := by
    intro y
    have h3 := h2 (H j y)
    rw [Homeomorph.symm_apply_apply] at h3
    exact h3
  rintro t _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
  have h4 := hcont (h1 t p p')
  have h5 := hnear (ST1.flagInclusion _ t p)
  have h6 := hnear (ST1.flagInclusion _ t p')
  rw [dist_comm] at h5
  have h7 := (dist_triangle4 _ _ _ _).trans_lt (add_lt_add (add_lt_add h5 h4) h6)
  exact h7.le.trans (by linarith)

/-- Near a compact of the chart, points which are close on the sphere are close in the plane. -/
theorem plane_near (q : WalkChart) {K : Set q.1} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ K, ∀ y : q.1, dist (P502.chartEmbedding q z) (P502.chartEmbedding q y) < δ → dist z y < ε := by
  have hg : ∀ a ∈ P502.chartEmbedding q '' K, ContinuousAt ST1.sphereValue a := by
    rintro _ ⟨z, -, rfl⟩
    exact OnePoint.continuousAt_coe.2 continuousAt_id
  have h := (hK.image (P502.chartEmbedding_open q).continuous).uniformContinuousAt_of_continuousAt
    ST1.sphereValue hg (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_uniformity_dist.1 h
  exact ⟨δ, hδ, fun z hz y hy => hs hy ⟨z, hz, rfl⟩⟩

theorem draw_point {k : ℕ} {x : FiniteSample k} {w : WalkCode} {q : WalkChart} (h : walkAvailable x w q)
    (t : unitInterval) : P502.chartEmbedding q (walkDraw x w q t) = walkPoint x w t := by
  rw [P502.walkDraw_embedded, dite_eq_left h.2]

theorem local_mesh {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ω : Ω} {ξ : ℝ} {i : ℤ}
    (hE : OrderedWalkLaws (x.passage ξ i)) (h : x.NormalizedComparison i ω) :
    LocalEdgeMesh (x.passage ξ i) ω := by
  intro K hK ε hε
  obtain ⟨δ, hδ, hs⟩ := plane_near prototypeChart hK (half_pos hε)
  filter_upwards [flag_mesh h (show 0 < δ / 3 by positivity)] with j hj w hw a ha
  obtain ⟨-, -, hp, -⟩ := hE.1 ω j w hw
  obtain ⟨hv, hl, -⟩ := hp a (a + 1) (Nat.le_succ a) ha
  have hv' : walkAvailable (x.finite i j ω).2.1 (w.part a (a + 1)) prototypeChart := hv
  have hl' : (w.part a (a + 1)).steps.length = 1 := hl.trans (by omega)
  have hd : ∀ s t : unitInterval, dist
      (P502.chartEmbedding prototypeChart (walkDraw (x.finite i j ω).2.1 (w.part a (a + 1)) prototypeChart s))
      (P502.chartEmbedding prototypeChart (walkDraw (x.finite i j ω).2.1 (w.part a (a + 1)) prototypeChart t)) < δ := by
    intro s t
    rw [draw_point hv', draw_point hv']
    exact (walkPoint_near _ hj hv'.1 hl' s t).trans_lt (by linarith)
  rintro ⟨_, ⟨r, rfl⟩, hr⟩ s t
  have h1 := hs _ hr _ (hd r s)
  have h2 := hs _ hr _ (hd r t)
  exact ((dist_triangle_left _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves _))).le

end CriticalFK.P1743

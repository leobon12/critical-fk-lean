import CriticalFK.P579PlanDefs
import CriticalFK.P589Passage
import CriticalFK.P502Final
import CriticalFK.P514Marginals
import CriticalFK.P363Measurable
import CriticalFK.P526Upper
import CriticalFK.P520Walk

/-! P1493, one finite map: a primal walk in the plane without 0 and 1 which joins two disjoint ports in
a region gives an open port in the sense of `P579.Port`; this event contains a measurable one. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1493
open I01 P579

section Edges
variable {k : ℕ} (x : FiniteSample k)

abbrev place : ST1.FlagSphere (ST1.representative x.1.1).1.val → ST1.Sphere :=
  ST4.uniformization (ST1.representative x.1.1).1 x.1.2

theorem edgePoint_eq (d : DartCode) (t : ℝ) : edgePoint x d t = place x (P502.liftEdge x.1.1 d t) := by
  simp only [edgePoint, P502.liftEdge]

theorem edgePoint_continuous (d : DartCode) : Continuous (edgePoint x d) := by
  rw [show edgePoint x d = place x ∘ P502.liftEdge x.1.1 d from funext (edgePoint_eq x d)]
  exact (ST4.uniformization _ _).continuous.comp (P502.liftEdge_continuous _ _)

/-- The flag behind the middle of an edge is glued to the flag at the origin of the reversed dart. -/
theorem second_half (d : DartCode) (p : ST1.Triangle) (hp : ST1.barycentric p 2 = 0) :
    ST1.flagInclusion (ST1.representative x.1.1).1.val
        (ST1.across (ST1.representative x.1.1).1.val 0 (dartOf k d, false)) p =
      ST1.flagInclusion (ST1.representative x.1.1).1.val (ST1.edgeFlip _ (dartOf k d), false) p := by
  have h := P368.side (ST1.representative x.1.1).1.val 2 (ST1.edgeFlip _ (dartOf k d), false) p hp
  rw [← h]
  simp [ST1.across]

theorem edgePoint_mem (d : DartCode) (t : ℝ) :
    edgePoint x d t ∈ place x '' edgeSet (ST1.representative x.1.1) (dartOf k d) := by
  rw [edgePoint_eq]
  refine mem_image_of_mem _ ?_
  unfold P502.liftEdge
  dsimp only
  split_ifs
  · exact .inl ⟨_, P520.bary_two _, rfl⟩
  · rw [second_half x d _ (P520.bary_two _)]
    exact .inr ⟨_, P520.bary_two _, rfl⟩

theorem mem_edgePoint (d : DartCode) {y : ST1.Sphere}
    (hy : y ∈ place x '' edgeSet (ST1.representative x.1.1) (dartOf k d)) :
    ∃ t ∈ Icc (0:ℝ) 1, y = edgePoint x d t := by
  have hp1 : ∀ p : ST1.Triangle, ST1.barycentric p 2 = 0 →
      0 ≤ p.1.1 ∧ p.1.1 ≤ 1 ∧ edgeTriangle p.1.1 = p := by
    intro p hp
    have h2 : p.1.2 = 0 := by simpa [ST1.barycentric] using hp
    obtain ⟨h0, -, h1⟩ := p.2
    have h1' : p.1.1 ≤ 1 := by rw [h2] at h1; linarith
    refine ⟨h0, h1', Subtype.ext (Prod.ext ?_ h2.symm)⟩
    simp [edgeTriangle, h0, h1']
  obtain ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩ := hy
  · obtain ⟨h0, h1, he⟩ := hp1 p hp
    refine ⟨p.1.1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [edgePoint_eq]
    unfold P502.liftEdge
    dsimp only
    rw [ite_eq_left (by linarith), show 2 * (p.1.1 / 2) = p.1.1 by ring, he]
  · obtain ⟨h0, h1, he⟩ := hp1 p hp
    refine ⟨1 - p.1.1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [edgePoint_eq, ← second_half x d p hp]
    unfold P502.liftEdge
    dsimp only
    split_ifs with h
    · have h3 : p.1.1 = 1 := by linarith
      have h4 : p = ST1.triangleCorner 1 := by rw [← he, h3]; simp
      rw [P368.side _ 0 _ _ (by rw [h4]; simp [ST1.barycentric, ST1.triangleCorner]), h3]
      rw [show (2:ℝ) * (1 - 1 / 2) = 1 by norm_num, h4]
      simp
    · rw [show 2 - 2 * (1 - p.1.1 / 2) = p.1.1 by ring, he]

variable {x} {w : WalkCode}

/-- Inside the i-th step a walk runs over the i-th edge. -/
theorem walk_step {i : ℕ} (hi : i < w.steps.length) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    walkPoint x w ((i + t) / w.steps.length) = edgePoint x (w.at i) t := by
  have hL : (0:ℝ) < w.steps.length := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have he : w.steps.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; rintro h; simp [h] at hi
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hi1 : (i:ℝ) + 1 ≤ w.steps.length := by exact_mod_cast hi
  unfold walkPoint
  simp only [he, Bool.false_eq_true, ite_false]
  split_ifs with h1 h2
  · have h3 : (i:ℝ) + t ≤ 0 := by
      by_contra hc
      exact absurd h1 (not_le.2 (div_pos (not_le.1 hc) hL))
    have h4 : (i:ℝ) = 0 := by linarith [ht.1]
    have h5 : t = 0 := by linarith [ht.1]
    rw [h5, show i = 0 by exact_mod_cast h4]
  · rw [one_le_div hL] at h2
    linarith [ht.2]
  · rw [div_mul_cancel₀ _ hL.ne']
    have hf : ⌊(i:ℝ) + t⌋₊ = i :=
      (Nat.floor_eq_iff (by linarith [ht.1])).2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hf, add_sub_cancel_left]

/-- The points of a nonempty valid walk are the points of its edges. -/
theorem walk_image (hw : w.Valid x) (hL : 0 < w.steps.length) :
    walkPoint x w '' Icc 0 1 = ⋃ i ∈ Finset.range w.steps.length, edgePoint x (w.at i) '' Icc 0 1 := by
  have hL' : (0:ℝ) < w.steps.length := by exact_mod_cast hL
  have hcl : closure (Ico (0:ℝ) 1) = Icc 0 1 := closure_Ico zero_ne_one
  apply Subset.antisymm
  · have hS : IsClosed (⋃ i ∈ Finset.range w.steps.length, edgePoint x (w.at i) '' Icc 0 1) :=
      isClosed_biUnion_finset fun i _ =>
        (isCompact_Icc.image (edgePoint_continuous x _)).isClosed
    rw [image_subset_iff]
    refine hcl.symm.subset.trans (closure_minimal (fun t ht => ?_) (hS.preimage (P589.walkPoint_continuous x w hw)))
    have h0 : 0 ≤ t * w.steps.length := mul_nonneg ht.1 hL'.le
    have hf : ⌊t * w.steps.length⌋₊ < w.steps.length := (Nat.floor_lt h0).2 (by nlinarith [ht.2])
    refine mem_iUnion₂.2 ⟨_, Finset.mem_range.2 hf, t * w.steps.length - ⌊t * w.steps.length⌋₊, ?_, ?_⟩
    · exact ⟨by linarith [Nat.floor_le h0], by linarith [Nat.lt_floor_add_one (t * w.steps.length)]⟩
    · rw [← walk_step hf ⟨by linarith [Nat.floor_le h0],
        by linarith [Nat.lt_floor_add_one (t * w.steps.length)]⟩, add_sub_cancel,
        mul_div_cancel_right₀ _ hL'.ne']
  · refine iUnion₂_subset fun i hi => ?_
    have hS : IsClosed (walkPoint x w '' Icc 0 1) :=
      (isCompact_Icc.image (P589.walkPoint_continuous x w hw)).isClosed
    rw [image_subset_iff]
    refine hcl.symm.subset.trans (closure_minimal (fun t ht => ?_) (hS.preimage (edgePoint_continuous x _)))
    have hi' := Finset.mem_range.1 hi
    have hi1 : (i:ℝ) + 1 ≤ w.steps.length := by exact_mod_cast hi'
    refine ⟨(i + t) / w.steps.length, ⟨div_nonneg (add_nonneg (Nat.cast_nonneg i) ht.1) hL'.le, ?_⟩,
      walk_step hi' ht⟩
    rw [div_le_one hL']
    linarith [ht.2]

end Edges

/-- The spherical range of the ordinary chart: everything except the three marks. -/
theorem mem_chart {p : ST1.Sphere} (h : ∀ i, ST1.targetMark i ≠ p) :
    p ∈ range (P502.chartEmbedding prototypeChart) := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl (h 2)
  | coe c =>
    have hc : c ∈ (S01.sampledPlaneWindow : Set ℂ) := by
      have he : (S01.sampledPlaneWindow : Set ℂ) = ({0, 1} : Set ℂ)ᶜ := by
        change interior _ = _
        exact (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.interior_eq
      rw [he]
      rintro (rfl | hc)
      · exact h 0 rfl
      · rw [mem_singleton_iff.1 hc] at h
        exact h 1 rfl
    exact ⟨⟨c, hc⟩, rfl⟩

/-- An available walk of at most `b` edges in `V` from `A` to `B`. -/
def Crossing (A B V : Set prototypeChart.1) (b : ℝ) (z : PalmSample) : Prop :=
  ∃ w : WalkCode, walkAvailable z.2.1 w prototypeChart ∧
    walkDraw z.2.1 w prototypeChart 0 ∈ A ∧ walkDraw z.2.1 w prototypeChart 1 ∈ B ∧
    range (walkDraw z.2.1 w prototypeChart) ⊆ V ∧ (w.steps.length : ℝ) ≤ b

theorem crossing_measurable {A B V : Set prototypeChart.1} (hA : IsOpen A) (hB : IsOpen B)
    (hV : IsOpen V) (b : ℝ) : MeasurableSet {z | Crossing A B V b z} := by
  have hE := P514.palmPassage_reader
  have : Countable WalkCode := hE.1 0
  have he : {z | Crossing A B V b z} = ⋃ w : WalkCode, {z | walkAvailable z.2.1 w prototypeChart} ∩
      ({z | walkDraw z.2.1 w prototypeChart 0 ∈ A} ∩ ({z | walkDraw z.2.1 w prototypeChart 1 ∈ B} ∩
        ({z | range (walkDraw z.2.1 w prototypeChart) ⊆ V} ∩ {_z | (w.steps.length : ℝ) ≤ b}))) := by
    ext z
    simp only [Crossing, mem_iUnion]
    rfl
  rw [he]
  exact MeasurableSet.iUnion fun w => (hE.2.1 0 w).inter
    ((hE.2.2.2.1 0 w 0 hA.measurableSet).inter ((hE.2.2.2.1 0 w 1 hB.measurableSet).inter
      ((P363.measurableSet_range_subset hE 0 w hV).inter (.const _))))

theorem port_of_crossing {u : PortRegion} {A B V : Set prototypeChart.1} (hAB : Disjoint A B)
    (hA : MapsTo (P502.chartEmbedding prototypeChart) A u.2.1)
    (hB : MapsTo (P502.chartEmbedding prototypeChart) B u.2.2)
    (hV : MapsTo (P502.chartEmbedding prototypeChart) V u.1) {b : ℝ} {z : PalmSample}
    (h : Crossing A B V b z) : Port z u b := by
  obtain ⟨w, hw, h0, h1, hr, hb⟩ := h
  let e := P502.chartEmbedding prototypeChart
  have hd : ∀ t : unitInterval, e (walkDraw z.2.1 w prototypeChart t) = walkPoint z.2.1 w t :=
    P526.draw_spec hw
  have hL : 0 < w.steps.length := by
    by_contra hc
    have hn : w.steps.isEmpty = true := List.isEmpty_iff.2 (List.length_eq_zero_iff.1 (by omega))
    have : walkDraw z.2.1 w prototypeChart 0 = walkDraw z.2.1 w prototypeChart 1 :=
      (P502.chartEmbedding_open prototypeChart).injective
        ((hd 0).trans (Eq.trans (by simp [walkPoint, hn]) (hd 1).symm))
    exact Set.disjoint_left.1 hAB h0 (this ▸ h1)
  let c : C(unitInterval, ST1.Sphere) :=
    ⟨fun t => e (walkDraw z.2.1 w prototypeChart t),
      (P502.chartEmbedding_open prototypeChart).continuous.comp (walkDraw z.2.1 w prototypeChart).continuous⟩
  let W : Finset (ST1.Dart (ST4.size z.1)) :=
    (Finset.range w.steps.length).image fun i => dartOf z.1 (w.at i)
  have hc : range c = walkPoint z.2.1 w '' Icc 0 1 := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, t.2, (hd t).symm⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, hd ⟨t, ht⟩⟩
  have hcu : range c ⊆ u.1 := by
    rintro _ ⟨t, rfl⟩
    exact hV (hr ⟨t, rfl⟩)
  have hcW : range c = zPlace z '' edges (zMap z) W := by
    rw [hc, walk_image hw.1 hL]
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi, t, -, rfl⟩
      obtain ⟨q, hq, he⟩ := edgePoint_mem z.2.1 (w.at i) t
      exact ⟨q, mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hi, hq⟩, he⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨d, hd, hq⟩ := mem_iUnion₂.1 hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
      obtain ⟨t, ht, he⟩ := mem_edgePoint z.2.1 (w.at i) (mem_image_of_mem _ hq)
      exact ⟨i, hi, t, ht, he.symm⟩
  refine ⟨c, W, hA h0, hB h1, hcu, ?_, hcW.subset, hcW ▸ hcu⟩
  have : W.card ≤ w.steps.length := Finset.card_image_le.trans (Finset.card_range _).le
  exact (by exact_mod_cast this : (W.card : ℝ) ≤ w.steps.length).trans hb

/-- Disjoint smaller ports in the chart, and the region read in the chart. -/
theorem chart_ports {u : PortRegion} (hu : u.Valid) : ∃ A B V : Set prototypeChart.1,
    IsOpen A ∧ A.Nonempty ∧ A ⊆ V ∧ IsOpen B ∧ B.Nonempty ∧ B ⊆ V ∧ IsOpen V ∧ IsPreconnected V ∧
    Disjoint A B ∧ MapsTo (P502.chartEmbedding prototypeChart) A u.2.1 ∧
    MapsTo (P502.chartEmbedding prototypeChart) B u.2.2 ∧
    MapsTo (P502.chartEmbedding prototypeChart) V u.1 := by
  obtain ⟨hU, hUc, hm, hA, ⟨a, ha⟩, hAU, hB, ⟨b, hb⟩, hBU⟩ := hu
  have he := P502.chartEmbedding_open prototypeChart
  let e := P502.chartEmbedding prototypeChart
  have hsub : u.1 ⊆ range e := fun p hp => mem_chart fun i hi => hm i (hi ▸ hp)
  obtain ⟨a', rfl⟩ := hsub (hAU ha)
  obtain ⟨b₀, rfl⟩ := hsub (hBU hb)
  obtain ⟨b', hb', hne⟩ : ∃ b' ∈ e ⁻¹' u.2.2, b' ≠ a' := by
    by_contra hc
    push Not at hc
    have h1 : e ⁻¹' u.2.2 = {a'} := Subset.antisymm (fun p hp => hc p hp) (by
      rintro _ rfl; have := hc b₀ hb; rwa [← this])
    have h2 : IsOpen ({a'} : Set prototypeChart.1) := h1 ▸ hB.preimage he.continuous
    have h3 := prototypeChart.1.isOpen.isOpenMap_subtype_val _ h2
    rw [image_singleton] at h3
    exact not_isOpen_singleton _ h3
  obtain ⟨P, Q, hP, hQ, haP, hbQ, hPQ⟩ := t2_separation hne.symm
  refine ⟨e ⁻¹' u.2.1 ∩ P, e ⁻¹' u.2.2 ∩ Q, e ⁻¹' u.1, (hA.preimage he.continuous).inter hP, ⟨a', ha, haP⟩,
    fun p hp => hAU hp.1, (hB.preimage he.continuous).inter hQ, ⟨b', hb', hbQ⟩, fun p hp => hBU hp.1,
    hU.preimage he.continuous, ?_, hPQ.mono inter_subset_right inter_subset_right,
    fun p hp => hp.1, fun p hp => hp.1, fun p hp => hp⟩
  exact hUc.isPreconnected.preimage_of_isOpenMap he.injective he.isOpenMap hsub

end CriticalFK.P1493

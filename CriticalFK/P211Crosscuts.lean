import CriticalFK.S10StatementsSweepCanonical
import CriticalFK.S10StatementsFans
import CriticalFK.P206Geometry
import IGBlueprint.Lib.N68_1FinFil
import IGBlueprint.Lib.N51_2FinSfx
import IGBlueprint.Lib.CurveBorel

/-! P211: a locally finite family of full crosscuts with disjoint interiors contains every crosscut
of its closed union (`exists_trace_eq`), and the points of the union in the open domain lie on the
open crosscuts (`mem_openTrace`). Consequence: `D6_6_fan_readout_of`. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P211
open S10
attribute [-instance] ST3.sphereMetric
attribute [local instance] Lib.CurveBorel.sphMetric

theorem off_frontier {O : Region} (hO : IsOpen O) : Disjoint O (frontier O) := by
  rw [hO.frontier_eq]; exact disjoint_sdiff_right

theorem openTrace_subset (a : Curve) : a.openTrace ⊆ a.trace := image_mono Ioo_subset_Icc_self

theorem trace_cases {a : Curve} {z : Sph} (hz : z ∈ a.trace) :
    z ∈ a.openTrace ∨ z = a.start ∨ z = a.finish := by
  obtain ⟨t, ht, rfl⟩ := hz
  rcases eq_or_lt_of_le ht.1 with h | h
  · exact Or.inr (Or.inl (by rw [← h]; rfl))
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · exact Or.inr (Or.inr (by rw [h']; rfl))
  · exact Or.inl ⟨t, ⟨h, h'⟩, rfl⟩

theorem start_mem (a : Curve) : a.start ∈ a.trace := ⟨0, by simp, rfl⟩
theorem finish_mem (a : Curve) : a.finish ∈ a.trace := ⟨1, by simp, rfl⟩

theorem closed_trace (a : Curve) : IsClosed a.trace :=
  (isCompact_Icc.image (Lib.N17_2Window.continuous_run a)).isClosed

theorem crosscut_open {O : Region} (hO : IsOpen O) {a : Curve} (ha : Crosscut O a) {z : Sph}
    (hz : z ∈ a.trace) (hzO : z ∈ O) : z ∈ a.openTrace := by
  have hd : Disjoint O (frontier O) := (off_frontier hO)
  rcases trace_cases hz with h | h | h
  · exact h
  · exact absurd ha.2.2.1 (h ▸ disjoint_left.1 hd hzO)
  · exact absurd ha.2.2.2 (h ▸ disjoint_left.1 hd hzO)

/-- The three properties of `FanCrosscuts`, for any family. -/
structure Family (O : Region) (E : Set Curve) : Prop where
  isOpen : IsOpen O
  cross : ∀ a ∈ E, Crosscut O a
  disj : ∀ a ∈ E, ∀ b ∈ E, a.trace = b.trace ∨ Disjoint a.openTrace b.openTrace
  fin : ∀ ε > 0, {T : Region | ∃ a ∈ E, T = a.trace ∧ ε ≤ sDiam T}.Finite

def total (O : Region) (E : Set Curve) : Region := closure (frontier O ∪ ⋃ a ∈ E, a.trace)

variable {O : Region} {E : Set Curve}

/-- Near a point of the domain only finitely many traces are seen. -/
theorem Family.near (F : Family O E) {z : Sph} (hz : z ∈ O) :
    ∃ r > 0, ∃ C : Set Region, C.Finite ∧ (∀ T ∈ C, ∃ a ∈ E, T = a.trace) ∧
      Metric.ball z r ⊆ O ∧ ∀ y ∈ Metric.ball z r, y ∈ total O E → ∃ T ∈ C, y ∈ T := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 F.isOpen z hz
  refine ⟨r / 2, half_pos hr, _, F.fin (r / 2) (half_pos hr), fun T ⟨a, ha, h, _⟩ => ⟨a, ha, h⟩,
    (Metric.ball_subset_ball (half_le_self hr.le)).trans hb, ?_⟩
  set C := {T : Region | ∃ a ∈ E, T = a.trace ∧ r / 2 ≤ sDiam T}
  have hC : C.Finite := F.fin _ (half_pos hr)
  have hcl : IsClosed (⋃ T ∈ C, T) := hC.isClosed_biUnion fun T ⟨a, _, h, _⟩ => h ▸ closed_trace a
  have hsub : total O E ⊆ (⋃ T ∈ C, T) ∪ (Metric.ball z (r / 2))ᶜ := by
    refine closure_minimal ?_ (hcl.union Metric.isOpen_ball.isClosed_compl)
    rintro y (hy | hy)
    · refine Or.inr fun h => disjoint_left.1 (off_frontier F.isOpen) ?_ hy
      exact hb (Metric.ball_subset_ball (half_le_self hr.le) h)
    · obtain ⟨a, ha, hy⟩ := mem_iUnion₂.1 hy
      by_cases h : y ∈ Metric.ball z (r / 2)
      swap; · exact Or.inr h
      refine Or.inl (mem_iUnion₂.2 ⟨a.trace, ⟨a, ha, rfl, ?_⟩, hy⟩)
      have hs : a.start ∉ Metric.ball z r := fun h' =>
        disjoint_left.1 (off_frontier F.isOpen) (hb h') (F.cross a ha).2.2.1
      have h1 : dist y a.start ≤ sDiam a.trace :=
        (Lib.CurveBorel.dist_le_sdist _ _).trans (Lib.N51_2Fin.le_diam hy (start_mem a))
      have h2 : dist a.start z ≤ dist y a.start + dist y z := by
        rw [dist_comm y a.start]; exact dist_triangle _ _ _
      simp only [Metric.mem_ball, not_lt] at h hs
      linarith
  intro y hy ht
  rcases hsub ht with h | h
  · simpa using h
  · exact absurd hy h

theorem Family.mem_openTrace (F : Family O E) {z : Sph} (hz : z ∈ O) (ht : z ∈ total O E) :
    ∃ a ∈ E, z ∈ a.openTrace := by
  obtain ⟨r, hr, C, _, hC, _, h⟩ := F.near hz
  obtain ⟨T, hT, hzT⟩ := h z (Metric.mem_ball_self hr) ht
  obtain ⟨a, ha, rfl⟩ := hC T hT
  exact ⟨a, ha, crosscut_open F.isOpen (F.cross a ha) hzT hz⟩

/-- Each open crosscut is relatively open in the union. -/
theorem Family.nhds (F : Family O E) {a : Curve} (ha : a ∈ E) {z : Sph} (hz : z ∈ a.openTrace) :
    ∀ᶠ y in 𝓝 z, y ∈ total O E → y ∈ a.openTrace := by
  have hzO : z ∈ O := (F.cross a ha).2.1 hz
  obtain ⟨r, hr, C, hCf, hC, hbO, h⟩ := F.near hzO
  have hcl : IsClosed (⋃ T ∈ C \ {a.trace}, T) := (hCf.sdiff).isClosed_biUnion fun T hT => by
    obtain ⟨b, _, rfl⟩ := hC T hT.1; exact closed_trace b
  have hn : z ∉ ⋃ T ∈ C \ {a.trace}, T := by
    intro hm
    obtain ⟨T, hT, hzT⟩ := mem_iUnion₂.1 hm
    obtain ⟨b, hb, rfl⟩ := hC T hT.1
    rcases F.disj a ha b hb with e | e
    · exact hT.2 e.symm
    · exact disjoint_left.1 e hz (crosscut_open F.isOpen (F.cross b hb) hzT hzO)
  filter_upwards [Metric.ball_mem_nhds z hr, hcl.isOpen_compl.mem_nhds hn] with y hy hy' ht
  obtain ⟨T, hT, hyT⟩ := h y hy ht
  by_cases e : T = a.trace
  · exact crosscut_open F.isOpen (F.cross a ha) (e ▸ hyT) (hbO hy)
  · exact absurd (mem_iUnion₂.2 ⟨T, ⟨hT, e⟩, hyT⟩) hy'

/-- **A crosscut inside the union is one of the family.** -/
theorem Family.exists_trace_eq (F : Family O E) {b : Curve} (hb : Crosscut O b)
    (hbt : b.trace ⊆ total O E) : ∃ a ∈ E, a.trace = b.trace := by
  have hm : b.run (1 / 2) ∈ b.openTrace := ⟨1 / 2, by norm_num, rfl⟩
  obtain ⟨a, ha, hz⟩ := F.mem_openTrace (hb.2.1 hm) (hbt (openTrace_subset b hm))
  refine ⟨a, ha, ?_⟩
  have hpre : IsPreconnected b.openTrace :=
    isPreconnected_Ioo.image _ (Lib.N17_2Window.continuous_run b).continuousOn
  have hsub : b.openTrace ⊆ a.trace := by
    set u : Set Sph := interior {y | y ∈ total O E → y ∈ a.openTrace}
    have hcov : b.openTrace ⊆ u ∪ (a.trace)ᶜ := fun y hy => by
      by_cases h : y ∈ a.trace
      · exact Or.inl (mem_interior_iff_mem_nhds.2
          (F.nhds ha (crosscut_open F.isOpen (F.cross a ha) h (hb.2.1 hy))))
      · exact Or.inr h
    have hd : b.openTrace ∩ (u ∩ (a.trace)ᶜ) = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and, mem_compl_iff, not_not]
      exact fun hy hu => openTrace_subset a (interior_subset hu (hbt (openTrace_subset b hy)))
    rcases isPreconnected_iff_subset_of_disjoint.1 hpre u _ isOpen_interior
      (closed_trace a).isOpen_compl hcov hd with h | h
    · exact fun y hy => openTrace_subset a (interior_subset (h hy) (hbt (openTrace_subset b hy)))
    · exact absurd (openTrace_subset a hz) (h hm)
  have hba : b.trace ⊆ a.trace :=
    (P206.trace_subset_closure_openTrace b).trans (closure_minimal hsub (closed_trace a))
  have hO := (off_frontier F.isOpen)
  have hend : ∀ z ∈ b.trace, z ∈ frontier O → z = a.start ∨ z = a.finish := fun z hz hf => by
    rcases trace_cases (hba hz) with h | h
    · exact absurd hf (disjoint_left.1 hO ((F.cross a ha).2.1 h))
    · exact h
  have hne : b.start ≠ b.finish := fun e => by
    have := hb.1 (by simp : (0 : ℝ) ∈ unitInterval) (by simp : (1 : ℝ) ∈ unitInterval) e
    norm_num at this
  have h0 := hend _ (start_mem b) hb.2.2.1
  have h1 := hend _ (finish_mem b) hb.2.2.2
  have hs : a.start ∈ b.trace ∧ a.finish ∈ b.trace := by
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · exact ⟨h0 ▸ start_mem b, h1 ▸ finish_mem b⟩
    · exact ⟨h1 ▸ finish_mem b, h0 ▸ start_mem b⟩
    · exact absurd (h0.trans h1.symm) hne
  have hc : IsPreconnected b.trace :=
    isPreconnected_Icc.image _ (Lib.N17_2Window.continuous_run b).continuousOn
  exact Subset.antisymm (Lib.N68_1Fin.arc_sub (F.cross a ha).1 hc hba hs.1 hs.2) hba

theorem isOpen_onSphere (U : Window) : IsOpen (onSphere U) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen

theorem family_of_fan {U : Window} {p : ℕ → Curve} (h : FanCrosscuts U p) :
    Family (onSphere U) (fanExcursions U p) :=
  ⟨isOpen_onSphere U, h.1, h.2.1, h.2.2⟩

/-- D6.6, first-fan readout. Used: the first clause of `L6_5_crosscuts` (`FanCrosscuts`) and the
first clause of `L6_5_identification` (`fanTrace = halfLayer`). -/
theorem D6_6_fan_readout_of (h : S10.L6_5) : S10.D6_6_fan_readout := by
  intro U hU c x y hxy
  filter_upwards [h.1.fixed hU c x y hxy, h.2.1.fixed hU c x y hxy] with f h1 h2 k
  have F := family_of_fan (h1 k).1
  have hT : total (onSphere U) (fanExcursions U (fan U c (x k) (y k) f)) =
      pt '' (halfLayer U c f).trace := h2.1 k
  apply Subset.antisymm
  · rintro _ ⟨b, hb, rfl⟩
    exact F.exists_trace_eq hb.1 (hb.2.trans hT.symm.subset)
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨a, ⟨F.cross a ha, ?_⟩, rfl⟩
    refine Subset.trans ?_ hT.subset
    exact (subset_biUnion_of_mem (u := fun a : Curve => a.trace) ha).trans
      (subset_union_right.trans subset_closure)

end CriticalFK.P211

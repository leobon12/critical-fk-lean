import CriticalFK.P1761Barrier
import CriticalFK.P1761Sides
import CriticalFK.P1587Outside
import CriticalFK.P1702Weak
import CriticalFK.P1160Small
import CriticalFK.P190Countable
import CriticalFK.P1761Nested

/-! P1761: `CoresAreSides` proved. The core of a positive disk is a closed side of the limit of the rings of its finite cells. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1761
open I01 S03 S08 ST3 P84 P1587

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- Mass which lies in the late cells stays in their limit. -/
theorem mass_stays {μ : ℕ → Measure ST3.Sphere} {ν : Measure ST3.Sphere} (hw : S09.FiniteWeakly μ ν)
    (h1 : ∀ j, μ j univ = 1) (h2 : ν univ = 1) {K : Set ST3.Sphere} (hK : IsClosed K) {W : ℕ → Set ST3.Sphere}
    (hWK : spatialUpperLimit W ⊆ K) {c : ℝ≥0∞} (hc : ∀ᶠ j in atTop, c ≤ μ j (W j)) : c ≤ ν K := by
  have hν : IsFiniteMeasure ν := hw.2.1
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ((tendsto_measure_cthickening_of_isClosed (μ := ν) ⟨1, one_pos, measure_ne_top _ _⟩ hK).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  have hF : IsClosed (Metric.cthickening r K) := Metric.isClosed_cthickening
  have h3 : ∀ᶠ j in atTop, W j ⊆ Metric.thickening r K :=
    inside_open hWK Metric.isOpen_thickening (Metric.self_subset_thickening hr K)
  have h4 : ν (Metric.cthickening r K)ᶜ ≤ 1 - c := by
    refine (P190.open_le_liminf hw hF.isOpen_compl).trans ?_
    refine Filter.liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [h3, hc] with j h5 h6
    have hf := hw.1 j
    rw [measure_compl hF.measurableSet (measure_ne_top _ _), h1]
    exact tsub_le_tsub_left (h6.trans (measure_mono (h5.trans (Metric.thickening_subset_cthickening r K)))) 1
  rw [measure_compl hF.measurableSet (measure_ne_top _ _), h2] at h4
  have hc1 : c ≤ 1 := by
    obtain ⟨j, hj⟩ := hc.exists
    exact hj.trans ((measure_mono (subset_univ _)).trans (h1 j).le)
  have h7 : ν (Metric.cthickening r K) ≤ 1 := (measure_mono (subset_univ _)).trans h2.le
  exact (ENNReal.sub_le_sub_iff_left hc1 ENNReal.one_ne_top).1 h4

/-- **The core has positive area.** -/
theorem core_mass (H : Fine x.primary ω) (hsp : x.SpatialComparison ω)
    (hc : ∀ a, spatialUpperLimit (fun j => finitePrimaryCell x.primary ω j a) ⊆ rawCore (surfaceInput x ω) a)
    (hcl : ∀ a, IsClosed (rawCore (surfaceInput x ω) a)) (a : S12.Address) :
    0 < ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) (rawCore (surfaceInput x ω) a) := by
  obtain ⟨-, -, hw, -, -, -, -, hunit⟩ := hsp
  set A := P1160.area (x.primary.limit ω) a with hA
  have hA0 : 0 < A := (H.good a).area_pos
  have hAt : A ≠ ⊤ := (H.good a).area_top
  have h1 := P1160.area_tendsto H.base H.good a
  have hE := Real.exp_pos (2 * x.height ω)
  set E := Real.exp (2 * x.height ω) with hEd
  set c : ℝ≥0∞ := ENNReal.ofReal (A.toReal / 2 / (2 * E)) with hcdef
  have hAr : 0 < A.toReal := ENNReal.toReal_pos hA0.ne' hAt
  have hc0 : 0 < c := ENNReal.ofReal_pos.2 (by positivity)
  refine hc0.trans_le (mass_stays hw (fun j => ?_) (by simp) (hcl a) (hc a) ?_)
  · show ((ST1.area (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val).map (x.primary.placement ω j)) univ = 1
    rw [Measure.map_apply (x.primary.placement ω j).continuous.measurable MeasurableSet.univ, preimage_univ]
    exact measure_univ
  have h2 := (ENNReal.tendsto_toReal hAt).comp h1
  filter_upwards [h2.eventually (lt_mem_nhds (show A.toReal / 2 < A.toReal by linarith)),
    hunit.eventually (gt_mem_nhds (show E < 2 * E by linarith)), H.full a] with j h3 h4 ⟨d, hd, _⟩
  have hu := P594.pairAreaUnit_nonneg (x.primary.scale j)
  simp only [Function.comp_apply] at h3
  rw [ENNReal.toReal_ofReal (by positivity)] at h3
  have hu0 : 0 < pairAreaUnit (x.primary.scale j) := by
    refine lt_of_le_of_ne hu fun h => ?_
    rw [← h, zero_mul] at h3
    linarith
  set D : ℕ := P594.diskSize a (x.primary.finite j ω) with hDdef
  set n : ℕ := (x.primary.finite j ω).1 with hn
  let F := P1160.flags (x.primary.finite j ω) a
  let S : Set ST1.Sphere := ⋃ t ∈ F, x.primary.placement ω j ''
    range (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val t)
  have hmeas : MeasurableSet S := F.measurableSet_biUnion fun t _ =>
    (((flag_closed _ t).isCompact).image (x.primary.placement ω j).continuous).isClosed.measurableSet
  have hSW : S ⊆ finitePrimaryCell x.primary ω j a := by
    refine iUnion₂_subset fun t ht => ?_
    unfold finitePrimaryCell; rw [hd]
    refine image_mono ?_
    rintro _ ⟨p, rfl⟩
    exact P1702.flag_cell hd ht p
  have h5 : (4 * ((ST4.size n : ℕ+) : ℝ≥0∞))⁻¹ * (P1160.flags (x.primary.finite j ω) a).card ≤
      S09.placedArea (x.finiteMarked j ω).1 (x.primary.placement ω j) (finitePrimaryCell x.primary ω j a) := by
    refine le_trans ?_ (measure_mono hSW)
    show _ ≤ ((ST1.area (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val).map (x.primary.placement ω j)) S
    rw [Measure.map_apply (x.primary.placement ω j).continuous.measurable hmeas]
    exact P1702.area_many _ ((x.primary.placement ω j).continuous.measurable hmeas) _ fun t ht p =>
      mem_iUnion₂.2 ⟨t, ht, mem_image_of_mem _ ⟨p, rfl⟩⟩
  refine le_trans ?_ h5
  rw [P1160.flags_card]
  have e : (4 * ((ST4.size n : ℕ+) : ℝ≥0∞))⁻¹ * ((2 * P594.diskSize a (x.primary.finite j ω) : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal ((2 * D : ℝ) / (4 * ((n : ℝ) + 1))) := by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    · congr 1
      rw [ENNReal.ofReal_mul (by norm_num)]
      congr 1
      · simp
      · rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
        rfl
    · rw [show (2 * (D : ℝ)) = ((2 * D : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h6 : A.toReal / 2 * (pairAreaUnit (x.primary.scale j) * (2 * ((n : ℝ) + 1))) ≤
      pairAreaUnit (x.primary.scale j) * D * (2 * E) :=
    mul_le_mul h3.le h4.le (by positivity) (by positivity)
  have h7 : A.toReal / 2 * (2 * ((n : ℝ) + 1)) ≤ D * (2 * E) := by
    refine le_of_mul_le_mul_left ?_ hu0
    calc _ = A.toReal / 2 * (pairAreaUnit (x.primary.scale j) * (2 * ((n : ℝ) + 1))) := by ring
      _ ≤ _ := h6
      _ = _ := by ring
  nlinarith

/-! ### The rings of the finite cells -/

/-- The loop ℓ is the ring of the finite disk a at stage j. -/
def RingAt (x : RawSurfaceData Ω) (ω : Ω) (a : S12.Address) (j : ℕ) (ℓ : S09.SourceLoop (x.finiteMarked j ω).1) : Prop :=
  ∃ c, finiteCaller (x.primary.finite j ω) a = some c ∧ Ringed c.disk ℓ

/-- What is used of one sample. -/
structure Sound (x : RawSurfaceData Ω) (ω : Ω) : Prop where
  fine : Fine x.primary ω
  bit : ∀ j, (x.primary.finite j ω).2.2.2 = false
  fill : ∀ a, ∀ z ∈ rawCore (surfaceInput x ω) a, ∀ ε > 0,
    ∀ᶠ j in atTop, ∃ w ∈ finitePrimaryCell x.primary ω j a, dist z w < ε
  labels : ∀ a, Tendsto (fun j => finitePrimary (x.primary.finite j ω) (x.primary.scale j)
    (pairAreaUnit (x.primary.scale j)) a) atTop (𝓝 ((x.primary.limit ω).tree a))
  spatial : x.SpatialComparison ω
  sphere : P192.GoodSphere (x.sphere ω).1
  central : ∃ i : Occurrence (x.sphere ω).1.1.2, occurrenceLoop i = (x.sphere ω).2.1
  upper : ∀ a, spatialUpperLimit (fun j => finitePrimaryCell x.primary ω j a) ⊆ rawCore (surfaceInput x ω) a

theorem sound_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1)
    (h9 : CriticalFK.S08.P5_9) (hx : IsSurface .free x) : ∀ᵐ ω ∂x.primary.law, Sound x ω := by
  have hp : IsMarkedPrimaryExtraction x.primary := P599.marked_of_surface .free x hx
  filter_upwards [fine_ae h1 h3 hp, P1335.bit_ae hp, core_fill hp.1, hp.1.2.2.2.2.2.2.2.1, hx.1.2.2.2.2.2,
    P1672.sphere_ae hx (P192.goodSphere_ae hC h9), P1673.ae_sphere hx P192.marked_is_loop, limitCells h1 h3 Ω x hx] with
    ω H hbit hfill hl hsp hg hm hu
  exact ⟨H, hbit, hfill, fun a => (hl a).2.2.2, hsp, hg.1, hm, hu⟩

/-- The barrier of `P1587.outside_at`, with its loops kept: they contain any prescribed rings. -/
theorem ring_barrier (H : Sound x ω) {η : ∀ j, S09.SourceLoop (x.finiteMarked j ω).1 → ParametrizedLoop}
    (hη1 : ∀ j i, Function.Injective (η j i) ∧ range (η j i) = x.primary.placement ω j ''
      ST1.interfaceTrace (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val (ST1.representative (x.primary.finite j ω).2.1.1.1).2 i)
    (hη2 : ∀ ε > 0, ∀ᶠ j in atTop, ∃ (A : Set (S09.SourceLoop (x.finiteMarked j ω).1)) (B : Set (Occurrence (x.sphere ω).1.1.2)) (e : A ≃ B),
      (∀ i : A, dLoop (loopOf (η j i.val)) (occurrenceLoop (e i).val) < ε) ∧ ∀ i, i ∉ A → (loopOf (η j i)).diameter ≤ ε)
    {a : S12.Address} {v : S12.PrimaryNode} (h1 : a ≠ []) (h2 : a ≠ [0]) (hv : (x.primary.limit ω).tree a = .inr v)
    (hpos : v.2.1 = true) (ℓ : ∀ j, S09.SourceLoop (x.finiteMarked j ω).1) : ∃ i : ∀ j, S09.SourceLoop (x.finiteMarked j ω).1,
      (∀ j, RingAt x ω a j (ℓ j) → i j = ℓ j) ∧
      Barrier (rawCore (surfaceInput x ω) a) (fun j => finitePrimaryCell x.primary ω j a)
        (fun j => x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a) (fun j => loopOf (η j (i j))) ∧
      (∀ p ∈ (x.sphere ω).2.1.trace, ∀ ε > 0, ∀ᶠ j in atTop,
        ∃ o ∈ x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a, dist o p < ε) := by
  have hg := H.sphere
  obtain ⟨-, hmesh, -, -, -, ⟨ζ, hζ1, hζ2⟩, -⟩ := H.spatial
  have hQ : ∀ᶠ j in atTop, ∃ L, RingAt x ω a j L := by
    filter_upwards [H.fine.full a, signs_ev hv (H.labels a)] with j ⟨c, hc, hp⟩ hs
    obtain ⟨L, hL⟩ := caller_ringed (H.bit j) h1 h2 hc ((hs c hc).1.trans hpos) hp
    exact ⟨L, c, hc, hL⟩
  let i : ∀ j, S09.SourceLoop (x.finiteMarked j ω).1 := fun j =>
    if RingAt x ω a j (ℓ j) then ℓ j else if h : ∃ L, RingAt x ω a j L then h.choose else ℓ j
  have hi : ∀ᶠ j in atTop, RingAt x ω a j (i j) := hQ.mono fun j h => by
    by_cases h0 : RingAt x ω a j (ℓ j)
    · have e : i j = ℓ j := ite_eq_left h0
      rw [e]; exact h0
    · have e : i j = h.choose := (ite_eq_right h0).trans (dite_eq_left h)
      rw [e]; exact h.choose_spec
  have hcell : ∀ {j c}, finiteCaller (x.primary.finite j ω) a = some c →
      finitePrimaryCell x.primary ω j a = x.primary.placement ω j '' c.disk.cell := fun hc => by
    unfold finitePrimaryCell; rw [hc]
  have hT : ∀ j, (loopOf (η j (i j))).trace = x.primary.placement ω j '' ST1.interfaceTrace
      (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val (ST1.representative (x.primary.finite j ω).2.1.1.1).2 (i j) :=
    fun j => (trace_loopOf _).trans (hη1 j (i j)).2
  have hcen : ∀ p ∈ (x.sphere ω).2.1.trace, ∀ ε > 0, ∀ᶠ j in atTop,
      ∃ o ∈ x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a, dist o p < ε := by
    intro p hp ε hε
    filter_upwards [hi, near_limit hζ2 hp hε] with j ⟨c, hc, hL⟩ ⟨o1, h3, h4⟩
    refine ⟨o1, ?_, h4⟩
    rw [trace_loopOf, (hζ1 j).2] at h3
    exact image_mono (central_outside hc hL) h3
  refine ⟨i, fun j h => ite_eq_left h, ?_, hcen⟩
  constructor
  · intro y hy ε hε
    exact (H.fill a y hy ε hε).mono fun j ⟨w, hw, hd⟩ => ⟨w, hw, by rwa [dist_comm]⟩
  · filter_upwards [hi] with j ⟨c, hc, hL⟩
    rw [hcell hc]
    exact hL.connected.image _ (x.primary.placement ω j).continuous.continuousOn
  · exact .of_forall fun j => ⟨η j (i j), rfl, (hη1 j (i j)).1⟩
  · filter_upwards [hi] with j ⟨c, hc, hL⟩
    rw [hcell hc, hT]
    exact (disjoint_image_iff (x.primary.placement ω j).injective).2 hL.disjoint
  · intro ε hε
    filter_upwards [hi, hmesh ε hε] with j ⟨c, hc, hL⟩ hms S hS hSW hSO
    rw [hcell hc] at hSW
    have hS' : IsPreconnected (x.primary.placement ω j ⁻¹' S) := (x.primary.placement ω j).isPreconnected_preimage.2 hS
    obtain ⟨y, hy, u, hu, p, rfl⟩ := finite_barrier hc hL hS' (by
      obtain ⟨_, h3, q, hq, rfl⟩ := hSW; exact ⟨q, h3, hq⟩) (by
      obtain ⟨_, h3, q, hq, rfl⟩ := hSO; exact ⟨q, h3, hq⟩)
    refine ⟨_, hy, x.primary.placement ω j (ST1.flagInclusion _ u (ST1.segmentPoint (ST1.representative (x.primary.finite j ω).2.1.1.1).2 u 0)), ?_, hms u p _⟩
    rw [hT]
    exact mem_image_of_mem _ ⟨u, hu, 0, rfl⟩
  · intro V hV
    rcases loop_limits (y := (x.sphere ω).1) (η := η) hη2 i V hV with h | ⟨o, ho⟩
    · exact .inl h
    · exact .inr ⟨_, (hg.loops o).1.1, (hg.loops o).1.2, ho⟩
  · obtain ⟨o, ho⟩ := H.central
    obtain ⟨p, hp, q, hq, hpq⟩ := P209.simple_trace_nontrivial (ho ▸ (hg.loops o).1.1)
    exact ⟨p, q, hpq, fun ε hε => (hcen p hp ε hε).and (hcen q hq ε hε)⟩

/-- **At one sample: the core is a closed side of every limit of the rings**, and the rings have limits. -/
theorem core_side (H : Sound x ω) {η : ∀ j, S09.SourceLoop (x.finiteMarked j ω).1 → ParametrizedLoop}
    (hη1 : ∀ j i, Function.Injective (η j i) ∧ range (η j i) = x.primary.placement ω j ''
      ST1.interfaceTrace (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val (ST1.representative (x.primary.finite j ω).2.1.1.1).2 i)
    (hη2 : ∀ ε > 0, ∀ᶠ j in atTop, ∃ (A : Set (S09.SourceLoop (x.finiteMarked j ω).1)) (B : Set (Occurrence (x.sphere ω).1.1.2)) (e : A ≃ B),
      (∀ i : A, dLoop (loopOf (η j i.val)) (occurrenceLoop (e i).val) < ε) ∧ ∀ i, i ∉ A → (loopOf (η j i)).diameter ≤ ε)
    {a : S12.Address} (ha : Positive (surfaceInput x ω) a) (ℓ : ∀ j, S09.SourceLoop (x.finiteMarked j ω).1) :
    (∃ i D, RingOf (surfaceInput x ω) a i D) ∧
    ∀ (V : Ultrafilter ℕ), (V : Filter ℕ) ≤ atTop → (∀ᶠ j in (V : Filter ℕ), RingAt x ω a j (ℓ j)) →
      ∀ o : Occurrence (x.sphere ω).1.1.2, Tendsto (fun j => loopOf (η j (ℓ j))) V (𝓝 (occurrenceLoop o)) →
        ∃ D, RingOf (surfaceInput x ω) a o D := by
  obtain ⟨h1, h2, v, hv1, hv2, -⟩ := id ha
  have hv := node_of hv1
  obtain ⟨i, hiℓ, B, hcen⟩ := ring_barrier H hη1 hη2 h1 h2 hv hv2 ℓ
  have hKc : IsClosed (rawCore (surfaceInput x ω) a) := isClosed_iInter fun _ => isClosed_closure
  have hmass := core_mass H.fine H.spatial H.upper (fun a => isClosed_iInter fun _ => isClosed_closure) a
  have key : ∀ (V : Ultrafilter ℕ), (V : Filter ℕ) ≤ atTop → ∀ o : Occurrence (x.sphere ω).1.1.2,
      Tendsto (fun j => loopOf (η j (i j))) V (𝓝 (occurrenceLoop o)) → ∃ D, RingOf (surfaceInput x ω) a o D := by
    intro V hV o ho
    obtain ⟨⟨hs, hi⟩, h0⟩ := H.sphere.loops o
    obtain ⟨b, hb⟩ := barrier_side B hV hs hi ho hKc (fun hsub => hmass.ne' (measure_mono_null hsub h0))
      (fun y hy => far_of_upper (H.upper a) hy) (fun y ε hε => by
        filter_upwards [H.fine.full a] with j ⟨c, hc, _⟩
        obtain ⟨q, rfl⟩ := (x.primary.placement ω j).surjective y
        obtain ⟨t, ht⟩ := flags_cover _ q
        refine ⟨_, ?_, by rwa [dist_self]⟩
        by_cases h : range (ST1.flagInclusion (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val t) ⊆ c.disk.cell
        · left
          show _ ∈ finitePrimaryCell x.primary ω j a
          unfold finitePrimaryCell; rw [hc]
          exact mem_image_of_mem _ (h ht)
        · right
          exact mem_image_of_mem _ (mem_iUnion₂.2 ⟨t, ⟨c, hc, h⟩, ht⟩))
    have hT := P495.sideDomains_twoSides hs hi
    have hopen := P495.sideDomain_open hs hi b
    refine ⟨S08.sideDomain (occurrenceLoop o) b, ha, ?_, hb, ?_⟩
    · cases b with
      | true => exact ⟨_, hi, rfl⟩
      | false =>
        obtain ⟨q, hq⟩ := hT.connA.nonempty
        have hq' : q ∈ (occurrenceLoop o).traceᶜ := by rw [← hT.union]; exact .inl hq
        exact ⟨q, hq', (hT.compA hq).symm⟩
    · refine disjoint_left.2 fun p hp hpc => ?_
      refine disjoint_left.1 (Barrier.disjoint B) (interior_maximal (hb ▸ subset_closure) hopen hp) ?_
      refine mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨j, ⟨o', ho', hd⟩, hj⟩ := ((hcen p hpc ε hε).and (eventually_ge_atTop k)).exists
      exact ⟨o', mem_iUnion₂.2 ⟨j, hj, ho'⟩, by rwa [dist_comm]⟩
  constructor
  · let V : Ultrafilter ℕ := Ultrafilter.of atTop
    have hV : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    rcases loop_limits (y := (x.sphere ω).1) (η := η) hη2 i V hV with h | ⟨o, ho⟩
    · refine absurd h (barrier_big B hV fun hsub => hmass.ne' ?_)
      rcases hsub.eq_empty_or_singleton with e | ⟨z, e⟩
      · rw [e]; exact measure_empty
      · rw [e]; exact H.sphere.no_atoms z
    · obtain ⟨D, hD⟩ := key V hV o ho
      exact ⟨o, D, hD⟩
  · intro V hV hr o ho
    refine key V hV o (ho.congr' ?_)
    exact hr.mono fun j hj => congrArg (fun l => loopOf (η j l)) (hiℓ j hj).symm

/-- **CoresAreSides.** -/
theorem coresAreSides (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1)
    (h9 : CriticalFK.S08.P5_9) : CoresAreSides := by
  intro Ω _ x hx
  filter_upwards [sound_ae h1 h3 hC h9 hx] with ω H a ha
  obtain ⟨-, -, -, ⟨η, hη1, hη2⟩, -⟩ := H.spatial
  exact (core_side H hη1 (fun ε hε => (hη2 ε hε).mono fun j ⟨A', B', e, h3, h4, _⟩ => ⟨A', B', e, fun i => (h3 i).1, h4⟩) ha
    fun j => (markedLoop (x.primary.finite j ω)).loop).1

end CriticalFK.P1761
#print axioms CriticalFK.P1761.core_mass
#print axioms CriticalFK.P1761.coresAreSides

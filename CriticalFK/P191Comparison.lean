import CriticalFK.P191Presentation
import CriticalFK.S09StatementsSpatial
import CriticalFK.P192Count
import CriticalFK.P186Area
import CriticalFK.P84Area
import CriticalFK.P191AreaMarks

/-! The deterministic half of the marked comparison: a marked presentation gives one placement for
area, all loops, the central loop with its two sides, and the three marks. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P191
open S09

instance placed_probability (x : FiniteSample) (H : Source x ≃ₜ ST3.Sphere) :
    IsProbabilityMeasure (placedArea x H) :=
  (Measure.isProbabilityMeasure_map_iff H.continuous.measurable.aemeasurable).2 inferInstance

theorem placed_apply (x : FiniteSample) (H : Source x ≃ₜ ST3.Sphere) (S : Set (Source x)) :
    placedArea x H (H '' S) = ST1.area (ST1.representative x.2.1).1.val S := by
  rw [placedArea, H.measurableEmbedding.map_apply, H.injective.preimage_image]

/-- Weak convergence of the placed areas, from matched cells. -/
theorem area_transfer {x : ℕ → FiniteSample} {p : ComparisonPresentation x}
    {H : ∀ n, Source (x n) ≃ₜ ST3.Sphere} (hS : SpatialComparison p.data (fun n a => H n a))
    {ν : Measure ST3.Sphere} [IsProbabilityMeasure ν] (h : CellAreas p ν) :
    FiniteWeakly (fun n => placedArea (x n) (H n)) ν := by
  obtain ⟨C, A, hC, hA, h⟩ := h
  let e : List ℕ ≃ ℕ := Denumerable.eqv (List ℕ)
  refine P186.WeakAreaTransfer_of ST3.Sphere (fun n => placedArea (x n) (H n)) ν
    (fun _ => inferInstance) inferInstance (by simp) (fun i => C (e.symm i))
    (fun n i => H n '' A n (e.symm i))
    (fun n i => (H n).measurableEmbedding.measurableSet_image.2 (hA n _).1) fun ε hε η hη => ?_
  obtain ⟨J, h1, h2, h3, h4, h5⟩ := h ε hε η hη
  have hmem {i : ℕ} (hi : i ∈ J.map e.toEmbedding) : e.symm i ∈ J := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
    simpa using ha
  refine ⟨J.map e.toEmbedding, ⟨fun i hi => h1 _ (hmem hi), ?_, ?_⟩, fun n => ?_, fun i hi => ?_,
    fun δ hδ => ?_⟩
  · intro i hi j hj hij
    exact h2 (hmem hi) (hmem hj) (e.symm.injective.ne hij)
  · have : (⋃ i ∈ J.map e.toEmbedding, C (e.symm i)) = ⋃ a ∈ J, C a := by
      ext z
      simp only [mem_iUnion, Finset.mem_map_equiv, exists_prop]
      exact ⟨fun ⟨i, h, hz⟩ => ⟨_, h, hz⟩, fun ⟨a, h, hz⟩ => ⟨e a, by simpa using h, by simpa using hz⟩⟩
    rw [this]; exact h3
  · intro i hi j hj hij
    exact (disjoint_image_iff (H n).injective).2 (h4 n (hmem hi) (hmem hj) (e.symm.injective.ne hij))
  · simp_rw [placed_apply]
    exact h5 _ (hmem hi)
  · have hf : ∀ᶠ n in atTop, ∀ a ∈ J, ∀ z ∈ p.data.cells n a,
        ∃ w ∈ p.data.limitCell a, dist (H n z) w < δ / 2 :=
      (Finset.eventually_all J).2 fun a _ => hS.2.1 a (δ / 2) (half_pos hδ)
    filter_upwards [hf] with n hn i hi z hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨v, hv, hd⟩ := hn _ (hmem hi) w ((hA n _).2 hw)
    obtain ⟨u, hu, hvu⟩ := Metric.mem_closure_iff.1 ((hC _).2 hv) (δ / 2) (half_pos hδ)
    exact ⟨u, hu, (dist_triangle _ v _).trans_lt (by linarith)⟩

theorem trace_open_plane : IsOpen {η : ST3.Loop | (OnePoint.infty : ST3.Sphere) ∉ η.trace} := by
  have h := P170.isOpen_miss (isCompact_singleton (x := (OnePoint.infty : ST3.Sphere)))
  convert h using 1
  ext η
  simp

/-- Both sides of convergent loops have convergent areas: the sides are open, and the limiting
loop has no area. -/
theorem side_areas {μ : ℕ → Measure ST3.Sphere} {ν : Measure ST3.Sphere}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν] (hw : FiniteWeakly μ ν)
    {ζ : ℕ → ST3.Loop} {η : ST3.Loop} (hζ : ∀ n, (ζ n).IsSimple) (hη : η.IsSimple)
    (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace) (h0 : ν η.trace = 0)
    (hl : Tendsto ζ atTop (𝓝 η)) (s : Bool) :
    Tendsto (fun n => (μ n (S08.sideDomain (ζ n) s)).toReal) atTop
      (𝓝 ((ν (S08.sideDomain η s)).toReal)) := by
  have hop (θ : P192.JordanLoop) (t : Bool) : IsOpen (S08.sideDomain θ.val t) :=
    (P192.isOpen_jordan_side t).preimage (continuous_const.prodMk continuous_id)
  have hinf : ∀ᶠ n in atTop, (OnePoint.infty : ST3.Sphere) ∉ (ζ n).trace :=
    hl.eventually (trace_open_plane.mem_nhds hi)
  -- lower bounds on both sides
  have low (t : Bool) {d : ℝ≥0∞} (hd : d < ν (S08.sideDomain η t)) :
      ∀ᶠ n in atTop, d < μ n (S08.sideDomain (ζ n) t) := by
    obtain ⟨ε, hε, he⟩ := P192.open_mass_lower hw (fun θ : P192.JordanLoop => S08.sideDomain θ.val t)
      (P192.isOpen_jordan_side t) ⟨η, hη, hi⟩ hd
    filter_upwards [he, hinf, hl.eventually (Metric.ball_mem_nhds η hε)] with n h1 h2 h3
    exact h1 ⟨ζ n, hζ n, h2⟩ h3
  have total : ν (S08.sideDomain η s) + ν (S08.sideDomain η (!s)) = 1 := by
    rw [← measure_union (P192.sides_disjoint η s) (hop ⟨η, hη, hi⟩ (!s)).measurableSet]
    refine (prob_compl_eq_zero_iff ((hop ⟨η, hη, hi⟩ s).measurableSet.union
      (hop ⟨η, hη, hi⟩ (!s)).measurableSet)).1 ?_
    exact measure_mono_null (P192.sides_cover η s) h0
  have bound : ∀ᶠ n in atTop, μ n (S08.sideDomain (ζ n) s) + μ n (S08.sideDomain (ζ n) (!s)) ≤ 1 := by
    filter_upwards [hinf] with n hn
    rw [← measure_union (P192.sides_disjoint (ζ n) s) (hop ⟨ζ n, hζ n, hn⟩ (!s)).measurableSet]
    exact prob_le_one
  refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ?_
  rw [tendsto_order]
  refine ⟨fun d hd => low s hd, fun d hd => ?_⟩
  have hf : ν (S08.sideDomain η s) ≠ ⊤ := measure_ne_top _ _
  have h1 : ν (S08.sideDomain η (!s)) = 1 - ν (S08.sideDomain η s) :=
    ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top (by rw [add_comm]; exact total)
  rcases le_or_gt d 1 with hd1 | hd1
  · have h2 : 1 - d < ν (S08.sideDomain η (!s)) := by
      rw [h1]
      have h3 : 1 - d ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
      refine lt_tsub_iff_right.2 ((ENNReal.add_lt_add_left h3 hd).trans_eq ?_)
      exact tsub_add_cancel_of_le hd1
    filter_upwards [low (!s) h2, bound] with n h3 h4
    by_contra hc
    have h5 : d + μ n (S08.sideDomain (ζ n) (!s)) ≤ 1 := (add_le_add_left (not_lt.1 hc) _).trans h4
    exact absurd (ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top hd1) h5)
      (not_le.2 h3)
  · exact Eventually.of_forall fun n => prob_le_one.trans_lt hd1

/-- **One placement for everything.** -/
theorem comparison_of_presentation (h1 : CriticalFK.S09.U5_16b) (h2 : CriticalFK.S09.P5_16)
    {x : ℕ → FiniteMarked} {y : SphereMarked} (hy : RegularLoop y)
    (h : MarkedPresentation x y) : MarkedComparison x y := by
  obtain ⟨p, hp, hA, hM, ⟨r, hr, i, hi, him⟩, hF⟩ := h
  obtain ⟨c1, c2, -, -, -⟩ := h1 _ p hp
  obtain ⟨H, P1, P2, P3, P4, P5⟩ := h2 _ p hp
  let G : ∀ n, C(Source (x n).1, ST3.Sphere) := fun n => ⟨comparisonMaps p n, c1 n⟩
  have hR := hr G fun _ _ => rfl
  obtain ⟨R1, -, R3, -⟩ := id hR
  have : IsProbabilityMeasure (y.1.1.1.2 : Measure ST3.Sphere) := inferInstance
  have hw := area_transfer P4 hA
  let η : ℕ → ST3.ParametrizedLoop := fun n => ⟨fun t => H n (r.tour n (x n).2.1 t), by fun_prop⟩
  have hη : ∀ n, Function.Injective (η n) := fun n => (H n).injective.comp (R1 n _).1
  have near : ∀ ε > 0, ∀ᶠ n in atTop, ∀ a : Source (x n).1, dist (H n a) (G n a) < ε := fun ε hε =>
    eventually_atTop.2 (P2 ε hε)
  have hlim' : Tendsto (fun n => ST3.loopOf (η n)) atTop (𝓝 y.2.1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [R3 i (ε / 2) (half_pos hε), him, near (ε / 2 / 2) (by linarith)]
      with n hc hn h3
    obtain ⟨c, hc, h4, -⟩ := hc
    obtain rfl : (x n).2.1 = c := Option.some.inj (hn.symm.trans hc)
    rw [hi] at h4
    have h5 : ST3.dLoop (ST3.loopOf (η n)) (ST3.loopOf ((G n).comp (r.tour n (x n).2.1))) ≤ ε / 2 / 2 := by
      rw [ST3.dLoop_loopOf]
      refine (P12.frechet_le_dist _ _).trans ((ContinuousMap.dist_le (by linarith)).2 fun t => ?_)
      exact (h3 (r.tour n (x n).2.1 t)).le
    have h6 := ST3.dLoop_properties.2.2.1 (ST3.loopOf (η n))
      (ST3.loopOf ((G n).comp (r.tour n (x n).2.1))) y.2.1
    change ST3.dLoop _ _ < ε
    linarith
  have hlim : Tendsto (fun n => ST3.dLoop (ST3.loopOf (η n)) y.2.1) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hlim'
  have hdeg : Tendsto (fun n => (markedDegree (x n) : ℝ) / S03.B (x n).1.1) atTop
      (𝓝 (intrinsicLength y.1.1.1 y.2.1)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [R3 i ε hε, him] with n hc hn
    obtain ⟨c, hc, -, hb, hd⟩ := hc
    obtain rfl : (x n).2.1 = c := Option.some.inj (hn.symm.trans hc)
    rw [Real.dist_eq, markedDegree, ← hi]
    split_ifs
    · exact hd
    · exact hb
  refine ⟨H, η, P1, P3, hw, P5 y.1 G (fun _ _ => rfl) r hR, fun n => ⟨hη n, ?_⟩, hlim, ?_, ?_, hF, hdeg⟩
  · change Set.range (H n ∘ r.tour n (x n).2.1) = _
    rw [Set.range_comp, (R1 n _).2]
  · exact fun side => side_areas hw (fun n => ⟨η n, rfl, hη n⟩) hy.1 hy.2.1 hy.2.2 hlim' side
  · intro j
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hM j (ε / 3) (by linarith), near (ε / 3) (by linarith),
      eventually_atTop.2 (c2 (ε / 3) (by linarith))] with n h3 h4 h5
    obtain ⟨u, hu⟩ := hp.2.2.2.1 n ((x n).1.2.2.val j)
    have e1 := h4 ((x n).1.2.2.val j)
    have e2 := h5 u
    rw [hu] at e2
    have e3 := h3 u hu
    have e4 := dist_triangle4 (H n ((x n).1.2.2.val j)) (G n ((x n).1.2.2.val j)) (p.quotient u) (y.1.2 j)
    have e5 : dist (G n ((x n).1.2.2.val j)) (p.quotient u) < ε / 3 := e2
    linarith

#print axioms comparison_of_presentation
end CriticalFK.P191

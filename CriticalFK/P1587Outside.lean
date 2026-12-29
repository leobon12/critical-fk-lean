import CriticalFK.P1587Connected
import CriticalFK.P1587Barrier
import CriticalFK.P1587Descend
import CriticalFK.P1672
import CriticalFK.P1673
import CriticalFK.P1335Final
import CriticalFK.P192Limit
import CriticalFK.P209Loops

/-! P1587: `OutsideStaysOut`. The loops of the rings around the finite cells are a barrier (`P1587Barrier`): they converge along
every ultrafilter by the comparison of all loops, and the central loop gives two distant points outside. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P1587
open I01 S03 S08 ST3 P84

theorem flags_cover {n : ℕ+} (M : ST1.Decorated n) (q : ST1.FlagSphere M.1.val) :
    ∃ t, q ∈ range (ST1.flagInclusion M.1.val t) := by
  obtain ⟨⟨t, p⟩, rfl⟩ := Quotient.exists_rep q
  exact ⟨t, p, rfl⟩

theorem flag_closed {n : ℕ+} (M : ST1.Decorated n) (t : ST1.Flag n) : IsClosed (range (ST1.flagInclusion M.1.val t)) :=
  (isCompact_range (inclusion_continuous _ t)).isClosed

/-- **The finite barrier.** A connected set which meets the cell and a flag outside meets a flag of the loop. -/
theorem finite_barrier {x : PalmSample} {a : S12.Address} {c} (hc : finiteCaller x a = some c)
    {L : ST1.Interface (ST1.representative x.2.1.1.1).1.val (ST1.representative x.2.1.1.1).2} (H : Ringed c.disk L)
    {S : Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val)} (hS : IsPreconnected S) (h1 : (S ∩ c.disk.cell).Nonempty)
    (h2 : (S ∩ flagsOutside x a).Nonempty) :
    ∃ y ∈ S, ∃ u, comp (ST1.representative x.2.1.1.1) u = L ∧ y ∈ range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val u) := by
  let M := ST1.representative x.2.1.1.1
  let A : Set (ST1.FlagSphere M.1.val) := ⋃ t : {t : ST1.Flag (ST4.size x.1) // range (ST1.flagInclusion M.1.val t) ⊆ c.disk.cell},
    range (ST1.flagInclusion M.1.val t.1)
  let B : Set (ST1.FlagSphere M.1.val) := ⋃ t : {t : ST1.Flag (ST4.size x.1) // ¬ range (ST1.flagInclusion M.1.val t) ⊆ c.disk.cell},
    range (ST1.flagInclusion M.1.val t.1)
  have hA : IsClosed A := isClosed_iUnion_of_finite fun t => flag_closed M _
  have hB : IsClosed B := isClosed_iUnion_of_finite fun t => flag_closed M _
  have hAB : S ⊆ A ∪ B := fun q _ => by
    obtain ⟨t, ht⟩ := flags_cover M q
    by_cases h : range (ST1.flagInclusion M.1.val t) ⊆ c.disk.cell
    · exact .inl (mem_iUnion.2 ⟨⟨t, h⟩, ht⟩)
    · exact .inr (mem_iUnion.2 ⟨⟨t, h⟩, ht⟩)
  have hSB : (S ∩ B).Nonempty := by
    obtain ⟨q, hq, hq'⟩ := h2
    obtain ⟨t, ht⟩ := mem_iUnion.1 hq'
    obtain ⟨⟨c', hc', hn⟩, ht⟩ := mem_iUnion.1 ht
    cases hc.symm.trans hc'
    exact ⟨q, hq, mem_iUnion.2 ⟨⟨t, hn⟩, ht⟩⟩
  -- a common point of the cell and the outside
  obtain ⟨y, hyS, hyC, t, hn, hyt⟩ : ∃ y ∈ S, y ∈ c.disk.cell ∧ ∃ t, ¬ range (ST1.flagInclusion M.1.val t) ⊆ c.disk.cell ∧
      y ∈ range (ST1.flagInclusion M.1.val t) := by
    by_cases hSA : (S ∩ A).Nonempty
    · obtain ⟨y, hy, hyA, hyB⟩ := isPreconnected_closed_iff.1 hS A B hA hB hAB hSA hSB
      obtain ⟨t, ht⟩ := mem_iUnion.1 hyA
      obtain ⟨t', ht'⟩ := mem_iUnion.1 hyB
      exact ⟨y, hy, t.2 ht, t'.1, t'.2, ht'⟩
    · obtain ⟨y, hy, hyC⟩ := h1
      have hyB : y ∈ B := (hAB hy).resolve_left fun h => hSA ⟨y, hy, h⟩
      obtain ⟨t', ht'⟩ := mem_iUnion.1 hyB
      exact ⟨y, hy, hyC, t'.1, t'.2, ht'⟩
  obtain ⟨u, hu, hyu⟩ := H.touch hn hyt hyC
  exact ⟨y, hyS, u, hu, hyu⟩

/-- The central loop is outside. -/
theorem central_outside {x : PalmSample} {a : S12.Address} {c} (hc : finiteCaller x a = some c)
    {L : ST1.Interface (ST1.representative x.2.1.1.1).1.val (ST1.representative x.2.1.1.1).2} (H : Ringed c.disk L) :
    ST1.interfaceTrace (ST1.representative x.2.1.1.1).1.val (ST1.representative x.2.1.1.1).2 (markedLoop x).loop ⊆
      flagsOutside x a := by
  intro y hy
  have h1 := disjoint_left.1 (H.disjoint_of fun d t hd => central_off hc hd) hy
  obtain ⟨t, -, s, rfl⟩ := hy
  exact mem_iUnion₂.2 ⟨t, ⟨c, hc, fun h => h1 (h ⟨_, rfl⟩)⟩, _, rfl⟩

/-- Loops which converge come near every point of the limit. -/
theorem near_limit {T : ℕ → Loop} {L : Loop} {F : Filter ℕ} (h : Tendsto (fun j => dLoop (T j) L) F (𝓝 0)) {p : ST3.Sphere}
    (hp : p ∈ L.trace) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in F, ∃ o ∈ (T j).trace, dist o p < ε := by
  filter_upwards [h.eventually_lt_const hε] with j hj
  obtain ⟨e, he⟩ := P12.frechet_exists_lt hj
  obtain ⟨u, rfl⟩ := hp
  refine ⟨_, ⟨e.symm u, rfl⟩, ?_⟩
  have := (ContinuousMap.dist_apply_le_dist (f := Quot.out (T j)) (g := P12.reparam (Quot.out L) e) (e.symm u)).trans_lt he
  simpa [P12.reparam] using this

/-- **Loops of a comparison are small or converge, along every ultrafilter.** -/
theorem loop_limits {x : ℕ → S09.FiniteSample} {y : S09.SphereSample} {η : ∀ j, S09.SourceLoop (x j) → ParametrizedLoop}
    (hη : ∀ ε > 0, ∀ᶠ j in atTop, ∃ (A : Set (S09.SourceLoop (x j))) (B : Set (Occurrence y.1.2)) (e : A ≃ B),
      (∀ i : A, dLoop (loopOf (η j i.val)) (occurrenceLoop (e i).val) < ε) ∧ ∀ i, i ∉ A → (loopOf (η j i)).diameter ≤ ε)
    (i : ∀ j, S09.SourceLoop (x j)) (V : Ultrafilter ℕ) (hV : (V : Filter ℕ) ≤ atTop) :
    (∀ ε > 0, ∀ᶠ j in (V : Filter ℕ), (loopOf (η j (i j))).diameter ≤ ε) ∨
      ∃ o : Occurrence y.1.2, Tendsto (fun j => loopOf (η j (i j))) V (𝓝 (occurrenceLoop o)) := by
  by_cases hs : ∀ ε > 0, ∀ᶠ j in (V : Filter ℕ), (loopOf (η j (i j))).diameter ≤ ε
  · exact .inl hs
  right
  push Not at hs
  obtain ⟨κ, hκ, hs⟩ := hs
  have hbig : ∀ᶠ j in (V : Filter ℕ), κ < (loopOf (η j (i j))).diameter := hs
  have hfin := finite_large_occurrences y.1.2 (κ/2) (half_pos hκ)
  have hmatch : ∀ ε > 0, ∀ᶠ j in (V : Filter ℕ), ∃ o ∈ {o : Occurrence y.1.2 | κ/2 < (occurrenceLoop o).diameter},
      dLoop (loopOf (η j (i j))) (occurrenceLoop o) < ε := fun ε hε => by
    filter_upwards [(hη (min ε (κ/4)) (lt_min hε (by positivity))).filter_mono hV, hbig] with j ⟨A', B', e, h1, h2⟩ h3
    have hA : i j ∈ A' := by
      by_contra h
      have := (h2 _ h).trans (min_le_right _ _)
      linarith
    have h4 := h1 ⟨i j, hA⟩
    refine ⟨(e ⟨i j, hA⟩).val, ?_, h4.trans_le (min_le_left _ _)⟩
    have h5 := (abs_le.1 (diameter_lipschitz (loopOf (η j (i j))) (occurrenceLoop (e ⟨i j, hA⟩).val))).2
    have h6 := h4.trans_le (min_le_right _ _)
    change κ/2 < (occurrenceLoop (e ⟨i j, hA⟩).val).diameter
    linarith
  -- one occurrence for all accuracies
  by_contra hno
  push Not at hno
  have hbad : ∀ o ∈ {o : Occurrence y.1.2 | κ/2 < (occurrenceLoop o).diameter}, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ᶠ j in (V : Filter ℕ), ¬ dLoop (loopOf (η j (i j))) (occurrenceLoop o) < δ := fun o _ => by
    have h1 : ∃ δ > 0, ¬ ∀ᶠ j in (V : Filter ℕ), dLoop (loopOf (η j (i j))) (occurrenceLoop o) < δ := by
      by_contra h
      push Not at h
      exact hno o (Metric.tendsto_nhds.2 h)
    obtain ⟨δ, hδ, h1⟩ := h1
    filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ'
    exact (Ultrafilter.eventually_not.2 h1).mono fun j hj h => hj (h.trans hδ'.2)
  obtain ⟨δ, h1, hδ⟩ := (((eventually_all_finite hfin).2 hbad).and self_mem_nhdsWithin).exists
  obtain ⟨j, ⟨o, ho, h2⟩, h3⟩ := ((hmatch δ hδ).and ((eventually_all_finite hfin).2 h1)).exists
  exact h3 o ho h2

/-- **Outside flags stay outside, at one sample.** -/
theorem outside_at {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} (H : Fine x.primary ω)
    (hbit : ∀ j, (x.primary.finite j ω).2.2.2 = false)
    (hfill : ∀ a, ∀ z ∈ rawCore (surfaceInput x ω) a, ∀ ε > 0,
      ∀ᶠ j in atTop, ∃ w ∈ finitePrimaryCell x.primary ω j a, dist z w < ε)
    (hl : ∀ a, Tendsto (fun j => finitePrimary (x.primary.finite j ω) (x.primary.scale j)
      (pairAreaUnit (x.primary.scale j)) a) atTop (𝓝 ((x.primary.limit ω).tree a)))
    (hsp : x.SpatialComparison ω) (hg : P192.GoodSphere (x.sphere ω).1)
    (hm : ∃ i : Occurrence (x.sphere ω).1.1.2, occurrenceLoop i = (x.sphere ω).2.1)
    {a : S12.Address} {v : S12.PrimaryNode} (h1 : a ≠ []) (h2 : a ≠ [0]) (hv : (x.primary.limit ω).tree a = .inr v)
    (hpos : v.2.1 = true) : Disjoint (interior (rawCore (surfaceInput x ω) a))
      (spatialUpperLimit fun j => x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a) := by
  obtain ⟨-, hmesh, -, ⟨η, hη1, hη2⟩, -, ⟨ζ, hζ1, hζ2⟩, -⟩ := hsp
  let Q : ∀ j, ST1.Interface (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val
      (ST1.representative (x.primary.finite j ω).2.1.1.1).2 → Prop := fun j L =>
    ∃ c, finiteCaller (x.primary.finite j ω) a = some c ∧ Ringed c.disk L
  have hQ : ∀ᶠ j in atTop, ∃ L, Q j L := by
    filter_upwards [H.full a, signs_ev hv (hl a)] with j ⟨c, hc, hp⟩ hs
    obtain ⟨L, hL⟩ := caller_ringed (hbit j) h1 h2 hc ((hs c hc).1.trans hpos) hp
    exact ⟨L, c, hc, hL⟩
  let i : ∀ j, S09.SourceLoop (x.finiteMarked j ω).1 := fun j =>
    if h : ∃ L, Q j L then h.choose else (markedLoop (x.primary.finite j ω)).loop
  have hi : ∀ᶠ j in atTop, Q j (i j) := hQ.mono fun j h => by
    have e : i j = h.choose := dite_eq_left h
    rw [e]; exact h.choose_spec
  have hcell : ∀ {j c}, finiteCaller (x.primary.finite j ω) a = some c →
      finitePrimaryCell x.primary ω j a = x.primary.placement ω j '' c.disk.cell := fun hc => by
    unfold finitePrimaryCell; rw [hc]
  have hT : ∀ j, (loopOf (η j (i j))).trace = x.primary.placement ω j '' ST1.interfaceTrace
      (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val (ST1.representative (x.primary.finite j ω).2.1.1.1).2 (i j) :=
    fun j => (trace_loopOf _).trans (hη1 j (i j)).2
  refine Barrier.disjoint (W := fun j => finitePrimaryCell x.primary ω j a) (T := fun j => loopOf (η j (i j))) ?_
  constructor
  · intro y hy ε hε
    exact (hfill a y hy ε hε).mono fun j ⟨w, hw, hd⟩ => ⟨w, hw, by rwa [dist_comm]⟩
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
    rcases loop_limits (y := (x.sphere ω).1) (η := η) (fun ε hε => (hη2 ε hε).mono fun j ⟨A', B', e, h3, h4, _⟩ =>
      ⟨A', B', e, fun i => (h3 i).1, h4⟩) i V hV with h | ⟨o, ho⟩
    · exact .inl h
    · exact .inr ⟨_, (hg.loops o).1.1, (hg.loops o).1.2, ho⟩
  · obtain ⟨o, ho⟩ := hm
    obtain ⟨p, hp, q, hq, hpq⟩ := P209.simple_trace_nontrivial (ho ▸ (hg.loops o).1.1)
    refine ⟨p, q, hpq, fun ε hε => ?_⟩
    filter_upwards [hi, near_limit hζ2 hp hε, near_limit hζ2 hq hε] with j ⟨c, hc, hL⟩ ⟨o1, h3, h4⟩ ⟨o2, h5, h6⟩
    have hsub : (loopOf (ζ j)).trace ⊆ x.primary.placement ω j '' flagsOutside (x.primary.finite j ω) a := by
      rw [trace_loopOf, (hζ1 j).2]
      exact image_mono (central_outside hc hL)
    exact ⟨⟨o1, hsub h3, h4⟩, o2, hsub h5, h6⟩

/-- **Outside flags stay outside.** -/
theorem outsideStaysOut (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1)
    (h9 : CriticalFK.S08.P5_9) : OutsideStaysOut := by
  intro Ω _ x hx
  have hp : IsMarkedPrimaryExtraction x.primary := P599.marked_of_surface .free x hx
  filter_upwards [fine_ae h1 h3 hp, P1335.bit_ae hp, core_fill hp.1, hp.1.2.2.2.2.2.2.2.1, hx.1.2.2.2.2.2,
    P1672.sphere_ae hx (P192.goodSphere_ae hC h9), P1673.ae_sphere hx P192.marked_is_loop] with
    ω H hbit hfill hl hsp hg hm a v ha ha' hv hpos _
  exact outside_at H hbit hfill (fun a => (hl a).2.2.2) hsp hg.1 hm ha ha' hv hpos

end CriticalFK.P1587
#print axioms CriticalFK.P1587.outsideStaysOut

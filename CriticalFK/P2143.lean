import CriticalFK.P2143Place
import CriticalFK.P2046Plan

/-! P2143: `P2046.Gap6`. At almost every sample with its marks on a stable chart the finite maps form a run, so every entry of the block which is there has a
place in the primary tree (`placed_of`), and its look has fine tables (`Placed.ready`, `table_exists`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2143
open S08 I01 P1153 P1856 P2046
open P1822 (entryAt limitCell)

/-- The places in the look are the places of the limit cells. -/
theorem places_seen (C : Case) (e : ℕ) (s : C.Ω × MosaicMarks) {a l : S12.Address}
    (h : ∀ᶠ j in atTop, entryAt C.c C.b e a (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 = finiteCaller (C.x.primary.finite j s.1) l) {i : ℕ}
    (hi : (Case.look C e s).2.2 a i = true) :
    (((gaugeMap C.g (C.x.sphere s.1).1).trans C.move.symm) '' limitCell C.x s.1 l ∩ ballUnion i).Nonempty := by
  change P1625.movedPlaces C.z C.a (blockPlaces C.g C.x C.c C.b s) (Encodable.encode (Sum.inl (e, a) : RefineCode)) i = true at hi
  rw [P1625.moved_chart_places C.z C.moves] at hi
  have hr : refineCode (Encodable.encode (Sum.inl (e, a) : RefineCode)) = .inl (e, a) := by unfold refineCode; rw [Encodable.encodek]; rfl
  have h1 := of_decide_eq_true hi
  rw [hr, P591.gaugePlacement_image, ← C.move_eq] at h1
  have h2 : (spatialUpperLimit fun j => C.x.primary.placement s.1 j '' refinedCell C.c C.b (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (.inl (e, a))) =
      limitCell C.x s.1 l := by
    refine P1587.upper_congr (h.mono fun j hj => ?_)
    change _ '' ((entryAt C.c C.b e a (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2).map (·.disk.cell)).getD ∅ = _
    rw [hj]
    unfold finitePrimaryCell
    cases finiteCaller (C.x.primary.finite j s.1) l with
    | none => exact image_empty _
    | some d => rfl
  rw [h2] at h1
  have h3 : ((gaugeMap C.g (C.x.sphere s.1).1).trans C.move.symm) '' limitCell C.x s.1 l =
      C.move ⁻¹' (gaugeMap C.g (C.x.sphere s.1).1 '' limitCell C.x s.1 l) := by
    refine (image_comp C.move.symm (gaugeMap C.g (C.x.sphere s.1).1) _).trans ?_
    exact C.move.symm.toEquiv.image_eq_preimage_symm _
  rw [h3]; exact h1

/-- At one sample. -/
theorem table_at (C : Case) (e n : ℕ) (s : C.Ω × MosaicMarks) (S : Sample C.x.primary s.1)
    (g : P1469.Strong C.c C.x.primary.scale (fun j => C.x.primary.finite j s.1) (C.x.primary.limit s.1).tree s.2)
    (hR : P1471.Rope C.c C.x.primary.scale (fun j => C.x.primary.finite j s.1) (C.x.primary.limit s.1).tree s.2)
    (hcut : Tendsto (fun j => finiteChartCut C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2) atTop (𝓝 (C.L.cut C.c s)))
    (h0 : (Case.look C e s).2.1 [] ≠ .inl ()) :
    ∃ h, Shown h (Case.look C e s) ∧ ∀ r ∈ h, ∀ B ∈ r.2.2, (4 * B.2.2 : ℝ) ≤ 1 / (n + 1) := by
  obtain ⟨N, -, r⟩ := P1772.late_run g hcut
  obtain ⟨M, hM⟩ := hR.line
  have K := hM fun j => (g.track.place _).some
  have key := placed_of (b := C.b) (i := e) r g.proper (fun hT k => by
      obtain ⟨l, v, f, θ, -, -, -, -, h5⟩ := P1471.term_stand K hT
      obtain ⟨m, hm⟩ := h5 k
      refine ⟨P873.child l m, ?_⟩
      let Q : ℕ → Prop := fun j => ∃ d e', cutEntry C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (some C.b) e = some d ∧
        (callerChildren (C.x.primary.finite j s.1).2.1 d)[k]? = some e' ∧ finiteCaller (C.x.primary.finite j s.1) (P873.child l m) = some e'
      exact (P1471.shift_ev (Q := Q) N).2 ((P1471.shift_ev (Q := Q) M).1 hm))
    (fun hT => by
      rcases P1471.sweep_stand K hT with h | ⟨l, h⟩
      · let Q : ℕ → Prop := fun j => cutEntry C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (some C.b) e = none
        exact .inl ((P1471.shift_ev (Q := Q) N).2 ((P1471.shift_ev (Q := Q) M).1 h))
      · let Q : ℕ → Prop := fun j => cutEntry C.c (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 (some C.b) e =
          finiteCaller (C.x.primary.finite j s.1) l
        exact .inr ⟨l, (P1471.shift_ev (Q := Q) N).2 ((P1471.shift_ev (Q := Q) M).1 h)⟩)
  rcases key with h | ⟨L, q, θ, Q, hc⟩
  · refine absurd ((root_inl _ _).2 ?_) h0
    have h1 := P1696.entry_lim r (some C.b) e
    have h2 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ((P1696.along h).mono fun j hj => by
      beta_reduce; rw [hj]; rfl))
    rw [h2]
  · have R := (Q.normal ((C.L.cut C.c s).2.1 (some C.b) e)).ready S ((gaugeMap C.g (C.x.sphere s.1).1).trans C.move.symm)
      (e := (Case.look C e s).1) (pl := (Case.look C e s).2.2) fun a k i hi => by
        let Q' : ℕ → Prop := fun j => entryAt C.c C.b e (a ++ [k]) (C.x.primary.finite j s.1) (C.x.primary.scale j) s.2 =
          finiteCaller (C.x.primary.finite j s.1) (L (a ++ [k]))
        exact places_seen C e s ((P1471.shift_ev (Q := Q') N).1 (hc a k)) hi
    exact table_exists R (δ := 1 / ((n : ℝ) + 1)) (by positivity)

/-- **`P2046.Gap6`: fine tables exist.** No hypotheses. -/
theorem Gap6_of : CriticalFK.P2046.Gap6 := by
  rintro ⟨h1, h3, -⟩ C e n
  have hp := P599.marked_of_surface C.kind C.x C.blocks.1
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨B, -, hg, hB⟩ := P1469.good_set h1 h3 hp
  obtain ⟨ν, D, -, -, hD, dx⟩ := P1471.trees h1 h3 C.kind
  refine (ae_allCharts C.x.primary C.c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent C.x.primary C.c bound) := measurableSet_setOfPred.2
    (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable C.x.primary C.c bound j (X.finite j)))
  have up : ∀ {q : C.Ω → Prop}, (∀ᵐ ω ∂C.x.primary.law, q ω) → ∀ᵐ z ∂limitChartMeasure C.x.primary C.c bound, q z.1 :=
    fun h => ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)
  filter_upwards [P1469.whole_ae h1 h3 hp C.sep hg hB bound, (ae_allCharts C.x.primary C.c _).1 (P1772.cut_limit h1 h3 C.blocks C.sep) bound,
    up (P1772.nodes_route h1 h3 hp), up (P1471.spot_ae h1 h3 hp), ae_restrict_of_ae (P1471.knots_ae h1 h3 hp C.c (dx C.Ω C.x.primary hp).2 bound),
    ae_restrict_mem hS] with s a1 a2 a3 a4 a5 hs h0
  obtain ⟨w, hw⟩ := a1 hs
  have g := hw.strong hg X.scale
  exact table_at C e n s ⟨a4, g.fine, g.proper, ⟨g.track.scale, g.track.node, g.track.ring⟩, g.track.place, a3⟩ g
    (P1471.Knots.rope hD X.scale (a5 hs)) a2 h0

end CriticalFK.P2143
#check (CriticalFK.P2143.Gap6_of : CriticalFK.P2046.Gap6)
#print axioms CriticalFK.P2143.Gap6_of

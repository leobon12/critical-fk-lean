import CriticalFK.P2114Plan
import CriticalFK.P2082
import CriticalFK.P2148Rings

/-! P2184: **`P2114.Gap1`** (rings do not meet). The points of the ring d lie on the frontier of the cell `core v d`, for EVERY exploration D which the surface shows (`ring_frontier`); this set does not depend on D.
For almost every sample ONE exploration is good (`P2082.good_ae`), and there the frontiers are loops of one CLE_4, one loop for each address (`P2148.touch_one`, `P2082.far_loop`). Once: `P2110.rim_once`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2184
open I01 P598 P2067 P2114

variable {v : SurfaceInput} {D : K13.Data} {V : S12.Address → K13.Visit}

/-- The visit of a ring is a visit of a whole disk. -/
theorem ring_whole (F : P2036.TreeFacts v) (T : Toured v D V) {d : S12.Address} (hd : IsRing v d) : ∃ p, Whole D (V d) p := by
  rcases hd with rfl | ⟨b, n, s, τ, L, rfl, h1, c, h2, h3, -⟩
  · exact ⟨_, whole_of T.tour.blue⟩
  · exact ⟨_, enters_kid F T h1 h2 h3⟩

/-- **The ring d runs on the frontier of the cell of d**, for every exploration. -/
theorem ring_frontier (F : P2036.TreeFacts v) (T : Toured v D V) {d : S12.Address} (hd : IsRing v d) (c : ℝ) : ringPath v D V d c ∈ frontier (K13.core v d) := by
  obtain ⟨p, hw⟩ := ring_whole F T hd
  have hf := P231.fits_slot (T.shown.charts _ ((T.ready F).tour.met d))
  have hB : closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  set w := S04.boundaryLabel (K13.rim D.1 (V d).caller) (V d).touch (P1480.turnTo (turned v d) c) with hwd
  have h1 : w ∈ S04.boundaryCircle := P91.label_mem _ hw.circle _
  have h2 : w ∈ closure IGBlueprint.D := hB ▸ P1863.circle_closed h1
  have e : K13.core v d = closure ((K13.quantum D.1 (V d).caller).embed '' IGBlueprint.D) := by
    have := (T.nodes d).2.1; rwa [hw.part] at this
  rw [e, frontier, closure_closure]
  refine ⟨image_closure_subset_closure_image (K13.quantum D.1 (V d).caller).continuous_embed ⟨w, h2, rfl⟩, fun h => ?_⟩
  have h : ringPath v D V d c ∈ (K13.quantum D.1 (V d).caller).embed '' IGBlueprint.D := (fits_regular hf).subset h
  obtain ⟨u, hu, eu⟩ := h
  obtain rfl : u = w := hf.2 (subset_closure hu) h2 eu
  have k1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hu
  exact k1.ne h1

/-- The address of a ring is positive in the good exploration. -/
theorem ring_positive (G : P2082.Good (v,D) V) {d : S12.Address} (hd : IsRing v d) : (V d).positive = true := by
  rcases hd with rfl | ⟨b, n, s, τ, L, rfl, -, c, h2, h3, -⟩
  · exact G.tour.tour.blue.positive
  · have hs := G.signs (kid b n)
    rw [show P598.nodeAt v (kid b n) = some c from h2] at hs
    exact (Prod.mk.inj (Option.some.inj hs)).1.symm.trans h3

theorem ring_not_red {d : S12.Address} (hd : IsRing v d) : d ≠ [0] := by
  rcases hd with rfl | ⟨b, n, s, τ, L, rfl, -⟩
  · simp
  · exact (P1855.kid_ne b n).2

/-- **Frontiers of different rings do not meet**: a property of the surface alone. -/
theorem frontier_apart (G : P2082.Good (v,D) V) {d d' : S12.Address} (hd : IsRing v d) (hd' : IsRing v d') (hn : d ≠ d') : Disjoint (frontier (K13.core v d)) (frontier (K13.core v d')) := by
  have p := ring_positive G hd
  have p' := ring_positive G hd'
  rw [show frontier (K13.core v d) = _ from P2148.loop_frontier G p, show frontier (K13.core v d') = _ from P2148.loop_frontier G p']
  by_cases h : d = []
  · subst h
    rw [P2082.root_loop G (.inl rfl)]
    exact P2082.far_loop G p' (Ne.symm hn) (ring_not_red hd')
  by_cases h' : d' = []
  · subst h'
    rw [P2082.root_loop G (.inl rfl)]
    exact (P2082.far_loop G p h (ring_not_red hd)).symm
  exact disjoint_left.2 fun y h1 h2 => hn (P2148.touch_one G p p' h1 h2 (iff_of_false h h'))

/-- One good exploration is enough for all. -/
theorem apart_of {D₀ : K13.Data} {V₀ : S12.Address → K13.Visit} (G : P2082.Good (v,D₀) V₀) (T : Toured v D V) : Apart v D V where
  rings d d' hd hd' hn c _ c' _ e :=
    disjoint_left.1 (frontier_apart G hd hd' hn) (ring_frontier G.facts T hd c) (e ▸ ring_frontier G.facts T hd' c')
  once d hd c hc c' hc' e := by
    refine P2110.rim_once G.facts T (hd.imp id ?_) c hc c' (Ioo_subset_Icc_self hc') e
    rintro ⟨b, n, s, τ, L, h, h1, p, h2, h3, -⟩
    exact ⟨b, n, _, τ, p, h, h1, h ▸ h2, h3⟩

/-- **Rings do not meet.** -/
theorem Gap1_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P2114.Gap1 := by
  intro κ Ω _ x hx he
  filter_upwards [P2082.good_ae ⟨h53, h53', h57, mixed, dense, clock⟩ hT hC h9 h6 hs h1 h3 hx he] with ω ⟨D₀, V₀, G⟩ D V T
  exact apart_of G T

end CriticalFK.P2184
#print axioms CriticalFK.P2184.Gap1_of
#check (CriticalFK.P2184.Gap1_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S48.TreeExists →
  CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P2114.Gap1)

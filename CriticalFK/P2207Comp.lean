import CriticalFK.P2207One

/-! P2207, part 2: **what is left for one branch.** A piece of a negative jump is a component of what is left (`comp`): each point of its rim is linked with an earlier position of the contour, so it
was found before or lies on the rim of the disk. Conversely (`conv`) a component which has the tip on its rim and which the trunk leaves is such a piece: every component contains a piece, and
the later pieces lie in the component of the target (`P2037.trunk_after`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2207
open S05 (rawCut quantumClock completeAt duration PinchDisk bornRegion birthTime targetComponent rationalPoint parentTrace)
open S07 S09 P2012
open P2024 (shut)

variable {p : CutSample} {a b : S07.Side} {t s u v : ℝ≥0} {n m : ℕ} {d x e y : PinchDisk S05.D}

theorem At.isJ (S : Sound p) (A : At p a t n d x) : P489.IsJ (cutReadout 2 p) d a := by
  obtain ⟨b, h⟩ := P2192.isJ_of S.good A.off
  obtain rfl : b = a := P2192.side_inj (h.side.trans A.side.symm)
  exact h

/-- A positive piece lies off what was found before, a negative one off all what is found. -/
theorem off_hull (S : Sound p) (A : At p a t n d x) (hu : (u : ℝ≥0∞) < lf p) (h : u < t ∨ jp p a t < 0) : Disjoint (pc p a t) (hullB p u) := by
  rw [disjoint_left]
  rintro z hz (⟨v, hv, rfl⟩ | h')
  · exact A.avoid S ((ENNReal.coe_le_coe.2 hv).trans_lt hu) hz
  · obtain ⟨⟨s, b⟩, ⟨h0, h1, h2⟩, h3⟩ := mem_iUnion₂.1 h'
    dsimp only at h0 h1 h2 h3
    obtain ⟨m, e, y, B⟩ := At.of_jump S (jump_of S h0 ((ENNReal.coe_le_coe.2 h1).trans_lt hu) h2.ne')
    refine disjoint_left.1 ((A.disj B ?_).closure_right (A.isOpen S)) hz h3
    rintro ⟨rfl, rfl⟩
    rcases h with h | h
    · exact absurd h1 (not_le.2 h)
    · exact lt_asymm h h2

/-- **The rim of a negative piece** lies on the circle or on what has been found. -/
theorem rim_found (S : Sound p) (A : At p a t n d x) (hn : jp p a t < 0) {z : ℂ} (hz : z ∈ closure (pc p a t)) (hz' : z ∉ pc p a t) :
    ‖z‖ = 1 ∨ z ∈ hullB p t := by
  have hb := S.fair.lab
  have hv := hb.1
  have hJ := A.isJ S
  rw [A.shut_eq, P2192.shut_eq S.good A.off] at hz
  rw [A.set] at hz'
  obtain ⟨q, hq, rfl⟩ := hz.resolve_left hz'
  obtain ⟨r, m, i, pr, er⟩ := P2192.rim_pos hb hJ hq
  rw [A.time] at m
  have hl := A.jump.2.1
  have tipin : ∀ {c : S07.Side} {w : ℝ≥0} {r' : ℝ}, w ≤ t → Tip (cutReadout 2 p) w c r' → branchPoint (cutReadout 2 p) c r' ∈ hullB p t := fun hw h => by
    rw [tip_pt hb h]; exact mem_trunk hw
  rw [← er]
  rcases m.1.eq_or_lt with h1 | h1
  · exact Or.inr (tipin le_rfl ⟨hl, .inl h1.symm⟩)
  rcases m.2.eq_or_lt with h2 | h2
  · exact Or.inr (tipin le_rfl ⟨hl, .inr h2⟩)
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hv A.jump
  have eB : ht (cutReadout 2 p) a (bef (cutReadout 2 p) a t) = sideLeft (branchPath (cutReadout 2 p)) a t := (P142.height_tips (a := a) hv hl).1
  obtain ⟨k, -, k1, k2⟩ := P2193.slope hv A.jump
  have k0 := k1.2 hn
  have hr := k2 r ⟨h1.le, h2.le⟩
  have hlt : ht (cutReadout 2 p) a r < ht (cutReadout 2 p) a (bef (cutReadout 2 p) a t) := by rw [eB, hr]; nlinarith
  have hc := ht_cont hb a
  have b0 : (0 : ℝ) ≤ bef (cutReadout 2 p) a t := by linarith
  have bE : bef (cutReadout 2 p) a t ≤ en (cutReadout 2 p) a := by linarith
  obtain ⟨q0, ⟨q1, q2⟩, q3, q4⟩ := P2193.last (f := ht (cutReadout 2 p) a) (x := 0) (B := bef (cutReadout 2 p) a t) (h := ht (cutReadout 2 p) a r) b0
    (hc.mono (Icc_subset_Icc le_rfl bE)) (by rw [show ht (cutReadout 2 p) a 0 = 0 from P183.height_zero _ a]; exact pr) hlt
  have L : Lk (cutReadout 2 p) a q0 r := by
    refine ⟨⟨q1.le, by linarith⟩, i, q3, fun y hy => ?_⟩
    rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hy
    rw [q3]
    rcases hy.1.eq_or_lt with e | h3
    · rw [← e, q3]
    rcases le_or_gt y (bef (cutReadout 2 p) a t) with h4 | h4
    · exact (q4 y ⟨h3, h4⟩).le
    · rw [hr, k2 y ⟨h4.le, hy.2.trans h2.le⟩]
      nlinarith [hy.2]
  rw [← L.pt hb]
  rcases le_or_gt q0 1 with g | g
  · left
    rw [P489.point_occ L.1]
    simp only [occurrenceImage, g, ite_true]
    show ‖S04.boundaryLabel _ _ _‖ = 1
    exact P91.label_mem _ S.good.marks.2.1 _
  right
  obtain ⟨w, w1, w2, w3⟩ := P472.time_of hv (a := a) g.le (q2.trans (b2.trans b3))
  have hwt : w ≤ t := by
    by_contra c
    have := P183.after_lt_before (branchPath (cutReadout 2 p)) a (not_le.1 c)
    have := P183.before_le_after (branchPath (cutReadout 2 p)) a t
    linarith
  rcases w2.eq_or_lt with g1 | g1
  · exact tipin hwt ⟨w1, .inl g1.symm⟩
  rcases w3.eq_or_lt with g2 | g2
  · exact tipin hwt ⟨w1, .inr g2⟩
  have hj : IsJump (branchPath (cutReadout 2 p)) (w, a) := P143.jump_of_lt (g1.trans g2)
  have hwt' : w < t := lt_of_le_of_ne hwt fun h => by rw [h] at g1; linarith
  have hAB := P183.after_lt_before (branchPath (cutReadout 2 p)) a hwt'
  obtain ⟨c, c1, -, c2⟩ := P2193.slope hv hj
  have eQ := c2 q0 ⟨g1.le, g2.le⟩
  have hc0 : 0 < c := by
    have e1 := q4 (aft (cutReadout 2 p) a w) ⟨g2, hAB.le⟩
    rw [← q3, c2 _ ⟨(g1.trans g2).le, le_rfl⟩, eQ] at e1
    by_contra k
    nlinarith [not_lt.1 k]
  obtain ⟨n', d', x', B⟩ := At.of_jump S hj
  refine mem_loop hj.1 hwt (c1.1 hc0) ?_
  rw [B.shut_eq, P2193.window_point S.fair B.off B.side (by rw [B.time]; exact g1) (by rw [B.time]; exact g2)]
  exact S.fair.rim n' d' B.off _

/-- A connected set which meets an open set but not its rim lies inside. -/
theorem conn_inside {X : Type*} [TopologicalSpace X] {C Q : Set X} (hC : IsPreconnected C) (hQ : IsOpen Q) (hm : (C ∩ Q).Nonempty)
    (hr : ∀ z ∈ C, z ∈ closure Q → z ∈ Q) : C ⊆ Q := by
  refine hC.subset_left_of_subset_union hQ isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_) hm
  by_cases h : z ∈ closure Q
  · exact Or.inl (hr z hz h)
  · exact Or.inr h

/-- What is left at the time u. -/
abbrev left (p : CutSample) (u : ℝ≥0) : Set ℂ := Metric.ball 0 1 \ hullB p u

/-- **A negative piece is a component of what is left**, also later. -/
theorem comp (S : Sound p) (A : At p a t n d x) (hn : jp p a t < 0) (htu : t ≤ u) (hu : (u : ℝ≥0∞) < lf p) : P2040.IsComp (pc p a t) (left p u) := by
  obtain ⟨z, hz⟩ := A.nonempty
  have hsub : pc p a t ⊆ left p u := fun w hw => ⟨A.sub hw, disjoint_left.1 (off_hull S A hu (Or.inr hn)) hw⟩
  refine ⟨z, hsub hz, (A.conn.subset_connectedComponentIn hz hsub).antisymm ?_⟩
  refine conn_inside isPreconnected_connectedComponentIn (A.isOpen S) ⟨z, mem_connectedComponentIn (hsub hz), hz⟩ fun w hw hw' => ?_
  by_contra k
  obtain ⟨h1, h2⟩ := connectedComponentIn_subset _ _ hw
  rcases rim_found S A hn hw' k with h | h
  · exact absurd (mem_ball_zero_iff.1 h1) (by rw [h]; exact lt_irrefl _)
  · refine h2 ?_
    rcases h with ⟨v, hv, rfl⟩ | h
    · exact mem_trunk (le_trans hv htu)
    · obtain ⟨e, ⟨g0, g1, g2⟩, g3⟩ := mem_iUnion₂.1 h
      exact mem_loop g0 (g1.trans htu) g2 g3

/-! ### The component of the target -/

theorem clock_le (S : Sound p) (u : ℝ≥0) : quantumClock 2 p.1 p.2 (completeAt 2 p.1 p.2 u) ≤ u := by
  by_contra h
  have h := not_le.1 h
  rcases eq_or_ne (completeAt 2 p.1 p.2 u) 0 with h0 | h0
  · rw [h0, P114.clock_zero] at h; exact absurd h (not_lt.2 u.2)
  have : (𝓝[<] completeAt 2 p.1 p.2 u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
  have h3 : ∀ᶠ r in 𝓝[<] completeAt 2 p.1 p.2 u, (u : ℝ) < quantumClock 2 p.1 p.2 r :=
    nhdsWithin_le_nhds (S.solid.cont.continuousAt.eventually (lt_mem_nhds h))
  obtain ⟨r, h1, h2⟩ := (h3.and self_mem_nhdsWithin).exists
  exact absurd (csInf_le (OrderBot.bddBelow _) (show r ∈ {r | (u : ℝ) < quantumClock 2 p.1 p.2 r} from h1)) (not_le.2 h2)

theorem complete_mono (hu : (u : ℝ≥0∞) < duration 2 p.1 p.2) (h : v ≤ u) : completeAt 2 p.1 p.2 v ≤ completeAt 2 p.1 p.2 u := by
  refine csInf_le_csInf (OrderBot.bddBelow _) ?_ fun r hr => lt_of_le_of_lt (NNReal.coe_le_coe.2 h) hr
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 hu
  refine ⟨r, ?_⟩
  rw [ENNReal.ofReal, ENNReal.coe_lt_coe] at hr
  exact Real.lt_toNNReal_iff_coe_lt.1 hr

theorem At.clock' (S : Sound p) (A : At p a t n d x) : quantumClock 2 p.1 p.2 x.time = t := by
  have := (S.solid.alive n x A.raw).1
  rw [← A.clock, Real.coe_toNNReal _ this.le]

/-- The component of the target at the time u. -/
abbrev core (p : CutSample) (u : ℝ≥0) : Set ℂ := targetComponent p.1 p.2 (completeAt 2 p.1 p.2 u)

theorem core_sub (S : Sound p) (hu : (u : ℝ≥0∞) < lf p) : IsPreconnected (core p u) ∧ core p u ⊆ left p u := by
  have hd := S.good.marks
  have hg := S.good.tame
  have h1 := (P112.target_spec hd hg (completeAt 2 p.1 p.2 u)).1
  have hop : IsOpen (core p u) := P112.comp_open (P104.trace_closed hg _) h1
  have h2 := P112.comp_sub h1
  refine ⟨P112.comp_conn h1, fun z hz => ⟨(h2 hz).1, ?_⟩⟩
  rintro (⟨v, hv, rfl⟩ | h)
  · exact (h2 hz).2 ⟨completeAt 2 p.1 p.2 v, ⟨zero_le, complete_mono hu hv⟩, rfl⟩
  · obtain ⟨⟨s, b⟩, ⟨g0, g1, g2⟩, g3⟩ := mem_iUnion₂.1 h
    dsimp only at g0 g1 g2 g3
    obtain ⟨m, e, y, B⟩ := At.of_jump S (jump_of S g0 ((ENNReal.coe_le_coe.2 g1).trans_lt hu) g2.ne')
    have h3 : y.time ≤ completeAt 2 p.1 p.2 u := by
      rw [← S.solid.back m y B.raw, B.clock]; exact complete_mono hu g1
    obtain ⟨-, m1, -, m2, -⟩ := P149.rawCut_component_data B.raw
    have h4 := P149.bornRegion_off_target m1 m2
    rw [← P2037.time_eq B.raw, ← B.born] at h4
    exact disjoint_left.1 ((h4.mono_right (P103.target_antitone _ _ h3)).closure_left hop) g3 hz

/-- Later pieces lie in the component of the target. -/
theorem later_core (S : Sound p) (A : At p a t n d x) (h : u < t) : pc p a t ⊆ core p u := by
  obtain ⟨-, m1, -⟩ := P149.rawCut_component_data A.raw
  rw [A.born]
  refine P149.bornRegion_before m1 ?_
  rw [← P2037.time_eq A.raw]
  have h1 := A.clock' S
  refine lt_of_le_of_ne (csInf_le (OrderBot.bddBelow _) (show (u : ℝ) < _ by rw [h1]; exact NNReal.coe_lt_coe.2 h)) fun k => ?_
  have h2 := clock_le S u
  rw [k, h1] at h2
  exact absurd h (not_lt.2 (NNReal.coe_le_coe.1 h2))

theorem raw_image (S : Sound p) (hx : rawCut 2 p.1 p.2 n = some x) : x.chart '' IGBlueprint.D = bornRegion p.1 p.2 (rationalPoint n) := by
  obtain ⟨hcut, -, er⟩ := P100.raw_iff.1 hx
  rw [er]; exact (hcut.chart S.good.marks S.solid.fine.fair).bij.image_eq

/-- **The converse.** -/
theorem conv (S : Sound p) {A : Set ℂ} (huv : u < v) (hv : (v : ℝ≥0∞) < lf p) (hA : P2040.IsComp A (left p u))
    (h1 : tr p u ∈ closure A) (h2 : tr p v ∉ closure A) : ∃ a, IsJump (branchPath (cutReadout 2 p)) (u, a) ∧ jp p a u < 0 ∧ pc p a u = A := by
  have hu : (u : ℝ≥0∞) < lf p := (ENNReal.coe_lt_coe.2 huv).trans hv
  have hop : IsOpen (left p u) := Metric.isOpen_ball.sdiff (hull_closed S hu)
  obtain ⟨z, hz⟩ := hA.nonempty
  obtain ⟨n, x, hx, w, w1, w2⟩ := S.fills A (hA.open hop) ⟨z, hz, (hA.sub hz).1⟩
  obtain ⟨a, t, d, B⟩ := At.of_raw S hx
  have hw : w ∈ pc p a t := by rw [B.born, ← raw_image S hx]; exact w2
  have eA := hA.eq_of_mem w1
  rcases lt_or_ge u t with h | h
  · -- a later piece: A contains the component of the target
    exfalso
    obtain ⟨c1, c2⟩ := core_sub S hu
    have h3 : core p u ⊆ A := by rw [eA]; exact c1.subset_connectedComponentIn (later_core S B h hw) c2
    exact h2 (closure_mono h3 (P2037.trunk_after S.solid ((clock_le S u).trans (NNReal.coe_le_coe.2 huv.le)) hv))
  rcases lt_or_gt_of_ne B.jump.2.2 with hn | hp
  · have h3 := comp S B hn h hu
    have e : pc p a t = A := (h3.eq_of_mem hw).trans eA.symm
    rcases h.eq_or_lt with rfl | h4
    · exact ⟨a, B.jump, hn, e⟩
    · exact absurd (e ▸ h1) (B.gone S hn h4 hu)
  · exact absurd (mem_loop B.jump.1 h hp (subset_closure hw)) (hA.sub w1).2

end CriticalFK.P2207

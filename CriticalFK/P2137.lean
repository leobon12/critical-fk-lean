import CriticalFK.P2137Names
import CriticalFK.P2067Plan

/-! P2137: **`P2067.Gap3`**: slices of rings converge to arcs of the rim, for ALL lists of requests, ALL marks and EVERY nice exploration which the input shows. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2137
open I01 P1153 P1374 P1823
open K13 (Data Visit)
open P1481 (FaceLike)
open P1867 (Seen RingRun panelAt leftBit)
open P2036 (nd Ready)
open P2067 (Toured JumpIs RingCut Shape ringPath turned)

section piece
variable {y : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ}

/-- What a face or chunk piece reads, for all marks. (`P1481.face_read` without `Valid`.) -/
theorem piece_read {r : MosaicRequest} {A : S12.Address} {κ : ℚ} (hr : FaceLike r A κ) {k : ℕ} {z e s runs} (h1 : (mosaicJumpIndices y A P κ true)[m.2[i]?.getD 0]? = some k)
    (h2 : mosaicState y A k = some z) (h3 : (mosaicTrace y A)[k]? = some e) (h4 : e.step = .face s runs) (h5 : (facePanel y.2.1 z e).outer = runs.length) :
    (readMosaicPiece y P q m i r).panel = facePanel y.2.1 z e ∧ (readMosaicPiece y P q m i r).cell = (readMosaicPiece y P q m i r).panel.slice
      ⌊((readMosaicPiece y P q m i r).panel.outer : ℝ) * (P1481.ends m r).1⌋₊ ⌊((readMosaicPiece y P q m i r).panel.outer : ℝ) * (P1481.ends m r).2⌋₊ := by
  have hj : mosaicJump y A P κ true (m.2[i]?.getD 0) = some (k, e) := by simp [mosaicJump, h1, h3]
  have hp : (readMosaicPiece y P q m i r).panel = facePanel y.2.1 z e := by
    rcases hr with rfl | ⟨t, u, rfl⟩ <;> simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.panel, h2]
  refine ⟨hp, ?_⟩
  rw [hp, h5]
  rcases hr with rfl | ⟨t, u, rfl⟩
  · simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.cell, MosaicPiece.panel, h2, P1481.ends, h5]
  · simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.cell, MosaicPiece.panel, h2, P1481.ends, h4]
end piece

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit}

theorem piece_cell {h i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (u : MosaicMarks) :
    P1995.pieceAt x h (ω,u) i = spatialUpperLimit fun j => gaugePlacement .marks x ω j '' (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u i r).cell := by
  unfold P1995.pieceAt
  simp only [P1179.pieces_get hr, Option.map_some, Option.getD_some]

/-- **The ring of a face step at a jump of the limit**, for all marks with one rank: the finite caller at A is the tree caller b, its step I j is the one which the request reads, and it cuts off the child n. -/
theorem step_run (S : P1860.Fit x ω) (S' : Seen x.primary ω) {h i : ℕ} {u : MosaicMarks} {r : MosaicRequest} {A b : S12.Address} {κ : ℚ} (hr : FaceLike r A κ)
    (hf : P873.Follows x.primary ω A b) {v : S12.PrimaryNode} (hv : (x.primary.limit ω).tree b = .inr v) {n : ℕ} {I : ℕ → ℕ} {τ : ℝ≥0} (hI : At x.primary ω b v I τ) (h0 : G (path v) τ ≠ 0)
    (hk : ∀ᶠ j in atTop, (jumpIndices (x.primary.finite j ω) b (x.primary.scale j) κ true)[u.2[i]?.getD 0]? = some (I j) ∧ ∃ e c, (requestTrace (x.primary.finite j ω) b)[I j]? = some e ∧
      finiteCaller (x.primary.finite j ω) b = some c ∧ finiteCaller (x.primary.finite j ω) (P873.child b n) = some (detachedCaller (x.primary.finite j ω).2.1 c e)) :
    RingRun x.primary ω (P598.kid b n) (turned (surfaceInput x ω) (P598.kid b n)) |G (path v) τ| (panelAt x.primary ω u h i r) ∧
      ∀ᶠ j in atTop, (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u i r).cell = (panelAt x.primary ω u h i r j).slice
        ⌊((panelAt x.primary ω u h i r j).outer : ℝ) * (P1481.ends u r).1⌋₊ ⌊((panelAt x.primary ω u h i r j).outer : ℝ) * (P1481.ends u r).2⌋₊ := by
  have H := S.sam.fine
  have ek : P598.kid b n = P873.child b n := P1860.kid_child b n
  have key : ∀ᶠ j in atTop, ∃ l z e s runs, l = I j ∧ requestState (x.primary.finite j ω) b l = some z ∧ (requestTrace (x.primary.finite j ω) b)[l]? = some e ∧ e.step = .face s runs ∧
      finiteCaller (x.primary.finite j ω) (P598.kid b n) = some (freshCaller (x.primary.finite j ω).2.1 e.child true) ∧ panelAt x.primary ω u h i r j = facePanel (x.primary.finite j ω).2.1 z e ∧
      (panelAt x.primary ω u h i r j).outer = runs.length ∧ 0 < e.child.filling.1 ∧
      (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u i r).cell = (panelAt x.primary ω u h i r j).slice
        ⌊((panelAt x.primary ω u h i r j).outer : ℝ) * (P1481.ends u r).1⌋₊ ⌊((panelAt x.primary ω u h i r j).outer : ℝ) * (P1481.ends u r).2⌋₊ := by
    filter_upwards [hf, hk, P1374.kid_pos H.base hv hI h0] with j j1 ⟨j2, e, c, e1, e2, e3⟩ j4
    obtain ⟨z, z1, z2, -, -⟩ := P1479.state_before e2 e1
    rw [← P1374.jumps_same j1] at j2
    have t3 : (mosaicTrace (x.primary.finite j ω) A)[I j]? = some e := by rw [P1374.trace_same j1]; exact e1
    have t2 : mosaicState (x.primary.finite j ω) A (I j) = some z := by
      have : mosaicState (x.primary.finite j ω) A (I j) = requestState (x.primary.finite j ω) b (I j) := by simp only [mosaicState, requestState, j1]
      rw [this]; exact z1
    obtain ⟨s, runs, hs⟩ := P1481.jump_isFace (List.mem_of_getElem? j2) t3
    have ho := P1481.panel_outer z2 hs
    obtain ⟨p1, p2⟩ := piece_read (q := mosaicRequests h) (m := u) (i := i) hr j2 t2 t3 hs ho
    refine ⟨_, z, e, s, runs, rfl, z1, e1, hs, ?_, p1, (congrArg _ p1).trans ho, j4 e e1, p2⟩
    rw [ek, e3]
    simp [detachedCaller, hs]
  refine ⟨?_, key.mono fun j ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ => h⟩
  have ht : turned (surfaceInput x ω) (P598.kid b n) = leftBit (x.primary.limit ω).tree (P598.kid b n) := by
    unfold P2067.turned
    rw [ite_eq_right (by rw [ek]; exact (P1696.child_ne b n).1)]; rfl
  rw [ht]
  refine S'.face_run (A := b) (abs_pos.2 h0) (P1311.tendsto_of_close fun ε hε => ?_) (key.mono fun j ⟨l, z, e, s, runs, _, a1, a2, a3, a4, a5, a6, a7, _⟩ => ⟨l, z, e, s, runs, a1, a2, a3, a4, a5, a6, a7⟩)
  filter_upwards [key, hI.size H.base hv (half_pos hε), H.base.ring b (ε / 2) (half_pos hε), H.base.scale.eventually_gt_atTop 0]
    with j ⟨l, z, e, s, runs, a0, _, a2, a3, _, _, a6, _⟩ q1 q2 hP
  have q3 := q1 e (a0 ▸ a2)
  rw [a3] at q3
  have := P1481.outer_near hP q3 (q2 e (List.mem_of_getElem? a2) s runs a3)
  rw [a6]; linarith

/-- **The ring of a picked child**, for all marks: b is the caller at A in the tree, and the cutoff κ and the rank in the marks pick its positive child n. -/
theorem picked_run (S : P1860.Fit x ω) (S' : Seen x.primary ω) (R : Ready (surfaceInput x ω) D V) {h i : ℕ} {u : MosaicMarks} {r : MosaicRequest} {A b : S12.Address} {κ : ℚ}
    (hr : FaceLike r A κ) (hκ : 0 < κ) (hA : P1995.TreeName (surfaceInput x ω) A b) {n : ℕ} (hn : P1995.Picks (surfaceInput x ω) b true κ (u.2[i]?.getD 0) n) :
    ∃ ρ, RingRun x.primary ω (P598.kid b n) (turned (surfaceInput x ω) (P598.kid b n)) ρ (panelAt x.primary ω u h i r) ∧
      ∀ᶠ j in atTop, (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u i r).cell = (panelAt x.primary ω u h i r j).slice
        ⌊((panelAt x.primary ω u h i r j).outer : ℝ) * (P1481.ends u r).1⌋₊ ⌊((panelAt x.primary ω u h i r j).outer : ℝ) * (P1481.ends u r).2⌋₊ := by
  obtain ⟨I, τ, ⟨k, hb⟩, hI, hk⟩ := pick_step S R hκ (fun _ _ => Iff.rfl) hn
  exact ⟨_, step_run S S' hr (follows_name S R A hA) (node_nd S R b) hI (jump_of_born S R hb).1 hk⟩

/-- The ends of a slice, as fractions of the ring. -/
theorem floor_end {O : ℕ → ℕ} (hO : Tendsto (fun j => (O j : ℝ)) atTop atTop) {c : ℝ} (hc : 0 ≤ c) : Tendsto (fun j => (⌊(O j : ℝ) * c⌋₊ : ℝ) / O j) atTop (𝓝 c) := by
  have h := P1311.floor_limit hO (y := fun j => (O j : ℝ) * c) (l := c) (tendsto_const_nhds.congr' ((hO.eventually_gt_atTop 0).mono fun j hj => by field_simp))
  rwa [max_eq_left hc] at h

/-- **A face or a chunk of a picked child**: its limit is the arc of the rim between its two positions, for all marks with 0 ≤ c < c', c < 1. -/
theorem child_set (S : P1860.Fit x ω) (S' : Seen x.primary ω) (T : Toured (surfaceInput x ω) D V) {h i : ℕ} {u : MosaicMarks} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r)
    {A b : S12.Address} {κ : ℚ} (hr : FaceLike r A κ) (hκ : 0 < κ) (hA : P1995.TreeName (surfaceInput x ω) A b) {n : ℕ} (hn : P1995.Picks (surfaceInput x ω) b true κ (u.2[i]?.getD 0) n)
    (h0 : 0 ≤ (P1481.ends u r).1) (h1 : (P1481.ends u r).1 < 1) (h2 : (P1481.ends u r).1 < (P1481.ends u r).2) :
    P1995.pieceAt x h (ω,u) i = ringPath (surfaceInput x ω) D V (P598.kid b n) '' Icc (P1481.ends u r).1 (min (P1481.ends u r).2 1) := by
  obtain ⟨ρ, H, hc⟩ := picked_run (h := h) S S' (ready S T) hr hκ hA hn
  rw [piece_cell hi]
  exact run_set S S' T H (floor_end H.outer_top h0) (floor_end H.outer_top (h0.trans h2.le)) h0 h1 h2 hc

/-- **A slice of the central ring**, for all marks with 0 ≤ c < c', c < 1. -/
theorem central_set (S : P1860.Fit x ω) (S' : Seen x.primary ω) (T : Toured (surfaceInput x ω) D V) {h i : ℕ} {u : MosaicMarks} {t t' : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.central t t'))
    (h0 : 0 ≤ mosaicTime u t) (h1 : mosaicTime u t < 1) (h2 : mosaicTime u t < mosaicTime u t') :
    P1995.pieceAt x h (ω,u) i = ringPath (surfaceInput x ω) D V [] '' Icc (mosaicTime u t) (min (mosaicTime u t') 1) := by
  have H : RingRun x.primary ω [] (turned (surfaceInput x ω) []) _ _ := S'.central_run
  have hblue : ∀ᶠ j in atTop, (centralPanel (x.primary.finite j ω)).outer = palmBlue (x.primary.finite j ω) := by
    filter_upwards [S'.typ.conv.caller []] with j ⟨c, hc, _⟩
    unfold finiteCaller at hc
    obtain ⟨pair, h1, -⟩ := Option.bind_eq_some_iff.mp hc
    exact P1867.outer_blue h1
  rw [piece_cell hi]
  refine run_set S S' T H (floor_end H.outer_top h0) (floor_end H.outer_top (h0.trans h2.le)) h0 h1 h2 (hblue.mono fun j hj => ?_)
  rw [hj]; rfl

theorem cut_time {u : MosaicMarks} {t : MosaicTime} {c : ℝ} (h : RingCut u t c) : mosaicTime u t = c ∧ 0 ≤ c ∧ c ≤ 1 := by
  cases t with
  | start => rw [show c = 0 from h]; exact ⟨rfl, le_rfl, zero_le_one⟩
  | stop => rw [show c = 1 from h]; exact ⟨rfl, zero_le_one, le_rfl⟩
  | mark lo hi k => obtain ⟨h1, h2, h3⟩ := h; exact ⟨h1.symm, h2.le, h3.le⟩
  | beforeJump i => exact h.elim
  | afterJump i => exact h.elim

/-- **One good sample.** -/
theorem shape_set (S : P1860.Fit x ω) (S' : Seen x.primary ω) (T : Toured (surfaceInput x ω) D V) {h i : ℕ} {u : MosaicMarks} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r)
    (hr : isRing r = true) {b : S12.Address} (hb : P1995.TreeName (surfaceInput x ω) r.address b) {A : Set ST1.Sphere}
    (hA : Shape (surfaceInput x ω) (ringPath (surfaceInput x ω) D V) (mosaicRequests h) u i b A r) : P1995.pieceAt x h (ω,u) i = A := by
  cases r <;> simp only [isRing, Bool.false_eq_true] at hr
  case face B κ =>
    obtain ⟨n, k, τ, ⟨r', f, ε, q1, -, q3, q4, q5, -⟩, rfl⟩ := hA
    cases hi.symm.trans q1
    cases q3
    have := child_set S S' T hi (.inl rfl) q4 hb q5 (by simp [P1481.ends]) (by simp [P1481.ends]) (by simp [P1481.ends])
    simpa [P1481.ends] using this
  case chunk B κ t t' =>
    obtain ⟨n, k, τ, c, c', ⟨r', f, ε, q1, -, q3, q4, q5, -⟩, c1, c2, c3, rfl⟩ := hA
    cases hi.symm.trans q1
    cases q3
    obtain ⟨e1, l1, -⟩ := cut_time c1
    obtain ⟨e2, -, l2⟩ := cut_time c2
    have e3 : P1481.ends u (.chunk B κ t t') = (c, c') := by rw [← e1, ← e2]; rfl
    have := child_set S S' T hi (.inr ⟨t, t', rfl⟩) q4 hb q5 (by rw [e3]; exact l1) (by rw [e3]; exact c3.trans_le l2) (by rw [e3]; exact c3)
    rwa [e3, min_eq_left l2] at this
  case central t t' =>
    obtain ⟨c, c', c1, c2, c3, rfl⟩ := hA
    obtain ⟨e1, l1, -⟩ := cut_time c1
    obtain ⟨e2, -, l2⟩ := cut_time c2
    have := central_set S S' T hi (by rw [e1]; exact l1) (by rw [e1]; exact c3.trans_le l2) (by rw [e1, e2]; exact c3)
    rwa [e1, e2, min_eq_left l2] at this

/-- **`P2067.Gap3`.** -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2067.Gap3 := by
  intro κ Ω _ x hx _
  filter_upwards [P1860.fit_ae h1 h3 hx] with ω ⟨S, S'⟩ D V T h u i r hi hr b hb A hA
  exact shape_set S S' T hi hr hb hA

end CriticalFK.P2137
#print axioms CriticalFK.P2137.Gap3_of
#check (CriticalFK.P2137.Gap3_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2067.Gap3)

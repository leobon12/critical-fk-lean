import CriticalFK.P2023Plan
import CriticalFK.P2025Limit

/-! P2214: **`P2023.Gap1`**, the value of a slice of a ring. The ring piece is a slice ⌊O u⌋ to ⌊O w⌋ of a run of rings over a fresh caller d (`P2137`); the number O of outer bases over the scale tends to the perimeter of the node d,
which is the length of the rim of d; and the value of the row is the limit of the number of outer bases of the piece over the scale. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2214
open I01 P1153 P1374 P1823
open K13 (Data Visit)
open P1481 (FaceLike)
open P1867 (Seen RingRun panelAt)
open P2067 (Toured ringPath turned)
open P2137 (Own spotOf)
open P594 (perimOf)

section rim
variable {D : Data} {V : S12.Address → Visit} {t : S12.PrimaryInput}

/-- **The perimeter of the node of a fresh caller is the length of its rim.** -/
theorem rim_length (T : P1860.Tour D V t) {b : S12.Address} (hb : Own t b) : perimOf (t b) = ((K13.rim D.1 (V b).caller : Measure ℂ) univ).toReal := by
  have N := P2137.newborn T hb
  have F := T.nice b
  obtain ⟨s, hs, H⟩ := id F.disk
  have co : ‖K13.source D.1 (V b).caller‖ = 1 := F.ends.1
  have cy : ‖K13.target D.1 (V b).caller (V b).goal‖ = 1 := (F.ends.2.2 (V b).goal).1
  have l0 := (F.left (V b).goal).trans (P1860.arc_turn hs H _ _)
  have r0 := (F.right (V b).goal).trans (P1860.arc_turn hs H _ _)
  have a1 := P468.coord_mem hs H (a := K13.source D.1 (V b).caller) co (K13.target D.1 (V b).caller (V b).goal)
  have a0 : S04.lengthTurn (K13.rim D.1 (V b).caller) (K13.source D.1 (V b).caller) (K13.target D.1 (V b).caller (V b).goal) ≠ 0 :=
    fun h => (F.ends.2.2 (V b).goal).2 (P1860.turn_zero hs H co cy h).symm
  rw [P468.coord_change hs H (a := K13.source D.1 (V b).caller) co cy co, P1860.turn_self hs H co, zero_sub, Int.fract_neg (by rwa [Int.fract_eq_self.2 a1]),
    Int.fract_eq_self.2 a1] at r0
  rw [T.perim, N.start, show ((K13.rim D.1 (V b).caller : Measure ℂ) univ).toReal = s by rw [H.2.1, ENNReal.toReal_ofReal hs.le]]
  change S07.sidePath _ _ 0 + S07.sidePath _ _ 0 = s
  exact (congrArg₂ (· + ·) l0 r0).trans (by ring)
end rim

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- **The child at a jump of the limit has the size of the jump.** -/
theorem kid_size (S : P1860.Fit x ω) {b : S12.Address} {v : S12.PrimaryNode} (hv : (x.primary.limit ω).tree b = .inr v) {n : ℕ} {I : ℕ → ℕ} {τ : ℝ≥0} (hI : At x.primary ω b v I τ)
    (hk : ∀ᶠ j in atTop, ∃ e c, (requestTrace (x.primary.finite j ω) b)[I j]? = some e ∧
      finiteCaller (x.primary.finite j ω) b = some c ∧ finiteCaller (x.primary.finite j ω) (P873.child b n) = some (detachedCaller (x.primary.finite j ω).2.1 c e)) :
    perimOf ((x.primary.limit ω).tree (P873.child b n)) = |G (path v) τ| := by
  have H := S.sam.fine
  have g := H.base
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨j, h1, h2, ⟨e, ca, q1, q2, q3⟩, hr, hP⟩ := ((Metric.tendsto_nhds.1 (P1860.perim_limit H (P873.child b n)) (ε / 3) (by positivity)).and
    ((hI.size g hv (show 0 < ε / 3 by positivity)).and (hk.and ((g.ring b (ε / 3) (by positivity)).and (g.scale.eventually_gt_atTop 0))))).exists
  have h2 := h2 e q1
  have h5 : (P594.diskPerimeter (P873.child b n) (x.primary.finite j ω) : ℝ) = e.child.filling.1 := by
    simp [P594.diskPerimeter, q3, P505.detachedCaller_disk]
  rw [h5, Real.dist_eq, abs_lt] at h1
  have htr : requestTrace (x.primary.finite j ω) b = callerTrace (x.primary.finite j ω).2.1 ca := by simp [requestTrace, q2]
  have he := List.mem_of_getElem? q1
  have h6 := child_size (htr ▸ he) (by positivity : 0 ≤ ε / 3 * x.primary.scale j) (hr e he)
  have h8 := div_le_div_of_nonneg_right h6.1 hP.le
  have h9 := div_le_div_of_nonneg_right h6.2 hP.le
  rw [sub_div, mul_div_cancel_right₀ _ hP.ne'] at *
  rw [abs_le] at h2
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- What is known of a ring piece: a run of rings over a fresh caller d, of the size of d, and the piece is the slice between the two positions. -/
structure Ring (x : RawSurfaceData Ω) (ω : Ω) (h i : ℕ) (u : MosaicMarks) (r : MosaicRequest) (d : S12.Address) (R : ∀ j, RingPanel (ST1.representative (x.primary.finite j ω).2.1.1.1)) : Prop where
  own : Own (x.primary.limit ω).tree d
  run : RingRun x.primary ω d (turned (surfaceInput x ω) d) (perimOf ((x.primary.limit ω).tree d)) R
  cell : ∀ᶠ j in atTop, (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u i r).cell = (R j).slice ⌊((R j).outer : ℝ) * (spotOf u r).1⌋₊ ⌊((R j).outer : ℝ) * (spotOf u r).2⌋₊
  count : ∀ᶠ j in atTop, (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u i r).outerCount = ⌊((R j).outer : ℝ) * (spotOf u r).2⌋₊ - ⌊((R j).outer : ℝ) * (spotOf u r).1⌋₊
  low : 0 ≤ (spotOf u r).1
  lt : (spotOf u r).1 < (spotOf u r).2
  high : (spotOf u r).2 ≤ 1

/-- **Every ring piece of a legal list is such a slice.** -/
theorem ring_of (S : P1860.Fit x ω) (S' : Seen x.primary ω) {h i : ℕ} {u : MosaicMarks} {r : MosaicRequest} (hl : P1311.Legal x.primary ω u h) (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) :
    ∃ d R, Ring x ω h i u r d R := by
  have hv := hl.at hi
  rcases P1867.ring_cases hr with ⟨A, κ, hF⟩ | ⟨T, U, rfl⟩
  · have hread := hv.mono fun j hj => P1481.face_read hF hj
    obtain ⟨hκ, -, -, -⟩ := hread.exists.choose_spec
    obtain ⟨a, m, v, I, τ, hfo, hav, hI, h0, hk⟩ := P2137.finite_pick S (A := A) hκ (rank := u.2[i]?.getD 0) (hread.mono fun j h => h.2.1)
      (hread.mono fun j ⟨_, _, _, l, _, _, _, _, h, _⟩ => by rw [h]; rfl).frequently
    obtain ⟨H, hc⟩ := P2137.step_run (h := h) (i := i) (u := u) S S' hF hfo hav hI h0 hk
    have hs := kid_size S hav hI (hk.mono fun j h => h.2)
    rw [← hs, ← P1860.kid_child] at H
    have hout := P1867.outer_ends hl hi hF
    have e1 : P1481.ends u r = spotOf u r := by rcases hF with rfl | ⟨T, U, rfl⟩ <;> rfl
    have e2 : P1514.cuts u r = spotOf u r := by rcases hF with rfl | ⟨T, U, rfl⟩ <;> rfl
    rw [e1] at hc
    rw [e2] at hout
    have hb : 0 ≤ (spotOf u r).1 ∧ (spotOf u r).1 < (spotOf u r).2 ∧ (spotOf u r).2 ≤ 1 := by
      rcases hF with rfl | ⟨T, U, rfl⟩
      · exact ⟨le_rfl, one_pos, le_rfl⟩
      · obtain ⟨j, hj, ho⟩ := (hv.and hout).exists
        have hj' := hj.2.2.2
        rw [P562.readMosaicPiece_request] at hj'
        obtain ⟨-, i1, i2, i3, i4, i5, i6, i7, -⟩ := hj'
        rw [ho.1, ho.2] at i7
        exact ⟨i5, P1867.lt_of_floor (Nat.cast_nonneg _) i7, i6⟩
    exact ⟨_, _, H.sign, H, hc, hout.mono fun j hj => by unfold MosaicPiece.outerCount; rw [hj.1, hj.2], hb.1, hb.2.1, hb.2.2⟩
  · obtain ⟨H, hblue⟩ := P2137.central_run S'
    rw [P594.perimeter_eq] at H
    obtain ⟨j, hj⟩ := hv.exists
    obtain ⟨-, -, -, i1, i2, i3, i4, i5, i6, i7, -⟩ := hj
    exact ⟨[], _, H.sign, H, hblue.mono fun j hj => by rw [hj]; rfl, hblue.mono fun j hj => by rw [hj]; rfl,
      i5, P1867.lt_of_floor (Nat.cast_nonneg (palmBlue (x.primary.finite j ω))) i7, i6⟩

/-- The number of outer bases of the piece over the scale. -/
theorem Ring.size {h i u r d R} (H : Ring x ω h i u r d R) :
    Tendsto (fun j => ((readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u i r).outerCount : ℝ) / x.primary.scale j) atTop
      (𝓝 (((spotOf u r).2 - (spotOf u r).1) * perimOf ((x.primary.limit ω).tree d))) := by
  have hP := H.run.scale
  have fl : ∀ c : ℝ, 0 ≤ c → Tendsto (fun j => (⌊((R j).outer : ℝ) * c⌋₊ : ℝ) / x.primary.scale j) atTop (𝓝 (perimOf ((x.primary.limit ω).tree d) * c)) := fun c hc => by
    have := P1311.floor_limit hP (y := fun j => ((R j).outer : ℝ) * c) ((H.run.outer.mul_const c).congr fun j => by ring)
    rwa [max_eq_left (mul_nonneg H.run.pos.le hc)] at this
  have h2 := ((fl _ (H.low.trans H.lt.le)).sub (fl _ H.low))
  rw [← mul_sub, mul_comm] at h2
  refine h2.congr' (H.count.mono fun j hj => ?_)
  beta_reduce
  rw [hj, Nat.cast_sub (Nat.floor_le_floor (mul_le_mul_of_nonneg_left H.lt.le (Nat.cast_nonneg _))), sub_div]

/-- **The value of the row `.outer`** is the limit of the number of outer bases of the piece over the scale. -/
theorem row_limit {c : FiniteChartCode} {u : MosaicMarks} {C : ChartCut c} (g : P1819.Fit x.primary ω u) (hC : Tendsto (fun j => finiteChartCut c (x.primary.finite j ω) (x.primary.scale j) u) atTop (𝓝 C))
    (hR : ∀ᶠ j in atTop, c.Realized (x.primary.finite j ω) (x.primary.scale j) u) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hr : r.isChunk = true) :
    Tendsto (fun j => ((readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) u i r).outerCount : ℝ) / x.primary.scale j) atTop
      (𝓝 (P1624.rowValue c C.1 (.outer (chunkRank (mosaicRequests c.key.requests) i)))) := by
  have hcomp : ∃ e, RowCompiles c (.outer (chunkRank (mosaicRequests c.key.requests) i)) e := by
    obtain ⟨e, he⟩ := P865.aff_outer (c := c) hi hr
    refine ⟨e, fun y P m hy => ?_⟩
    have h1 := he y P m hy
    simp only [slotRowValue, P865.outer_value hi hr, Option.map_some]
    rw [← h1]
    simp [P865.outerAt, P865.pieceAt, P865.reqs, hi]
  have h4 : ∀ i : Fin c.key.schema.first.length, Tendsto (fun j => ((chartCoordinates c.key (x.primary.finite j ω) (x.primary.scale j) u).Y i : ℝ) / x.primary.scale j) atTop (𝓝 (C.1.1 i)) := fun i => by
    refine (tendsto_pi_nhds.1 hC.fst_nhds.fst_nhds (i : ℕ)).congr fun j => ?_
    change (if h : (i : ℕ) < c.key.schema.first.length then _ else _) = _
    rw [dite_eq_left i.isLt]
  refine (P552.expression_scaled_tendsto (compiledRow c (.outer (chunkRank (mosaicRequests c.key.requests) i))) _ _ _ _ g.base.scale h4
    (P2025.discrepancy_limit g (hR.mono fun j hj => hj.1.2.1))).congr' ?_
  filter_upwards [hR] with j hj
  have h6 := compiledRow_correct c _ hcomp _ _ _ hj
  simp only [slotRowValue, P865.outer_value hi hr, Option.map_some, Option.some.injEq] at h6
  rw [← h6, Int.cast_natCast]

/-- **`P2023.Gap1`.** -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2023.Gap1 := by
  intro κ Ω _ x T F L hb c hc _
  have hp := P599.marked_of_surface κ x hb.1
  have := P599.Cut.markLaw_sfinite
  filter_upwards [P1867.real_ae h1 h3 hp c, ae_restrict_of_ae (P1867.good_ae h1 h3 hp), P1772.cut_limit h1 h3 hb hc,
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (P1860.fit_ae h1 h3 hb.1))] with z hreal ⟨_, g, _⟩ hC ⟨S, S'⟩ b k i r hk hi hr
  have hl : P1311.Legal x.primary z.1 z.2 c.key.requests := hreal.mono fun j hj => hj.1.2.1
  obtain ⟨d, R, H⟩ := ring_of S S' hl hi (by cases r <;> simp_all [MosaicRequest.isChunk, isRing])
  refine ⟨d, _, _, H.own, H.low, H.lt, H.high, fun D V T₀ => ⟨?_, ?_⟩⟩
  · have hset := P2137.slice_set S S' T₀ H.run H.low (T' := (spotOf z.2 r).2) H.cell
    rw [min_eq_left H.high, ite_eq_left H.lt] at hset
    rw [← hset]
    unfold P701.wholePiece
    congr 1; funext j; congr 1
    have : blockPiece c b (x.primary.finite j z.1) (x.primary.scale j) z.2 k = some (readMosaicPiece (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 i r) := by
      unfold blockPiece; rw [hk]; exact P1179.pieces_get hi
    rw [this]; rfl
  · rw [← rim_length (P2137.tour_of T₀) H.own]
    exact tendsto_nhds_unique (row_limit g hC hreal hi hr) H.size

end CriticalFK.P2214
#check (CriticalFK.P2214.Gap1_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2023.Gap1)
#print axioms CriticalFK.P2214.Gap1_of

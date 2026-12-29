import CriticalFK.P1867
import CriticalFK.P2078Steps
import CriticalFK.P2066
import CriticalFK.K14Pieces
import CriticalFK.P1995Defs

/-! P2145: places of the closed sets `P1995.pieceAt`, `P1995.jumpAt`, `P1995.callerAt [0]` as Borel functions of the input and the marks, on the stable samples of a chart.
The disk behind the jump of a ring request is the core of one address of the tree; its code is the limit of `P1867.childCode` (`child_cell`, proof as `P1867.child_ev`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2145
open I01 P1823 P1377 P1153 P1819 P1311 P1867
open P1481 (FaceLike)
open P591 (placesOf)

section one
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- **The disk cut off by the jump of a ring request** is the cell of one primary address from some size on, and `childCode` finds this address. -/
theorem child_cell (g : Fit p ω m) (hl : Legal p ω m h) {i : ℕ} {r n κ} (hi : (mosaicRequests h)[i]? = some r) (hr : FaceLike r n κ) :
    ∃ b : S12.Address, (∀ᶠ j in atTop, childCode κ n i (p.scale j) (p.finite j ω, m) = Encodable.encode b) ∧
      ∀ᶠ j in atTop, ∃ c e, finiteCaller (p.finite j ω) b = some c ∧ c.disk = e.child ∧
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).events.head? = some e := by
  have h0 := (hl.at hi).mono fun j hj => P1481.face_read hr hj
  obtain ⟨hκ, -, -, -⟩ := h0.exists.choose_spec
  obtain ⟨a, v, hv, hf⟩ := P1374.follow g.base n (h0.mono fun j h => h.2.1)
  obtain ⟨τ, k, hτ⟩ := P1819.jump_limit g hv hκ (f := true) (r := m.2[i]?.getD 0) (by
    refine (h0.and hf).frequently.mono ?_
    rintro j ⟨⟨-, -, -, k, z, e, s, runs, h1, -⟩, h2⟩
    rw [← P1311.jumps_same h2, h1]; rfl)
  set b := P873.child a k with hb
  have key : ∀ᶠ j in atTop, ∃ l e c, (mosaicJumpIndices (p.finite j ω) n (p.scale j) κ true)[m.2[i]?.getD 0]? = some l ∧
      (mosaicTrace (p.finite j ω) n)[l]? = some e ∧ mosaicCaller (p.finite j ω) n = some c ∧
      finiteCaller (p.finite j ω) b = some (detachedCaller (p.finite j ω).2.1 c e) := by
    filter_upwards [h0, hf, hτ 1 one_pos] with j ⟨_, _, _, l, z, e, s, runs, q1, q2, q3, q4, q5, q6, _⟩ h3 ⟨l', e', c, r1, r2, r3, r4, r5, _⟩
    have q1' := q1
    rw [P1311.jumps_same h3] at q1'
    have q3' := q3
    rw [P1311.trace_same h3] at q3'
    cases q1'.symm.trans r1
    cases q3'.symm.trans r2
    exact ⟨l, e, c, q1, q3, h3.trans r3, r4⟩
  refine ⟨b, ?_, ?_⟩
  · filter_upwards [key, P1483.names_ev (p := p) (ω := ω) g.full b] with j ⟨l, e, c, q1, q3, q8, q9⟩ hn
    have k1 : (kids (p.finite j ω) n)[l]? = some (detachedCaller (p.finite j ω).2.1 c e) := by
      have q3' : (callerTrace (p.finite j ω).2.1 c)[l]? = some e := by simpa [mosaicTrace, q8] using q3
      simp [kids, q8, q3']
    refine childCode_eq ⟨l, _, q1, k1, q9⟩ ?_
    rintro b' ⟨l', d, r1, r2, r3⟩
    cases q1.symm.trans r1
    cases k1.symm.trans r2
    exact hn b' _ q9 r3
  · filter_upwards [key] with j ⟨l, e, c, q1, q3, q8, q9⟩
    refine ⟨_, e, q9, P505.detachedCaller_disk .., ?_⟩
    have hjump : mosaicJump (p.finite j ω) n (p.scale j) κ true (m.2[i]?.getD 0) = some (l, e) := by simp [mosaicJump, q1, q3]
    rcases hr with rfl | ⟨t, u, rfl⟩ <;> simp [readMosaicPiece, MosaicRequest.address, hjump]
end one

section limits
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- The disk behind a ring request is the core of the address whose code is the limit of the codes. -/
theorem jump_core (S : P1860.Fit x ω) (g : Fit x.primary ω m) (hl : Legal x.primary ω m h) {i : ℕ} {r n κ} (hi : (mosaicRequests h)[i]? = some r) (hr : FaceLike r n κ)
    {N : ℕ} (hN : Tendsto (fun j => childCode κ n i (x.primary.scale j) (x.primary.finite j ω, m)) atTop (𝓝 N)) :
    P1995.jumpAt x h (ω,m) i = P598.core .marks (surfaceInput x ω) ((Encodable.decode N).getD []) := by
  obtain ⟨b, h1, h2⟩ := child_cell g hl hi hr
  obtain rfl : N = Encodable.encode b := tendsto_nhds_unique hN (tendsto_const_nhds.congr' (h1.mono fun j hj => hj.symm))
  rw [Encodable.encodek, Option.getD_some, ← P2078.core_limit S b]
  have e : ∀ᶠ j in atTop, gaugePlacement .marks x ω j '' ((((finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) h m)[i]?).bind (·.events.head?)).map (·.child.cell)).getD ∅ =
      gaugePlacement .marks x ω j '' ((finiteCaller (x.primary.finite j ω) b).map (·.disk.cell)).getD ∅ := by
    filter_upwards [h2] with j ⟨c, e, q1, q2, q3⟩
    simp only [P1159.piece_at hi, Option.bind_some, q3, q1, Option.map_some, Option.getD_some, q2]
  exact (P2078.upper_mono (e.mono fun j h => h.le)).antisymm (P2078.upper_mono (e.mono fun j h => h.ge))
end limits

/-- One Borel function W of input and marks gives the places of A, on the stable samples of c. -/
def Told {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (c : FiniteChartCode) (A : Ω × MosaicMarks → Set ST1.Sphere) : Prop :=
  ∃ W : SurfaceInput × MosaicMarks → ℕ → Bool, Measurable W ∧ ∀ᵐ z ∂allChartMeasure y.primary c, placesOf (A z) = W (markedInput y z)

variable (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h1 : CriticalFK.S02.T1_1)
  (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9)
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {κ : SurfaceKind}

include hT hF h1 hC h9 in
/-- **Places of the pieces.** -/
theorem piece_told (hy : IsSurface κ y) (c : FiniteChartCode) (i : ℕ) : Told y c fun z => P1995.pieceAt y c.key.requests z i := by
  obtain ⟨W, mW, hW⟩ := K14.shared_places hT hF h1 hC h9 κ c i
  have := P599.Cut.markLaw_sfinite
  refine ⟨fun v => P591.gaugeRead .marks (P599.inputSphere v, W v), (P591.gaugeRead_measurable .marks).comp (P599.inputSphere_measurable.prodMk mW), ?_⟩
  filter_upwards [hW Ω y hy, (P1621.charts_ac y c).ae_le (Measure.quasiMeasurePreserving_fst.ae (K14.mesh_ae (P599.marked_of_surface κ y hy)))] with z e1 e2
  rw [← e1, K14.star_limit e2]
  change placesOf (spatialUpperLimit fun j => gaugePlacement .marks y z.1 j '' K14.whole c i (y.primary.finite j z.1) (y.primary.scale j) z.2) = _
  rw [P591.gaugePlacement_image, P591.gaugeRead_eq]
  rfl

include hT hF in
/-- **Places of the red root.** -/
theorem root_told (hy : IsSurface κ y) (c : FiniteChartCode) : Told y c fun z => P1995.callerAt y z.1 [0] := by
  have := P599.Cut.markLaw_sfinite
  refine ⟨fun v => placesOf (P598.core .marks v.1 [0]), (P1587.corePlaces_measurable .marks [0]).comp measurable_fst, ?_⟩
  filter_upwards [(P1621.charts_ac y c).ae_le (Measure.quasiMeasurePreserving_fst.ae (P2078.fit hT hF hy))] with z S
  rw [P2078.caller_limit S (P873.follows_root _ _).2, P2078.rest_zero S]
  rfl

include hT hF in
/-- **Places of the disk behind a ring request.** -/
theorem jump_told (hy : IsSurface κ y) (c : FiniteChartCode) {i : ℕ} {r n ε} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hr : FaceLike r n ε) :
    Told y c fun z => P1995.jumpAt y c.key.requests z i := by
  have := P599.Cut.markLaw_sfinite
  have hp := P599.marked_of_surface κ y hy
  obtain ⟨Φ, mΦ, hΦ⟩ := P1472.shared_limit hT hF κ c (childCode ε n i) (childCode_measurable ε n i) MeasurableSet.univ (fun _ _ _ _ => .of_forall fun _ => mem_univ _)
    (fun P x t m T _ => by
      obtain ⟨b, h1, -⟩ := child_cell (T.fit fun j => (T.place j).some) (T.real.mono fun _ hj => hj.1.2.1) hi hr
      exact ⟨_, tendsto_const_nhds.congr' (h1.mono fun j hj => hj.symm)⟩)
  refine ⟨fun v => placesOf (P598.core .marks v.1 ((Encodable.decode (Φ (P599.treeMarks v))).getD [])), ?_, ?_⟩
  · exact P564.measurable_varying (f := fun (v : SurfaceInput × MosaicMarks) (N : ℕ) => placesOf (P598.core .marks v.1 ((Encodable.decode N).getD [])))
      (fun N => (P1587.corePlaces_measurable .marks _).comp measurable_fst) (mΦ.comp P599.treeMarks_measurable)
  · filter_upwards [hΦ Ω y.primary hp, real_ae hT hF hp c, ae_restrict_of_ae (good_ae hT hF hp),
      (P1621.charts_ac y c).ae_le (Measure.quasiMeasurePreserving_fst.ae (P2078.fit hT hF hy))] with z a1 a2 ⟨_, a4, _⟩ S
    exact congrArg placesOf (jump_core S a4 (a2.mono fun j hj => hj.1.2.1) hi hr a1)

end CriticalFK.P2145
#print axioms CriticalFK.P2145.jump_told
#print axioms CriticalFK.P2145.piece_told

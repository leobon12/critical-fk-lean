import CriticalFK.P2201Ring
import CriticalFK.P2201Rows
import CriticalFK.P2025Plan

/-! P2201: `P2025.Gap3` for normal codes (`Gap3N_of`): the interfaces created by rings, slices of rings and slices of the central ring convert between twin blocks.
The clause `P1629.Normal e.1` is added: without it nothing in the premises fixes the side of its caller on which the ring of a sample was found, and this side decides whether positions run forwards or backwards.
One surface: `rings_ae`. Twins: equal length by the rows `.outer` (`outer_rows`), equal parts by `TwinPieces`, equal direction by the tables of links (`side_twin`), then `converts_of`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2201
open I01 P701 P1622 P1624 P1998 P2025

/-- `P2025.Gap3` with the premise that the code of the first block is normal. -/
def Gap3N : Prop := OnMoved fun x y L N t z a e e' q => P1629.Normal e.1 → RingRims x y L N t z a e e' q

/-- One surface: realized charts, wide slices, and every ring piece of the block has a length, a direction and its two interfaces. -/
def Rings : SurfaceStatement := fun x _ c _ s =>
  (∀ᶠ j in atTop, c.Realized (x.primary.finite j s.1) (x.primary.scale j) s.2) ∧ P1800.Large c ∧
    ∀ (i : ℕ) (r : MosaicRequest), (mosaicRequests c.key.requests)[i]? = some r → r.isChunk = true → ∃ l d, RingAt x s.1 s.2 c.key.requests i r l d

/-- `P1800.Large` speaks of the code alone; a code without it has no stable chart, up to a null set. -/
theorem large_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) (c : FiniteChartCode) :
    ∀ᵐ s ∂allChartMeasure x.primary c, P1800.Large c := by
  by_cases hL : P1800.Large c
  · exact .of_forall fun _ => hL
  have hp := P599.marked_of_surface κ x hx
  obtain ⟨X, -, -⟩ := P1468.kind_ae h1 h3 hp
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨E, M⟩ := P1469.extraction_of hp
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
    (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (X.finite j)))
  have h0 : (x.primary.law.prod mosaicMarkLaw) (stableChartEvent x.primary c bound) = 0 := by
    rw [Measure.measure_prod_null hS]
    filter_upwards [P1800.typ_ae h1 h3 E M] with ω hω
    refine measure_mono_null (fun m hm => ?_) (ae_iff.1 hω)
    intro hT
    have hc : ∀ᶠ j in atTop, c.Realized (x.primary.finite j ω) (x.primary.scale j) m := hm.mono fun j hj => hj.2
    exact hL (P1800.large_of (hT c.key.requests (hc.mono fun j h => h.1)) hc)
  change ∀ᵐ s ∂(x.primary.law.prod mosaicMarkLaw).restrict _, _
  rw [Measure.restrict_eq_zero.2 h0]
  exact ae_zero ▸ Filter.eventually_bot

theorem rings_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : OnSurfaces Rings := by
  intro κ Ω _ x T F L hb c _ _
  have hp := P599.marked_of_surface κ x hb.1
  have := P599.Cut.markLaw_sfinite
  filter_upwards [P1867.real_ae h1 h3 hp c, large_ae h1 h3 hb.1 c, ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (P1860.fit_ae h1 h3 hb.1))] with s hc hL ⟨S, S'⟩ b
  have hl : P1311.Legal x.primary s.1 s.2 c.key.requests := hc.mono fun j hj => hj.1.2.1
  refine ⟨hc, hL, fun i r hi hr => ?_⟩
  cases r with
  | face A κ => exact face_at S S' hl hi (.inl rfl)
  | chunk A κ t u => exact face_at S S' hl hi (.inr ⟨t, u, rfl⟩)
  | central t u => exact central_at S' hl hi
  | _ => simp [MosaicRequest.isChunk] at hr

section twins
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ} {z a : ℂ} {e e' : LocalChartType}
  {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)} {n i i' : ℕ} {r r' : MosaicRequest}

/-- The parts of a ring piece are places of refined pieces. -/
theorem part_piece {c : FiniteChartCode} {b : Fin c.blocks} {s : Ω × MosaicMarks} (hn : (c.groups.getD b.val [])[n]? = some i) (hi : (mosaicRequests c.key.requests)[i]? = some r) {p : ℚ × ℚ} (hp : p.2 < 1) :
    spatialUpperLimit (fun j => gaugePlacement .marks x s.1 j '' (pieceOf x s.1 s.2 c.key.requests i r j).part p.1 p.2) = pieceSet x c b s (Encodable.encode (Sum.inr (n, p.1, p.2) : RefineCode)) := by
  unfold pieceSet refineCode
  simp only [Encodable.encodek, Option.getD_some]
  refine upper_eq (.of_forall fun j => ?_)
  have : blockPiece c b (x.primary.finite j s.1) (x.primary.scale j) s.2 n = some (pieceOf x s.1 s.2 c.key.requests i r j) := by
    unfold blockPiece; rw [hn]; exact P1179.pieces_get hi
  simp [refinedCell, this, min_eq_left hp.le]

theorem Port.parts {ω : Ω} {F : ℕ → List (ℕ × ℕ)} {l : ℝ} {d : Bool} {p p' : ℚ × ℚ → Set ST1.Sphere} (h : Port x ω F l d p) (hp : ∀ q : ℚ × ℚ, q.2 < 1 → p q = p' q) : Port x ω F l d p' :=
  ⟨h.covers, fun α β h0 h1 h2 => (h.places α β h0 h1 h2).trans (iInter₂_congr fun q hq => hp q hq.2.1)⟩

/-- **The rings with one number were found on one side.** -/
theorem side_twin (hs : SameLocal e e') (hN : P1629.Normal e.1) (hL : P1800.Large e.1) {X X' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} (hx : e.1.Realized X P m) (hx' : e'.1.Realized X' P' m')
    (hn : (groupOf e)[n]? = some i) (hn' : (groupOf e')[n]? = some i') (hi : (mosaicRequests e.1.key.requests)[i]? = some r) (hi' : (mosaicRequests e'.1.key.requests)[i']? = some r') :
    decide (Wiring.FoundRight (readMosaicPiece X P (mosaicRequests e.1.key.requests) m i r)) = decide (Wiring.FoundRight (readMosaicPiece X' P' (mosaicRequests e'.1.key.requests) m' i' r')) := by
  have h1 : Wiring.tables e = Wiring.tables e' := congrArg Prod.fst hs.1
  have h2 : K16.tableAt e' X' P' m' ∈ Wiring.tables e := h1 ▸ ⟨X', P', m', hx', rfl⟩
  rw [K16.table_one hN hL hx, mem_singleton_iff] at h2
  have h3 := congrArg (fun M => (M[n]?).map fun row => (row[n]?).map Prod.fst) h2
  unfold K16.tableAt at h3
  have g : (e.1.groups.getD e.2.val [])[n]? = some i := hn
  have g' : (e'.1.groups.getD e'.2.val [])[n]? = some i' := hn'
  simp only [List.getElem?_map, g, g', Option.map_some, Option.some.injEq, Wiring.linkAt, P1179.pieces_get hi, P1179.pieces_get hi'] at h3
  exact h3.symm

/-- The length of a ring piece is the value of its row. -/
theorem ring_value {c : FiniteChartCode} {b : Fin c.blocks} {s : Ω × MosaicMarks} (B : Basics x L c b s) {l : ℝ} {d : Bool} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hr : r.isChunk = true)
    (h : RingAt x s.1 s.2 c.key.requests i r l d) {k : ℕ} (hk : c.rows[b][k]? = some (.outer (chunkRank (mosaicRequests c.key.requests) i))) : l = rowValue c (L.cut c s).1 (.outer (chunkRank (mosaicRequests c.key.requests) i)) := by
  refine tendsto_nhds_unique h.size ((B.2.1 _ (List.mem_of_getElem? hk)).congr fun j => ?_)
  simp only [slotRowValue]
  have := P1345.piece_rank (x.primary.finite j s.1) (x.primary.scale j) s.2 hi hr
  change pieceWithChunk (finiteMosaicPieces _ _ c.key.requests s.2) _ = _ at this
  erw [this]
  simp

/-- **Rings of twin blocks.** -/
theorem rings_twin (ht : 0 < t) (hs : SameLocal e e') (hP : ∀ p, pieceSet y e'.1 e'.2 q.2 p = affineSphere z a ⁻¹' pieceSet x e.1 e.2 q.1 p) (hC : TwinChunks x y L N t e e' q) (hc : ∀ g ∈ e.1.groups, g.Nodup) (hc' : ∀ g ∈ e'.1.groups, g.Nodup)
    (Rx : Rings x L e.1 e.2 q.1) (Ry : Rings y N e'.1 e'.2 q.2) (Bx : Basics x L e.1 e.2 q.1) (By : Basics y N e'.1 e'.2 q.2) (hN : P1629.Normal e.1) : RingRims x y L N t z a e e' q := by
  rintro n i i' hn hn' ⟨r, hi, hr⟩ o ho
  obtain ⟨j, j1⟩ := Rx.1.exists
  obtain ⟨j', j2⟩ := Ry.1.exists
  have hr : r.isChunk = true := hr
  obtain ⟨r', hi'⟩ : ∃ r', (mosaicRequests e'.1.key.requests)[i']? = some r' := by
    have h := congrArg (fun l => l[n]?) hs.2.1
    unfold blockKinds at h
    simp only [List.getElem?_map] at h
    rw [show (e.1.groups.getD e.2.val [])[n]? = some i from hn, show (e'.1.groups.getD e'.2.val [])[n]? = some i' from hn'] at h
    simp only [Option.map_some, hi, Option.some.injEq] at h
    obtain ⟨r', h1, -⟩ := Option.map_eq_some_iff.1 h.symm
    exact ⟨r', h1⟩
  obtain ⟨hr', k, k1, k2⟩ := outer_rows hs j1 j2 hc hc' hn hn' hi hi' hr
  obtain ⟨l, d, A⟩ := Rx.2.2 i r hi hr
  obtain ⟨l', d', A'⟩ := Ry.2.2 i' r' hi' hr'
  have e1 := ring_value Bx hi hr A k1
  have e2 := ring_value By hi' hr' A' k2
  have hl : l' = l / t := by rw [e1, e2]; exact hC.1 k _ _ k1 k2
  have hd : d' = d := by
    obtain ⟨u, u1, u2⟩ := (Rx.1.and A.side).exists
    obtain ⟨v, v1, v2⟩ := (Ry.1.and A'.side).exists
    have h := side_twin hs hN Rx.2.1 u1 v1 hn hn' hi hi'
    rw [u2, v2] at h
    exact (Bool.not_inj h).symm
  subst hd
  exact converts_of ht A.pos ((A.ports o ho).parts fun p hp => part_piece hn hi hp) ((A'.ports o ho).parts fun p hp => part_piece hn' hi' hp) hl fun p => hP _

end twins

/-- **The interfaces created by rings convert between twin blocks, for normal codes.** -/
theorem Gap3N_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : Gap3N := by
  have b1 := rings_ae h1 h3
  have b2 := basics_ae h1 h3
  intro κ κ' Ω Ω' _ _ x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A _ μ q hμ hq h1 h2 hf
  filter_upwards [along b1 hx hq.fst h1, along b1 hy hq.snd h2, along b2 hx hq.fst h1, along b2 hy hq.snd h2] with i a1 a1' a2 a2' e e' hp hn hT hS hC hN
  have hc : e.1.Separable := hp.1.1
  have hc' : e'.1.Separable := hp.2.1.1
  have hR : e.1.HasReservoir := by first | exact hp.1.2 | exact hp.1.2.1
  have hR' : e'.1.HasReservoir := by first | exact hp.2.1.2 | exact hp.2.1.2.1
  obtain ⟨-, -, hl, hg, hg', -, hP, -⟩ := id hp
  exact rings_twin ht hl hP hC hc.2.2.1.1.2 hc'.2.2.1.1.2 (a1 e.1 hc hR hg.1 e.2) (a1' e'.1 hc' hR' hg'.1 e'.2) (a2 e.1 hc hR hg.1 e.2) (a2' e'.1 hc' hR' hg'.1 e'.2) hN

end CriticalFK.P2201
#print axioms CriticalFK.P2201.Gap3N_of

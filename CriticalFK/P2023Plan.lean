import CriticalFK.P2023Perimeter
import CriticalFK.P2023Rank
import CriticalFK.P2081One
import CriticalFK.P2137Users

/-! PLAN of P2023 for `P1998.Gap1` (lengths in twin blocks). PROVED: the first half `OnTwins TwinPerimeters` (`P2023Perimeter.perimeters_of`), the bookkeeping of the second half (`P2023Rank.same_position`: chunk number n sits at one
position k in both blocks; `row_chunk`: rows are chunks) and the assembly below. Open: three independent statements. Idea of the second half: a slice of a ring is an arc of a loop, its value is the critical length of this arc, and this length
is seen in every small neighbourhood of the arc, from either side of the loop. The ring of x and the ring of y share only this arc; the loops may differ elsewhere, and the disks behind the rings may lie on different sides. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2023
open I01 P701 P1622 P1998
open IGBlueprint hiding Wall
open S11 (QuantumChart)
open S04 (boundaryCircle boundaryLabel)
open P2067 (Toured ringPath)
open P2153 (isC isC_some)

/-- The two charts q false, q true of the field g fill the two sides of one closed curve, and both give the same length on it. -/
structure TwoSided (g : PlaneField) (q : Bool → QuantumChart) : Prop where
  fits : ∀ s, ∃ D, P223.Fits (q s) D
  pulls : ∀ s, (q s).Pulls 2 g (S05.unitField 2 (q s).disk)
  good : ∀ s, P223.GoodDisk (q s).disk
  curve : (q true).embed '' boundaryCircle = (q false).embed '' boundaryCircle
  cover : (q false).embed '' IGBlueprint.D ∪ (q true).embed '' IGBlueprint.D ∪ (q false).embed '' boundaryCircle = univ
  apart : Disjoint ((q false).embed '' IGBlueprint.D) ((q true).embed '' IGBlueprint.D)
  length : ((q true).disk.2.2 : Measure ℂ).map (q true).embed = ((q false).disk.2.2 : Measure ℂ).map (q false).embed

/-- The arc of the rim from the fraction u to the fraction w of its length, counted from the point p in the direction l. -/
def arcOf (q : QuantumChart) (p : ℂ) (l : Bool) (u w : ℝ) : Set Sph :=
  (fun T => q.embed (boundaryLabel (q.disk.2.2 : Measure ℂ) p (P1480.turnTo l T))) '' Icc u w

/-- VALUE OF A SLICE (one surface). At almost every stable chart the piece k of the block b, if it is a ring or a slice of a ring, is in the limit the arc from u to w of the rim of a fresh caller d, and the value of its row is (w - u) times
the length of this rim. Idea: repeat the proof of `P2137.part_ae` (`P2137Users`: `finite_pick`, `step_run`, `central_run`; there d is the child behind the jump, or [], and (u,w) = `spotOf`), with s = 0, t = 1 and `P2081.limit_all` for the
whole piece. The finite value is ⌊R w⌋ - ⌊R u⌋ with R the number of outer bases of the ring (`readMosaicPiece`, `P1867.outer_ends`); R / P tends to the perimeter of the node d (`P1311.ring_limit`, `P1311.chunk_limit`, `P1681.ring_limits`,
`SliceBalance`; central: `palmBlue`), which is the length of the rim (`K13.Visit.Shows`, field `sides` at t = 0, for a fresh visit, `P2137.newborn`). The row of the limit cut is the limit of the finite rows: `P1772.cut_limit` with
`compiledRow_correct` (c is compilable), as in `P2153Join.Calm.row`, `P865.outer_value`. Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap1 : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L →
  ∀ c : FiniteChartCode, c.Separable → c.HasReservoir → ∀ᵐ s ∂allChartMeasure x.primary c, ∀ (b : Fin c.blocks) (k i : ℕ) (r : MosaicRequest),
    (c.groups.getD b.val [])[k]? = some i → (mosaicRequests c.key.requests)[i]? = some r → r.isChunk = true →
      ∃ (d : S12.Address) (u w : ℝ), P2137.Own (x.primary.limit s.1).tree d ∧ 0 ≤ u ∧ u < w ∧ w ≤ 1 ∧ ∀ D V, Toured (surfaceInput x s.1) D V →
        wholePiece x c b s k = ringPath (surfaceInput x s.1) D V d '' Icc u w ∧
        P1624.rowValue c (L.cut c s).1 (.outer (chunkRank (mosaicRequests c.key.requests) i)) = (w - u) * ((K13.rim D.1 (V d).caller : Measure ℂ) univ).toReal

/-- BOTH SIDES OF A LOOP (one surface). For almost every sample there is an exploration with its visits such that every fresh caller d has a partner chart on the other side of its loop, which reads the same real field and gives the same length
on the loop. Idea: `Toured` and good disks as in `P2081.known_ae` (`P589.surface_explored`, `P1992.sound_ae`, field `disks` of `Rimmed`; `P231.fits_slot`). The rim of d is a loop of the collection (`P1827.loop_of_wall`,
`P1889.painted_core`). The cut identity (first clause of S08.P5_9) gives for ALL loops at once two disks with `S08.ActualPair` (as in `P189.length_core`, `P189.all_loops`): the clause on the labels says that both lengths have the same image on the sphere,
since each is the image of the uniform measure under its label times the common total. `P1967Cut` turns `InteriorCut` into a `QuantumChart` (`cut_fits`,
`cut_pulls`, for any Möbius chart N, here the one of the marks; the height is `P1897.upD`, `upD_good`); good disk by the law of the pair (`P223.goodSet_ae`, as `ProperPair` in P189). On the side of d the two charts have one domain, so `P223.length_local` with O = ⊤ compares them. Law of the sphere: `K13.surface_onSphere`. -/
def Gap2 : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x → ∀ᵐ ω ∂x.primary.law, ∃ D V, Toured (surfaceInput x ω) D V ∧
  ∀ d, P2137.Own (x.primary.limit ω).tree d → ∃ q' : QuantumChart, TwoSided (realMarks x ω) fun s => if s then q' else K13.quantum D.1 (V d).caller

/-- A COMMON ARC HAS ONE LENGTH (deterministic, no probability). Two fields agree in U up to the similarity w ↦ z + a w and the constant - log t; each has a curve with charts on both sides; an arc of the second curve lies in U and is the
preimage of an arc of the first one. Then their lengths have the ratio t. Idea: (1) move the charts of g by `P1897.mvC`, `mvC_fits`, `mvC_pulls`, `upD`, `upD_good`: now both fields are equal in U and the arcs are one set J. (2) Leave out the
ends of both arcs. Near another point p of J both curves are J (the rest of each curve is closed and does not contain p). In a small ball O about p each side of a curve is one connected piece touching p (half disks of the charts, `Fits` with
`embed` injective on the closed disk), so each side of the second curve is inside of O a side of the first one, and both sides of the second curve cannot be the same one, by `cover` and `apart`. (3) `P223.length_local` in O; the field `length`
removes the choice of the side. (4) Countably many O cover J without the ends, and points have length zero (`CircleLength`); the length of an arc is `P2081.arc_length`, `P2081.label_image`. No whole circle is excluded. -/
def Gap3 : Prop := ∀ (g g' : PlaneField) (q q' : Bool → QuantumChart), TwoSided g q → TwoSided g' q' →
  ∀ (z a : ℂ) (t : ℝ) (U : IGBlueprint.Window), a ≠ 0 → 0 < t →
    restrictField U g' = restrictField U (shift (MoT.S03F1.comp ⊤ (fun w => z + a * w) g) (2 * Real.log ‖a‖ + -Real.log t)) →
    ∀ p ∈ boundaryCircle, ∀ p' ∈ boundaryCircle, ∀ (l l' : Bool) (u w u' w' : ℝ), 0 ≤ u → u < w → w ≤ 1 → 0 ≤ u' → u' < w' → w' ≤ 1 →
      arcOf (q' false) p' l' u' w' = affineSphere z a ⁻¹' arcOf (q false) p l u w → arcOf (q' false) p' l' u' w' ⊆ pt '' points U →
        (w' - u') * (((q' false).disk.2.2 : Measure ℂ) univ).toReal = (w - u) * (((q false).disk.2.2 : Measure ℂ) univ).toReal / t

/-- The whole piece is one of the refined pieces. -/
theorem whole_piece {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {s : Ω × MosaicMarks} (k : ℕ) :
    pieceSet x c b s (Encodable.encode (.inr (k,0,1) : RefineCode)) = wholePiece x c b s k := by
  rw [← P1996.limit_whole]
  unfold pieceSet refineCode P1996.limitOf
  rw [Encodable.encodek]; rfl

theorem chunks_of (g1 : CriticalFK.P2023.Gap1) (g2 : CriticalFK.P2023.Gap2) (g3 : CriticalFK.P2023.Gap3) : OnTwins TwinChunks := by
  intro κ κ' Ω Ω' _ _ x y T T' F F' L N t hx hy ht _ z a K U ha _ _ A _ μ q _ hq q1 q2 hf
  have := P599.Cut.markLaw_sfinite
  have up : ∀ {P : Ω → Prop}, (∀ᵐ ω ∂x.primary.law, P ω) → ∀ᵐ i ∂μ, P (q i).1.1 := fun {P} h =>
    ae_of_ae_map hq.fst.aemeasurable (q1.ae_le (Measure.quasiMeasurePreserving_fst.ae h))
  have up' : ∀ {P : Ω' → Prop}, (∀ᵐ ω ∂y.primary.law, P ω) → ∀ᵐ i ∂μ, P (q i).2.1 := fun {P} h =>
    ae_of_ae_map hq.snd.aemeasurable (q2.ae_le (Measure.quasiMeasurePreserving_fst.ae h))
  have hO : P1624.OnSurfaces fun {Ω} _ x L c b s => ∀ (k i : ℕ) (r : MosaicRequest),
      (c.groups.getD b.val [])[k]? = some i → (mosaicRequests c.key.requests)[i]? = some r → r.isChunk = true →
      ∃ (d : S12.Address) (u w : ℝ), P2137.Own (x.primary.limit s.1).tree d ∧ 0 ≤ u ∧ u < w ∧ w ≤ 1 ∧ ∀ D V, Toured (surfaceInput x s.1) D V →
        wholePiece x c b s k = ringPath (surfaceInput x s.1) D V d '' Icc u w ∧
        P1624.rowValue c (L.cut c s).1 (.outer (chunkRank (mosaicRequests c.key.requests) i)) = (w - u) * ((K13.rim D.1 (V d).caller : Measure ℂ) univ).toReal :=
    fun κ Ω _ x T F L hb c hc hr => g1 κ Ω x T F L hb c hc hr
  filter_upwards [P1624.along hO hx hq.fst q1, P1624.along hO hy hq.snd q2, up (g2 κ Ω x hx.1), up' (g2 κ' Ω' y hy.1), hf]
    with i ex ey ⟨D, V, T₁, s1⟩ ⟨D', V', T₂, s2⟩ hf e e' hp _
  obtain ⟨⟨hc, hr, -⟩, ⟨hc', hr', -⟩, hloc, hg, hg', ⟨C, -, hCU, hC'⟩, -, hw⟩ := hp
  obtain ⟨n1, h1⟩ := mem_iUnion.1 hg.1
  obtain ⟨n2, h2⟩ := mem_iUnion.1 hg'.1
  obtain ⟨j1, h1⟩ := (h1 : ∀ᶠ j in atTop, _).exists
  obtain ⟨j2, h2⟩ := (h2 : ∀ᶠ j in atTop, _).exists
  have key : ∀ (k : ℕ) j j', (compiledLayout e.1 e.2).chunks[k]? = some j → (compiledLayout e'.1 e'.2).chunks[k]? = some j' →
      P1624.rowValue e'.1 (N.cut e'.1 (q i).2).1 (.outer j') = P1624.rowValue e.1 (L.cut e.1 (q i).1).1 (.outer j) / t := by
    intro n j j' hj hj'
    obtain ⟨k, m, m', k1, k2, k3, k4, k5, k6⟩ := same_position hc hc' hloc h1.2 h2.2 hj hj'
    obtain ⟨r, r1, r2⟩ := isC_some k3
    obtain ⟨r', r1', r2'⟩ := isC_some k4
    obtain ⟨d, u, w, d1, d2, d3, d4, d5⟩ := ex e.1 hc hr hg.1 e.2 k m r k1 r1 r2
    obtain ⟨d', u', w', d1', d2', d3', d4', d5'⟩ := ey e'.1 hc' hr' hg'.1 e'.2 k m' r' k2 r1' r2'
    obtain ⟨p1, p2⟩ := d5 D V T₁
    obtain ⟨p1', p2'⟩ := d5' D' V' T₂
    obtain ⟨c1, S⟩ := s1 d d1
    obtain ⟨c2, S'⟩ := s2 d' d1'
    rw [k5, k6, p2, p2']
    have hW := hw k
    have hU : wholePiece y e'.1 e'.2 (q i).2 k ⊆ pt '' points U := by
      rw [← whole_piece]; exact (hC' _).trans (image_mono hCU)
    rw [p1'] at hU
    rw [p1, p1'] at hW
    exact g3 _ _ _ _ S S' z a t U ha ht hf _ (P2137.newborn (P2137.tour_of T₁) d1).circle _ (P2137.newborn (P2137.tour_of T₂) d1').circle
      (P2067.turned (surfaceInput x (q i).1.1) d) (P2067.turned (surfaceInput y (q i).2.1) d') u w u' w' d2 d3 d4 d2' d3' d4' hW hU
  refine ⟨fun k j j' hj hj' => ?_, key⟩
  obtain ⟨n, a1, a2, b1, b2, b3, b4⟩ := row_chunk hloc hj hj' (by
    rintro p v (rfl | rfl) hv
    · exact outer_bound hc h1.2 _ hv
    · exact outer_bound hc' h2.2 _ hv)
  have := key n a1 a2 b1 b2
  rwa [b3, b4] at this

/-- **`P1998.Gap1`** from the three gaps and the named steps of the areas. -/
theorem Gap1_plan (g1 : CriticalFK.P2023.Gap1) (g2 : CriticalFK.P2023.Gap2) (g3 : CriticalFK.P2023.Gap3)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hT : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9)
    (hW : CriticalFK.S43.WholePlane) (hM : CriticalFK.S43.WholePlaneMobius) : CriticalFK.P1998.Gap1 :=
  ⟨perimeters_of h1 h3 hT h9 hW hM, chunks_of g1 g2 g3⟩

end CriticalFK.P2023
#print axioms CriticalFK.P2023.Gap1_plan

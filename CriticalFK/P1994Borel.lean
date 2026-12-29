import CriticalFK.P886
import CriticalFK.P1291Limit
import CriticalFK.P598Reading

/-! P1994: the good charts are a Borel set of samples and marks, for surfaces of every kind. The covering of K reads the places of the
uncovered flags and of all pieces with their stars; both are compact parts of the countable codes of P536. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CriticalFK.P1994
open I01 P536

/-- `blockRegion`, read from the code of the pieces. -/
def codeRegion (c : FiniteChartCode) (b : Fin c.blocks) (d : Code) : Set (ST1.FlagSphere d.map.1.val) :=
  ⋃ k : ℕ, (((c.groups.getD b.val [])[k]?).map fun i => P536.part false i d ∪ P536.part true i d).getD ∅

/-- `P591.uncovered`, read from the code of the pieces. -/
def codeOut (c : FiniteChartCode) (b : Fin c.blocks) (d : Code) : Set (ST1.FlagSphere d.map.1.val) :=
  ⋃ t : ST1.Flag (ST4.size d.1), ⋃ (_ : ¬ range (ST1.flagInclusion d.map.1.val t) ⊆ codeRegion c b d),
    range (ST1.flagInclusion d.map.1.val t)

theorem codeOut_compact (c : FiniteChartCode) (b : Fin c.blocks) (d : Code) : IsCompact (codeOut c b d) := by
  refine isCompact_iUnion fun t => ?_
  by_cases h : range (ST1.flagInclusion d.map.1.val t) ⊆ codeRegion c b d
  · simp [h]
  · simpa only [h, not_false_eq_true, iUnion_true] using isCompact_range (P536.flag_continuous d.map t)

theorem codeRegion_eq (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    codeRegion c b (codeOf P c.key.requests x m) = blockRegion c b x P m := by
  unfold codeRegion blockRegion
  refine iUnion_congr fun k => ?_
  unfold blockPiece
  cases (c.groups.getD b.val [])[k]? with
  | none => rfl
  | some i =>
    simp only [Option.map_some, Option.getD_some, Option.bind_eq_bind, Option.bind_some]
    refine (congrArg₂ (· ∪ ·) (part_codeOf false P c.key.requests i x m) (part_codeOf true P c.key.requests i x m)).trans ?_
    unfold mosaicPieceAt
    cases (finiteMosaicPieces x P c.key.requests m)[i]? with
    | none => exact union_self ∅
    | some p => rfl

theorem codeOut_eq (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    codeOut c b (codeOf P c.key.requests x m) = P591.uncovered c b x P m := by
  unfold codeOut P591.uncovered
  rw [codeRegion_eq]
  rfl

variable {Ω : Type} [MeasurableSpace Ω]

/-- Places of a sequence of random compact sets. -/
theorem places_measurable {A : ℕ → Ω × MosaicMarks → Set ST1.Sphere} (h : ∀ j, Hits fun (_ : ℕ) z => A j z) :
    Measurable fun z => P591.placesOf (spatialUpperLimit fun j => A j z) := by
  have hH := Hits.upper h
  refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
  obtain ⟨F, hF, hF', hFU, -⟩ := (P591.ballUnion_open i).exists_iUnion_isClosed
  have he : (fun z => P591.placesOf (spatialUpperLimit fun j => A j z) i) ⁻¹' {true} =
      ⋃ n, {z | ((spatialUpperLimit fun j => A j z) ∩ F n).Nonempty} := by
    ext z
    simp only [mem_preimage, P591.placesOf, mem_singleton_iff, decide_eq_true_eq, mem_iUnion, mem_ofPred_eq]
    rw [← hFU, inter_iUnion, nonempty_iUnion]
  rw [he]
  exact MeasurableSet.iUnion fun n => hH 0 _ (hF n).isCompact

variable {κ : SurfaceKind} {x : RawSurfaceData Ω}

theorem out_measurable (hx : IsSurface κ x) (c : FiniteChartCode) (b : Fin c.blocks) :
    Measurable fun z : Ω × MosaicMarks => P591.placesOf (spatialUpperLimit fun j => x.primary.placement z.1 j ''
      P591.uncovered c b (x.primary.finite j z.1) (x.primary.scale j) z.2) := by
  obtain ⟨hf, -, hc⟩ := P886.surface_borel κ x hx
  refine places_measurable fun j _ C hC => ?_
  have h := placed_hit x.primary j c.key.requests (hf j) (hc j).1 (codeOut c b) (codeOut_compact c b) hC
  convert h using 4 with z
  exact congrArg (fun S => x.primary.placement z.1 j '' S ∩ C) (codeOut_eq c b (x.primary.finite j z.1) (x.primary.scale j) z.2).symm

theorem piece_measurable (hx : IsSurface κ x) (c : FiniteChartCode) (i : ℕ) :
    Measurable fun z : Ω × MosaicMarks => P591.placesOf (spatialUpperLimit fun j => x.primary.placement z.1 j ''
      P591.pieceRegion c i (x.primary.finite j z.1) (x.primary.scale j) z.2) := by
  obtain ⟨hf, -, hc⟩ := P886.surface_borel κ x hx
  refine places_measurable fun j _ C hC => ?_
  have h := ((cell_hits x.primary j c.key.requests (hf j) (hc j).1).union (star_hits x.primary j c.key.requests (hf j) (hc j).1)) i C hC
  convert h using 4 with z
  refine congrArg (· ∩ C) ?_
  unfold retainedCell retainedStar mosaicPieceAt P591.pieceRegion
  dsimp only
  cases (finiteMosaicPieces (x.primary.finite j z.1) (x.primary.scale j) c.key.requests z.2)[i]? with
  | none => simp only [Option.map_none, Option.getD_none, image_empty, union_self]
  | some p => exact image_union _ _ _

/-- **Good charts are Borel.** -/
theorem good_measurable (hx : IsSurface κ x) (g : ReadChart) {K : Set ℂ} (hK : IsCompact K) (W : Set ℂ) (q : LocalChartType) :
    MeasurableSet {z : Ω × MosaicMarks | P598.Good g x K W q z} := by
  obtain ⟨c, b⟩ := q
  obtain ⟨hf, hs, hc⟩ := P886.surface_borel κ x hx
  have hg (A : Ω × MosaicMarks → ℕ → Bool) (hA : Measurable A) :
      Measurable fun z : Ω × MosaicMarks => P591.gaugeRead g ((x.sphere z.1).1, A z) :=
    (P591.gaugeRead_measurable g).comp ((measurable_fst.comp (hs.comp measurable_fst)).prodMk hA)
  have h1 : MeasurableSet {z : Ω × MosaicMarks | BlockProtects g x c b K z} := by
    simp only [P591.protects_iff g x c b K hK]
    exact P591.protects_measurable (hg _ (out_measurable hx c b)) (fun i => hg _ (piece_measurable hx c i)) _ _
  have h2 : MeasurableSet {z : Ω × MosaicMarks | ∃ bound, z ∈ stableChartEvent x.primary c bound} := by
    rw [ofPred_exists]
    exact .iUnion fun bound => P1291.stable_measurable x.primary hf c bound
  have h3 : MeasurableSet {z : Ω × MosaicMarks | P598.PlacesInside W (blockPlaces g x c b z)} :=
    P886.blockPlaces_measurable x hf hc hs g c b (P598.placesInside_measurable W)
  exact ((MeasurableSet.const _).inter (h2.inter h1)).inter ((MeasurableSet.const _).inter h3)

end CriticalFK.P1994
#print axioms CriticalFK.P1994.good_measurable

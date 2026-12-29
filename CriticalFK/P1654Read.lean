import CriticalFK.P1652Read
import CriticalFK.P1302Borel
import CriticalFK.P1115
import CriticalFK.P1654Sets

/-! P1654: cells, stars, areas and perimeters of a mosaic as Borel functions of (finite map, chart, mark). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1654
open I01 P1382 P1652 P564

/-- The tape which is used as a standard. -/
abbrev base {k : ℕ} (M : ST1.F (ST4.size k)) : Tape M := (ST1.cornerMarks _,0)

/-- Shape of the map with one piece of the mosaic. -/
abbrev PieceCode := Σ k : ℕ, Σ M : ST1.F (ST4.size k), Σ t : ST1.Flag (ST4.size k),
  Option (MosaicPiece (tapeAt M t (base M)))
instance : MeasurableSpace PieceCode := ⊤
instance : DiscreteMeasurableSpace PieceCode := ⟨fun _ => trivial⟩

def codeOf (i : ℕ) (x : PalmSample) (l : List (MosaicPiece x)) : PieceCode :=
  ⟨x.1, x.2.1.1.1, x.2.2, (l.map (conv (M := x.2.1.1.1) (t := x.2.2) (x.2.1.1.2,x.2.1.2) (base x.2.1.1.1)))[i]?⟩

/-- A chart code which has the request h and nothing else. -/
def plain (h : ℕ) : FiniteChartCode := ⟨⟨h,[]⟩,[],[],[],[]⟩

theorem codeOf_measurable (P : ℝ) (h i : ℕ) : Measurable fun z : PalmSample × MosaicMarks =>
    codeOf i z.1 (finiteMosaicPieces z.1 P h z.2) := by
  refine P1302.pieces_reader (plain h) P (codeOf i) fun M t u v l => ?_
  simp only [codeOf, List.map_map]
  rfl

theorem mem_of_code {T : ∀ k (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)),
      Option (MosaicPiece (tapeAt M t (base M))) → Set C(Src M, ST1.Sphere)}
    {k : ℕ} {M : ST1.F (ST4.size k)} {t t' : ST1.Flag (ST4.size k)}
    {o : Option (MosaicPiece (tapeAt M t (base M)))} {o' : Option (MosaicPiece (tapeAt M t' (base M)))}
    (e : (⟨k,M,t,o⟩ : PieceCode) = ⟨k,M,t',o'⟩) {H : C(Src M, ST1.Sphere)} (h : H ∈ T k M t' o') :
    H ∈ T k M t o := by
  cases e
  exact h

/-- Conditions on the placement which depend on the shape of the map and on one piece. -/
theorem piece_measurable (P : ℝ) (h i : ℕ)
    {T : ∀ k (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)),
      Option (MosaicPiece (tapeAt M t (base M))) → Set C(Src M, ST1.Sphere)}
    (hT : ∀ k M t o, MeasurableSet (T k M t o)) :
    MeasurableSet {s : StagePart × MosaicMarks | placeRead s.1 ∈ T s.1.1.1 s.1.1.2.1.1.1 s.1.1.2.2
      (codeOf i s.1.1 (finiteMosaicPieces s.1.1 P h s.2)).2.2.2} := by
  let d : PalmSample × MosaicMarks → PieceCode := fun z => codeOf i z.1 (finiteMosaicPieces z.1 P h z.2)
  have hd : Measurable d := codeOf_measurable P h i
  let U : PieceCode → ∀ k (M : ST1.F (ST4.size k)), Set C(Src M, ST1.Sphere) := fun c k M =>
    {H | ∀ t o, (⟨k,M,t,o⟩ : PieceCode) = c → H ∈ T k M t o}
  have hU : ∀ c k M, MeasurableSet (U c k M) := by
    intro c k M
    by_cases h : ∃ t o, (⟨k,M,t,o⟩ : PieceCode) = c
    · obtain ⟨t,o,rfl⟩ := h
      convert hT k M t o using 1
      ext H
      refine ⟨fun h => h t o rfl, fun h t' o' ho => ?_⟩
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at ho
      obtain ⟨rfl, ho⟩ := ho
      obtain rfl := eq_of_heq ho
      exact h
    · convert MeasurableSet.univ using 1
      exact eq_univ_of_forall fun H t o ho => absurd ⟨t,o,ho⟩ h
  have he : {s : StagePart × MosaicMarks | placeRead s.1 ∈ T s.1.1.1 s.1.1.2.1.1.1 s.1.1.2.2
      (codeOf i s.1.1 (finiteMosaicPieces s.1.1 P h s.2)).2.2.2} =
      ⋃ c : PieceCode, {s : StagePart × MosaicMarks | d (s.1.1,s.2) = c} ∩
        {s | placeRead s.1 ∈ U c s.1.1.1 s.1.1.2.1.1.1} := by
    ext s
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · refine fun h => ⟨d (s.1.1,s.2),rfl,fun t o ho => ?_⟩
      exact mem_of_code (T := T) ho h
    · rintro ⟨c,h1,h2⟩
      exact h2 _ _ h1
  rw [he]
  exact MeasurableSet.iUnion fun c =>
    ((hd.comp (measurable_fst.fst.prodMk measurable_snd)) (measurableSet_singleton c)).inter
      (measurable_fst (shape_measurable (hU c)))

/-- The distance from q to the image of a fixed set is Borel in the placement. -/
theorem setDist_measurable {k : ℕ} {M : ST1.F (ST4.size k)} (q : ST1.Sphere) (K : Set (Src M)) :
    Measurable fun H : C(Src M, ST1.Sphere) => setDist q (H '' K) := by
  by_cases hK : K.Nonempty
  · have h1 : Measurable fun H : C(Src M, ST1.Sphere) => Metric.infDist q (H '' K) := by
      refine measurable_of_Iio fun r => ?_
      have : (fun H : C(Src M, ST1.Sphere) => Metric.infDist q (H '' K)) ⁻¹' Iio r =
          ⋃ p ∈ K, {H | dist q (H p) < r} := by
        ext H
        simp only [mem_preimage, mem_Iio, Metric.infDist_lt_iff (hK.image H), exists_mem_image, mem_iUnion,
          mem_ofPred_eq, exists_prop]
      rw [this]
      exact (isOpen_biUnion fun p _ => isOpen_lt (continuous_const.dist (continuous_eval_const p))
        continuous_const).measurableSet
    simp only [setDist, image_nonempty, hK, ite_true]
    exact (h1.min measurable_const).div_const 2
  · simp only [setDist, image_nonempty, hK, ite_false]
    exact measurable_const

/-- The placed set f(piece i). -/
def placed (f : ∀ {x : PalmSample}, MosaicPiece x → Set (Src x.2.1.1.1)) (P : ℝ) (h i : ℕ)
    (s : StagePart) (m : MosaicMarks) : Set ST1.Sphere :=
  ((mosaicPieceAt s.1 P h m i).map (fun a => placeRead s '' f a)).getD ∅

theorem placed_measurable (f : ∀ {x : PalmSample}, MosaicPiece x → Set (Src x.2.1.1.1))
    (hf : ∀ {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} (u v : Tape M)
      (p : MosaicPiece (tapeAt M t u)), f (conv u v p) = f p) (P : ℝ) (h i : ℕ) (q : ST1.Sphere) :
    Measurable fun z : StagePart × MosaicMarks => setDist q (placed f P h i z.1 z.2) := by
  intro A hA
  have := piece_measurable P h i (T := fun k M t o =>
    {H | setDist q (H '' ((o.map fun p => f p).getD ∅)) ∈ A}) fun k M t o => setDist_measurable q _ hA
  convert this using 1
  ext z
  simp only [mem_preimage, mem_ofPred_eq, placed, mosaicPieceAt, codeOf, List.getElem?_map]
  cases (finiteMosaicPieces z.1.1 P h z.2)[i]? with
  | none => simp
  | some p =>
    simp only [Option.map_some, Option.getD_some]
    rw [show f (conv (M := z.1.1.2.1.1.1) (t := z.1.1.2.2) (z.1.1.2.1.1.2,z.1.1.2.1.2)
      (base z.1.1.2.1.1.1) p) = f (x := z.1.1) p from
        hf (M := z.1.1.2.1.1.1) (t := z.1.1.2.2) (z.1.1.2.1.1.2,z.1.1.2.1.2) (base _) p]

theorem cell_conv' {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} (u v : Tape M)
    (p : MosaicPiece (tapeAt M t u)) : (conv u v p).cell = p.cell := P1115.cell_conv p

theorem star_conv {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} (u v : Tape M)
    (p : MosaicPiece (tapeAt M t u)) : (conv u v p).star = p.star := by
  unfold MosaicPiece.star
  rw [cell_conv']

theorem area_conv {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} (u v : Tape M) (P : ℝ)
    (p : MosaicPiece (tapeAt M t u)) : (conv u v p).area P = p.area P := by
  unfold MosaicPiece.area
  rw [cell_conv']

def areaAt (P : ℝ) (h i : ℕ) (x : PalmSample) (m : MosaicMarks) : ℝ≥0∞ :=
  ((mosaicPieceAt x P h m i).map (MosaicPiece.area P)).getD 0

def rimAt (P : ℝ) (h i : ℕ) (x : PalmSample) (m : MosaicMarks) : ℝ :=
  (((mosaicPieceAt x P h m i).bind (·.after)).map (fun z => (z.disk.filling.1:ℝ) / P)).getD 0

theorem areaAt_measurable (P : ℝ) (h i : ℕ) :
    Measurable fun z : PalmSample × MosaicMarks => areaAt P h i z.1 z.2 := by
  refine P1302.pieces_reader (plain h) P (fun x l => ((l[i]?).map (MosaicPiece.area P)).getD 0)
    fun M t u v l => ?_
  rw [List.getElem?_map]
  cases l[i]? with
  | none => rfl
  | some p => exact area_conv u v P p

theorem rimAt_measurable (P : ℝ) (h i : ℕ) :
    Measurable fun z : PalmSample × MosaicMarks => rimAt P h i z.1 z.2 := by
  refine P1302.pieces_reader (plain h) P (fun x l =>
    (((l[i]?).bind (·.after)).map (fun z => (z.disk.filling.1:ℝ) / P)).getD 0) fun M t u v l => ?_
  rw [List.getElem?_map]
  cases l[i]? <;> rfl

section Stage
variable {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks) (i : ℕ)

theorem placed_cell : placed MosaicPiece.cell (x.primary.scale j) h i (partOf (rawStage x j ω)) m =
    retainedCell x.primary j ω h m i := by
  unfold placed retainedCell
  rw [placeRead_eq]
  rfl

theorem placed_star : placed MosaicPiece.star (x.primary.scale j) h i (partOf (rawStage x j ω)) m =
    retainedStar x.primary j ω h m i := by
  unfold placed retainedStar
  rw [placeRead_eq]
  rfl

end Stage
end CriticalFK.P1654

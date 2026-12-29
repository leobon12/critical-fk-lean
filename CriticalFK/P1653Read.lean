import CriticalFK.P1115
import CriticalFK.P1382Place
import CriticalFK.P266Geometry
import CriticalFK.P1653Sets

/-! P1653: validity of all pieces and the truncated distances to a placed piece are Borel in (stage, marks). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P1653
open I01 P564 P1115

/-- Gluing for functions which do not see a change of the tape that keeps all callers of the request. -/
theorem glue_agree {B : Type} [MeasurableSpace B] (h : ℕ) {f : PalmSample → MosaicMarks → B}
    (hf : ∀ x, Measurable (f x))
    (hc : ∀ {k : ℕ} (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) (u v : Tape M), Agree h u v t →
      f (tapeAt M t u) = f (tapeAt M t v)) : Measurable fun z : PalmSample × MosaicMarks => f z.1 z.2 := by
  refine measurable_glue (admissibleCode_measurable h) hf ?_
  rintro ⟨k,⟨⟨M,a⟩,u⟩,t⟩ ⟨k',⟨⟨M',a'⟩,u'⟩,t'⟩ he
  obtain ⟨he, hs⟩ := Prod.mk.inj he
  simp only [sampleCode, Sigma.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Sigma.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  have hd := data_of_tapeData (u := (a,u)) (v := (a',u')) he
  rw [prefixChart_requests] at hd
  refine hc M t (a,u) (a',u') ⟨?_,?_,?_⟩
  · intro q hq
    have := hd _ (mem_prefixes hq le_rfl)
    simpa only [MosaicRequest.address, List.take_length] using this
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hq
    exact iff_of_eq (congrFun hs ⟨i,hi⟩)
  · intro q hq i hi
    exact congrArg Prod.fst (hd _ (mem_prefixes hq hi))

/-- All pieces of a request are valid. -/
def AllValid (P : ℝ) (h : ℕ) (x : PalmSample) (m : MosaicMarks) : Prop :=
  ∀ q ∈ finiteMosaicPieces x P h m, q.Valid P (mosaicRequests h) m

theorem allValid_measurable (P : ℝ) (h : ℕ) :
    Measurable fun z : PalmSample × MosaicMarks => AllValid P h z.1 z.2 := by
  refine glue_agree h (fun x => ?_) fun M t u v a => funext fun m => propext
    ⟨valid_clause a P m, valid_clause a.symm P m⟩
  refine P532.measurable_varying (f := fun m (ps : List (MosaicPiece x)) =>
    ∀ p ∈ ps, p.Valid P (mosaicRequests h) m) ?_ (P532.finiteMosaicPieces_measurable x P h)
  exact fun ps => Measurable.forall fun p => measurable_const.imp
    (P532.pieceValid_measurable x P (mosaicRequests h) p)

/-! The piece as a piece of the map with a fixed tape: a countable code. -/

abbrev baseTape {k : ℕ} (M : ST1.F (ST4.size k)) : Tape M := (ST1.cornerMarks _,0)

abbrev PieceCode := Σ k : ℕ, Σ M : ST1.F (ST4.size k), Σ t : ST1.Flag (ST4.size k),
  Option (MosaicPiece (tapeAt M t (baseTape M)))

instance : MeasurableSpace PieceCode := ⊤
instance : DiscreteMeasurableSpace PieceCode := ⟨fun _ => trivial⟩

def pieceCode (P : ℝ) (h i : ℕ) (x : PalmSample) (m : MosaicMarks) : PieceCode :=
  ⟨x.1, x.2.1.1.1, x.2.2, ((finiteMosaicPieces x P h m)[i]?).map
    (conv (M := x.2.1.1.1) (t := x.2.2) (x.2.1.1.2,x.2.1.2) (baseTape _))⟩

theorem pieceCode_measurable (P : ℝ) (h i : ℕ) :
    Measurable fun z : PalmSample × MosaicMarks => pieceCode P h i z.1 z.2 := by
  refine glue_agree h (fun x => ?_) fun {k} M t u v a => funext fun m => ?_
  · exact (measurable_of_countable (fun l : List (MosaicPiece x) => (⟨x.1, x.2.1.1.1, x.2.2, (l[i]?).map
      (conv (M := x.2.1.1.1) (t := x.2.2) (x.2.1.1.2,x.2.1.2) (baseTape _))⟩ : PieceCode))).comp
      (P532.finiteMosaicPieces_measurable x P h)
  · have h1 := pieces_agree a P m
    refine congrArg (fun o => (⟨k, M, t, o⟩ : PieceCode)) ?_
    change ((finiteMosaicPieces (tapeAt M t u) P h m)[i]?).map (conv u (baseTape M)) =
      ((finiteMosaicPieces (tapeAt M t v) P h m)[i]?).map (conv v (baseTape M))
    rw [h1, List.getElem?_map, Option.map_map]
    rfl

abbrev MapCode := Σ k : ℕ, ST1.F (ST4.size k)
abbrev MapCode.space (c : MapCode) : Type := ST1.FlagSphere (ST1.representative c.2).1.val
abbrev mapCode (x : PalmSample) : MapCode := ⟨x.1,x.2.1.1.1⟩

/-- The place of a point of the map c in the uniformized sphere of a sample with this map. -/
def pointAt (c : MapCode) (p : c.space) (x : PalmSample) : ST1.Sphere :=
  if h : c = mapCode x then
    ST4.uniformization (ST1.representative x.2.1.1.1).1 x.2.1.1.2 (h ▸ p : (mapCode x).space)
  else (0 : ℂ)

theorem pointAt_measurable (c : MapCode) (p : c.space) : Measurable (pointAt c p) := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  have h : Measurable fun y : ST1.Sample (ST4.size k) => pointAt c p ⟨k,((y,0),t)⟩ := by
    apply P191.measurable_sigma_out
    intro M
    by_cases hc : c = ⟨k,M⟩
    · subst hc
      have : (fun a : ST1.MarkTriple (ST1.representative M).1.val => pointAt ⟨k,M⟩ p ⟨k,((⟨M,a⟩,0),t)⟩) =
          fun a => ST4.uniformization (ST1.representative M).1 a p := funext fun a => dite_eq_left rfl
      rw [this]
      exact ((P266.uniformization_jointly_continuous _).comp (continuous_id.prodMk continuous_const)).measurable
    · have : (fun a : ST1.MarkTriple (ST1.representative M).1.val => pointAt c p ⟨k,((⟨M,a⟩,0),t)⟩) =
          fun _ => ((0 : ℂ) : ST1.Sphere) := funext fun a => dite_eq_right hc
      rw [this]
      exact measurable_const
  exact h.comp measurable_fst

/-- The cell of a code, a subset of its map. -/
def codeCell (q : PieceCode) : Set (MapCode.space ⟨q.1,q.2.1⟩) := (q.2.2.2.map (·.cell)).getD ∅

theorem exists_points {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] {S : Set X} (h : S.Nonempty) :
    ∃ p : ℕ → X, range p ⊆ S ∧ S ⊆ closure (range p) := by
  have := h.to_subtype
  refine ⟨fun n => (TopologicalSpace.denseSeq S n).val, range_subset_iff.2 fun n => Subtype.prop _, ?_⟩
  intro z hz
  have := image_closure_subset_closure_image (continuous_subtype_val (p := (· ∈ S)))
    ⟨⟨z,hz⟩, TopologicalSpace.denseRange_denseSeq S _, rfl⟩
  rwa [← range_comp] at this

/-- The piece number i, placed by the chart of a stage; empty if there is no such piece. -/
def stageCell (P : ℝ) (h i : ℕ) (s : RawStage) (m : MosaicMarks) : Set ST1.Sphere :=
  (((finiteMosaicPieces s.1 P h m)[i]?).map (fun q => s.2.1.2 '' q.placedCell)).getD ∅

theorem stageCell_eq (P : ℝ) (h i : ℕ) (s : RawStage) (m : MosaicMarks) :
    stageCell P h i s m = (fun p => s.2.1.2 (ST4.uniformization (ST1.representative s.1.2.1.1.1).1
      s.1.2.1.1.2 p)) '' codeCell (pieceCode P h i s.1 m) := by
  unfold stageCell codeCell pieceCode
  cases (finiteMosaicPieces s.1 P h m)[i]? with
  | none => exact (image_empty _).symm
  | some q =>
    have h1 : (conv (M := s.1.2.1.1.1) (t := s.1.2.2) (s.1.2.1.1.2,s.1.2.1.2) (baseTape _) q).cell = q.cell :=
      cell_conv (M := s.1.2.1.1.1) (t := s.1.2.2) (u := (s.1.2.1.1.2,s.1.2.1.2)) q
    refine (image_image _ _ q.cell).trans ?_
    exact congrArg (image fun p => s.2.1.2 (ST4.uniformization (ST1.representative s.1.2.1.1.1).1
      s.1.2.1.1.2 p)) h1.symm

theorem stageCell_nonempty (P : ℝ) (h i : ℕ) (s : RawStage) (m : MosaicMarks) :
    (stageCell P h i s m).Nonempty ↔ (codeCell (pieceCode P h i s.1 m)).Nonempty := by
  rw [stageCell_eq]
  exact image_nonempty

theorem nonempty_measurable (P : ℝ) (h i : ℕ) :
    Measurable fun z : RawStage × MosaicMarks => (stageCell P h i z.1 z.2).Nonempty := by
  simp only [stageCell_nonempty]
  exact (measurable_of_countable fun q : PieceCode => (codeCell q).Nonempty).comp
    ((pieceCode_measurable P h i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

theorem infDist_image {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] {ψ : X → Y} (hc : Continuous ψ)
    {S : Set X} {p : ℕ → X} (h1 : range p ⊆ S) (h2 : S ⊆ closure (range p)) (d : Y) :
    Metric.infDist d (ψ '' S) = ⨅ n, dist d (ψ (p n)) := by
  have h : closure (ψ '' S) = closure (range fun n => ψ (p n)) := by
    refine Subset.antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
    · refine (image_mono h2).trans ((image_closure_subset_closure_image hc).trans ?_)
      rw [← range_comp]; rfl
    · rintro _ ⟨n, rfl⟩
      exact ⟨p n, h1 ⟨n, rfl⟩, rfl⟩
  rw [← Metric.infDist_closure, h, Metric.infDist_closure, Metric.infDist_eq_iInf, iInf_range']

/-- The truncated distance, read through the code. -/
def codeCut (d : ST1.Sphere) (s : RawStage) (q : PieceCode) : ℝ :=
  if h : (codeCell q).Nonempty then
    min 1 (⨅ n, dist d (s.2.1.2 (pointAt ⟨q.1,q.2.1⟩ ((exists_points h).choose n) s.1))) else 0

theorem codeCut_measurable (d : ST1.Sphere) (q : PieceCode) : Measurable fun s => codeCut d s q := by
  unfold codeCut
  split
  · next h =>
    refine measurable_const.min (Measurable.iInf fun n => ?_)
    have h1 : Measurable fun s : RawStage => s.2.1.2 (pointAt ⟨q.1,q.2.1⟩ ((exists_points h).choose n) s.1) := by
      let _ : MeasurableSpace P1382.ChartPair := P1382.pairMeasurable
      let _ : MeasurableSpace SphereContinuous := borel _
      have : BorelSpace SphereContinuous := ⟨rfl⟩
      have h2 : Continuous fun p : SphereContinuous × ST1.Sphere => p.1 p.2 := continuous_eval
      have h3 : Measurable fun s : RawStage => s.2.1.2 := measurable_snd.fst.snd
      exact h2.measurable.comp (h3.prodMk ((pointAt_measurable _ _).comp measurable_fst))
    exact (continuous_const.dist continuous_id).measurable.comp h1
  · exact measurable_const

theorem cut_eq (P : ℝ) (h i : ℕ) (d : ST1.Sphere) (s : RawStage) (m : MosaicMarks) :
    cut d (stageCell P h i s m) = codeCut d s (pieceCode P h i s.1 m) := by
  by_cases h0 : (codeCell (pieceCode P h i s.1 m)).Nonempty
  · unfold codeCut
    rw [dite_eq_left h0]
    refine congrArg (min 1) ?_
    generalize hp : (exists_points h0).choose = p
    have hs : range p ⊆ _ ∧ _ ⊆ closure (range p) := hp ▸ (exists_points h0).choose_spec
    rw [stageCell_eq]
    have hc : Continuous fun p : ST1.FlagSphere (ST1.representative s.1.2.1.1.1).1.val =>
        s.2.1.2 (ST4.uniformization (ST1.representative s.1.2.1.1.1).1 s.1.2.1.1.2 p) := s.2.1.2.continuous.comp
      ((P266.uniformization_jointly_continuous _).comp (continuous_const.prodMk continuous_id))
    refine (infDist_image hc hs.1 hs.2 d).trans (iInf_congr fun n => ?_)
    have h2 : pointAt (mapCode s.1) (p n) s.1 =
        ST4.uniformization (ST1.representative s.1.2.1.1.1).1 s.1.2.1.1.2 (p n) := dite_eq_left rfl
    exact congrArg (fun w => dist d (s.2.1.2 w)) h2.symm
  · have h1 : stageCell P h i s m = ∅ := not_nonempty_iff_eq_empty.1 fun h2 =>
      h0 ((stageCell_nonempty P h i s m).1 h2)
    rw [h1, codeCut, dite_eq_right h0]
    simp [cut]

theorem cut_measurable (P : ℝ) (h i : ℕ) (d : ST1.Sphere) :
    Measurable fun z : RawStage × MosaicMarks => cut d (stageCell P h i z.1 z.2) := by
  simp only [cut_eq]
  have h1 : Measurable fun z : RawStage × MosaicMarks => pieceCode P h i z.1.1 z.2 :=
    (pieceCode_measurable P h i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact P564.measurable_varying (f := fun (z : RawStage × MosaicMarks) q => codeCut d z.1 q)
    (fun q => (codeCut_measurable d q).comp measurable_fst) h1

#print axioms cut_measurable
#print axioms allValid_measurable
end CriticalFK.P1653

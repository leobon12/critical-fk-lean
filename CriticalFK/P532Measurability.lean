import CriticalFK.P532Discrete

noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CriticalFK.P532
open I01

instance (x : PalmSample) : MeasurableSpace (List (MosaicPiece x)) := ⊤
instance (x : PalmSample) : DiscreteMeasurableSpace (List (MosaicPiece x)) :=
  ⟨fun _ => trivial⟩

/-- A fixed finite list of discrete readers is measurable jointly. -/
theorem pieceList_measurable {A Ω : Type*} [MeasurableSpace Ω] (x : PalmSample)
    (l : List A) (f : A → Ω → MosaicPiece x) (hf : ∀ a, Measurable (f a)) :
    Measurable fun m => l.map (fun a => f a m) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    exact (measurable_of_countable (fun z : MosaicPiece x × List (MosaicPiece x) =>
      z.1 :: z.2)).comp ((hf a).prodMk ih)

@[fun_prop] theorem finiteMosaicPieces_measurable (x : PalmSample) (P : ℝ) (h : ℕ) :
    Measurable (finiteMosaicPieces x P h) :=
  pieceList_measurable x (mosaicRequests h).zipIdx _
    (fun qi => readMosaicPiece_measurable x P (mosaicRequests h) qi.2 qi.1)

/-- The open scalar checks are measurable even on invalid raw pieces. -/
@[fun_prop] theorem pieceValid_measurable (x : PalmSample) (P : ℝ)
    (q : MosaicRequests) (p : MosaicPiece x) :
    Measurable fun m => p.Valid P q m := by
  unfold MosaicPiece.Valid
  apply Measurable.and measurable_const
  apply Measurable.and measurable_const
  apply Measurable.and measurable_const
  cases hr : p.request <;> simp only [hr] <;> fun_prop

@[fun_prop] theorem instructionInterior_measurable (x : PalmSample) (P : ℝ)
    (i : ℕ) (p : MosaicPiece x) :
    Measurable fun m => (p.instruction P m i).Interior := by
  cases hr : p.request <;>
    simp only [MosaicPiece.instruction, hr, S12.MosaicInstruction.Interior] <;> fun_prop

/-- All schedule data except its interior tests is discrete in the marks. -/
theorem instruction_polygon (x : PalmSample) (P : ℝ) (i : ℕ) (p : MosaicPiece x)
    (m m' : MosaicMarks) :
    (p.instruction P m i).polygon = (p.instruction P m' i).polygon := by
  cases hr : p.request <;> simp [MosaicPiece.instruction, hr, S12.MosaicInstruction.polygon]

theorem instruction_terminal (x : PalmSample) (P : ℝ) (i : ℕ) (p : MosaicPiece x)
    (m m' : MosaicMarks) :
    (p.instruction P m i).isTerminal = (p.instruction P m' i).isTerminal := by
  cases hr : p.request <;> simp [MosaicPiece.instruction, hr, S12.MosaicInstruction.isTerminal]

/-- Every event depending only on the finite raw list is Borel. -/
theorem pieces_predicate_measurable (x : PalmSample) (P : ℝ) (h : ℕ)
    (test : List (MosaicPiece x) → Prop) :
    Measurable fun m => test (finiteMosaicPieces x P h m) :=
  (measurable_of_countable test).comp (finiteMosaicPieces_measurable x P h)

@[fun_prop] theorem mosaicInterior_measurable (x : PalmSample) (P : ℝ) (h : ℕ) :
    Measurable fun m => (finiteMosaic x P h m).Interior := by
  change Measurable fun m => ∀ op ∈
    (finiteMosaicPieces x P h m).zipIdx.map (fun (p,i) => p.instruction P m i), op.Interior
  simp only [List.forall_mem_map]
  refine measurable_varying (f := fun m (ps : List (MosaicPiece x)) =>
    ∀ pi ∈ ps.zipIdx, (pi.1.instruction P m pi.2).Interior) ?_
      (finiteMosaicPieces_measurable x P h)
  intro ps
  apply Measurable.forall
  intro pi
  exact measurable_const.imp (instructionInterior_measurable x P pi.2 pi.1)

@[fun_prop] theorem mosaicOrdered_measurable (x : PalmSample) (P : ℝ) (h : ℕ) :
    Measurable fun m => (finiteMosaic x P h m).Ordered := by
  simpa only [S12.Mosaic.Ordered, finiteMosaic, List.length_map, List.length_zipIdx] using
    pieces_predicate_measurable x P h
      (fun ps => ∀ i j, piecePredecessor ps i = some j → j < i ∧ i < ps.length)

@[fun_prop] theorem mosaicTerminal_measurable (x : PalmSample) (P : ℝ) (h : ℕ) :
    Measurable fun m => (finiteMosaic x P h m).NoTerminalReuse := by
  apply measurable_fibres _ (finiteMosaicPieces_measurable x P h)
  intro m m' he
  unfold S12.Mosaic.NoTerminalReuse finiteMosaic
  simp only [he, List.length_map, List.length_zipIdx, List.getElem_map]
  simp only [instruction_polygon x P _ _ m m', instruction_terminal x P _ _ m m']

/-- Fixed-sample admissibility is Borel, including its geometric coverage test. -/
theorem finiteMosaicAdmissible_measurable (x : PalmSample) (P : ℝ) (h : ℕ) :
    Measurable fun m => finiteMosaicAdmissible x P h m := by
  unfold finiteMosaicAdmissible
  apply Measurable.and
    ((measurable_of_countable (fun ranks : List ℕ =>
      marksHaveShape (mosaicRequests h) (0,ranks))).comp measurable_snd)
  apply Measurable.and
  · refine measurable_varying (f := fun m (ps : List (MosaicPiece x)) =>
      ∀ p ∈ ps, p.Valid P (mosaicRequests h) m) ?_
        (finiteMosaicPieces_measurable x P h)
    intro ps
    exact Measurable.forall fun p => measurable_const.imp
      (pieceValid_measurable x P (mosaicRequests h) p)
  apply Measurable.and (pieces_predicate_measurable x P h (·.Pairwise MosaicPiece.Separate))
  apply Measurable.and (pieces_predicate_measurable x P h
    (fun ps => (⋃ p ∈ ps, p.cell) = Set.univ))
  apply Measurable.and (mosaicInterior_measurable x P h)
  apply Measurable.and (mosaicOrdered_measurable x P h)
  apply Measurable.and (mosaicTerminal_measurable x P h)
  apply Measurable.and measurable_const
  apply Measurable.and
  · exact pieces_predicate_measurable x P h (fun ps =>
      ps.Pairwise (fun p q => Disjoint p.ownedDarts q.ownedDarts) ∧
      (∀ p ∈ ps, ∀ a t, p.request = .terminal a t →
        ∃ z, p.after = some z ∧ 0 < z.disk.filling.1) ∧
      ps.Pairwise MosaicPiece.Apart)
  · exact measurable_const

/-- Eventual admissibility is Borel for every sample, without extraction assumptions. -/
theorem eventuallyAdmissible_measurable {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (ω : Ω) (h : ℕ) :
    MeasurableSet {m | eventuallyAdmissible p ω h m} := by
  simp only [eventuallyAdmissible, eventually_atTop]
  exact (Measurable.exists fun k : ℕ => Measurable.forall fun j : ℕ =>
    measurable_const.imp (finiteMosaicAdmissible_measurable (p.finite j ω) (p.scale j) h)).setOf

theorem MosaicMeasurability_of : I01.MosaicMeasurability := by
  intro Ω _ p _ h
  exact ae_of_all _ fun ω => (eventuallyAdmissible_measurable p ω h).nullMeasurableSet

#print axioms MosaicMeasurability_of
end CriticalFK.P532

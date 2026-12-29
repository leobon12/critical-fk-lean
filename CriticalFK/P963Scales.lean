import CriticalFK.P1302Borel

/-! P963: the scales of a chart (first coordinates, durations and sweep paths) are Borel. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P963
open I01 P564

theorem scales_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable (fun z : PalmSample × MosaicMarks =>
      ((finiteScales c z.1 P z.2).1,(finiteScales c z.1 P z.2).2.1)) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun i => ?_) (measurable_pi_iff.2 fun i => ?_)
  · simp only [finiteScales]
    by_cases h : i < c.key.schema.first.length
    · simp only [h, dite_true]
      have hd : Measurable fun n : ℤ => (n : ℝ) / P := measurable_of_countable _
      exact comp_at hd _ ((P1302.coordinates_measurable c P).1 ⟨i,h⟩)
    · simp only [h, dite_false]
      exact measurable_const
  · simp only [finiteScales]
    by_cases h : i < c.key.schema.sweeps
    · simp only [h, dite_true]
      have hd : Measurable fun n : ℕ => (n : ℝ) / F05.peelingTime P := measurable_of_countable _
      exact comp_at hd _ (P1302.elapsed_measurable c P ⟨i,h⟩)
    · simp only [h, dite_false]
      exact measurable_const

/-- The path of sweep number i, read from the list of pieces. -/
def sweepPath (P : ℝ) (i : ℕ) (x : PalmSample) (l : List (MosaicPiece x)) : S12.SidePath :=
  stepWordPath P ((((pieceWithSweep l i).map (·.events)).getD []).map
    fun e => (eventDecoration e).1)

theorem sweepPath_conv (P : ℝ) (i : ℕ) {k : ℕ} (M : ST1.F (ST4.size k))
    (t : ST1.Flag (ST4.size k)) (u v : Tape M) (l : List (MosaicPiece (tapeAt M t u))) :
    sweepPath P i (tapeAt M t v) (l.map (conv u v)) = sweepPath P i (tapeAt M t u) l := by
  unfold sweepPath
  rw [withSweep_conv]
  cases pieceWithSweep l i <;> rfl

theorem sweepPath_measurable (c : FiniteChartCode) (P : ℝ) (i : ℕ) :
    Measurable fun z : PalmSample × MosaicMarks =>
      sweepPath P i z.1 (finiteMosaicPieces z.1 P c.key.requests z.2) :=
  P1302.pieces_reader c P (sweepPath P i) (sweepPath_conv P i)

theorem sweepPath_eq (c : FiniteChartCode) (P : ℝ) (i : ℕ) (x : PalmSample) (m : MosaicMarks) :
    (finiteScales c x P m).2.2 i = sweepPath P i x (finiteMosaicPieces x P c.key.requests m) := by
  simp only [finiteScales, sweepPath, actualSweep, List.map_map, Function.comp_def]

theorem paths_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => (finiteScales c z.1 P z.2).2.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [sweepPath_eq]
  exact sweepPath_measurable c P i

theorem finiteScales_measurable (c : FiniteChartCode) (P : ℝ) :
    Measurable (fun z : PalmSample × MosaicMarks => finiteScales c z.1 P z.2) :=
  (measurable_fst.comp (scales_measurable c P)).prodMk
    ((measurable_snd.comp (scales_measurable c P)).prodMk (paths_measurable c P))

end CriticalFK.P963

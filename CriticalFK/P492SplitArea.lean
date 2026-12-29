import CriticalFK.P492Addresses
import Mathlib.Topology.Compactness.SigmaCompact

/-! The area of a generation is the sum of the areas of its cells. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P492
open S48
variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

theorem open_image_measurable (f : S07.ClosureMap) :
    MeasurableSet (S48.ext f '' Metric.ball 0 1) := by
  letI : LocallyCompactSpace (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball.locallyCompactSpace
  have hs : IsSigmaCompact (Metric.ball (0 : ℂ) 1) :=
    isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
  obtain ⟨K, hK, he⟩ := hs.image_of_continuousOn ((continuousOn_ext f).mono Metric.ball_subset_closedBall)
  rw [← he]
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

theorem regular_restrict {y : LoopDisk} (h : RegularDisk y) :
    y.area.restrict (Metric.ball 0 1) = y.area := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact ae_iff.2 h.2.2.1

theorem split_area {ω : Ω} (h : Her T 1 ω) :
    (T.disk ω).area = Measure.sum (fun j : ℕ =>
      ENNReal.ofReal (S07.jumpSize (T.path ω) j ^ 2) •
        (T.disk (T.shift j ω)).area.map (T.map ω j)) := by
  let U : ℕ → Set ℂ := fun j => if (T.piece ω j).isSome then T.map ω j '' Metric.ball 0 1 else ∅
  have hm (j : ℕ) : MeasurableSet (U j) := by
    dsimp [U]; split_ifs
    · exact open_image_measurable (T.shut ω j)
    · exact MeasurableSet.empty
  have hd : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    change Disjoint (U i) (U j)
    dsimp [U]; split_ifs with hi hj
    · exact h.1.2.2.2.2.2.2.2.2.2.2.1 i j hij hi hj
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact disjoint_empty _
  have hu : (⋃ j, U j) = ⋃ j ∈ {j | (T.piece ω j).isSome}, T.map ω j '' Metric.ball 0 1 := by
    ext z
    simp only [mem_iUnion, mem_setOf_eq, U, mem_ite_empty_right, exists_prop]
  have hz : (T.disk ω).area (⋃ j, U j)ᶜ = 0 := by
    have hb := h.1.1.2.2.1
    have hc := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [← hu] at hc
    change (T.disk ω).area (Metric.ball 0 1)ᶜ = 0 at hb
    change (T.disk ω).area (Metric.ball 0 1 \ ⋃ j, U j) = 0 at hc
    apply measure_mono_null (t := (Metric.ball (0 : ℂ) 1)ᶜ ∪ (Metric.ball 0 1 \ ⋃ j, U j))
    · intro z hz
      by_cases hb : z ∈ Metric.ball (0 : ℂ) 1
      · exact Or.inr ⟨hb, hz⟩
      · exact Or.inl hb
    · exact le_antisymm ((measure_union_le _ _).trans (by rw [hb, hc, zero_add])) bot_le
  have he : (T.disk ω).area.restrict (⋃ j, U j) = (T.disk ω).area :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hz)
  rw [← he, Measure.restrict_iUnion hd hm]
  congr 1
  funext j
  by_cases hj : (T.piece ω j).isSome
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hj
    have hg := h.1.2.2.2.2.2.2.2.2.2.1 j c hc
    have hgarea := hg.2.2.2.2.1
    change (T.disk ω).area.restrict (T.map ω j '' Metric.ball 0 1) =
      ENNReal.ofReal (c.perimeter ^ 2) •
        ((T.disk (T.shift j ω)).area.restrict (Metric.ball 0 1)).map (T.map ω j) at hgarea
    have hr : (T.disk (T.shift j ω)).area.restrict (Metric.ball 0 1) =
        (T.disk (T.shift j ω)).area := regular_restrict (h.2 j).1
    rw [show U j = T.map ω j '' Metric.ball 0 1 from if_pos hj,
      hgarea, hr, jumpSize_eq h.1 hc]
  · have hq : S07.jumpSize (T.path ω) j = 0 := by
      have hnot := mt (piece_isSome_iff h.1 j).2 hj
      have hnn : 0 ≤ S07.jumpSize (T.path ω) j := by
        unfold S07.jumpSize; cases S07.jumpEnumeration (T.path ω) j <;> simp
      linarith
    simp [U, hj, hq]

def cellMeasure (T : TreeSpace Ω) {d : ℕ} (a : Addr d) (ω : Ω) : Measure ℂ :=
  ENNReal.ofReal (scale T a ω ^ 2) • (T.disk (node T a ω)).area.map (chart T a ω)

theorem cellMeasure_succ (T : TreeSpace Ω) {d : ℕ} (j : ℕ) (a : Addr d) (ω : Ω) :
    cellMeasure T (d := d + 1) (j, a) ω = ENNReal.ofReal (S07.jumpSize (T.path ω) j ^ 2) •
      (cellMeasure T a (T.shift j ω)).map (T.map ω j) := by
  have hm : Measurable (T.map ω j) := measurable_ext (T.shut ω j)
  simp only [cellMeasure, scale, node, chart, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [Measure.map_smul _ hm.aemeasurable, smul_smul, Measure.map_map hm (measurable_chart T a _)]

theorem her_mono {d e : ℕ} (he : e ≤ d) {ω : Ω} (h : Her T d ω) : Her T e ω := by
  induction e generalizing d ω with
  | zero => exact her_root h
  | succ e ih =>
    cases d with
    | zero => omega
    | succ d => exact ⟨h.1, fun j => ih (by omega) (h.2 j)⟩

theorem generation_area {d : ℕ} {ω : Ω} (h : Her T d ω) :
    (T.disk ω).area = Measure.sum (fun a : Addr d => cellMeasure T a ω) := by
  induction d generalizing ω with
  | zero =>
    change (T.disk ω).area = Measure.sum (fun _ : Unit =>
      ENNReal.ofReal ((1 : ℝ) ^ 2) • (T.disk ω).area.map id)
    simp
  | succ d ih =>
    rw [split_area (her_mono (by omega : 1 ≤ d + 1) h)]
    have he (j : ℕ) : ENNReal.ofReal (S07.jumpSize (T.path ω) j ^ 2) •
        (T.disk (T.shift j ω)).area.map (T.map ω j) =
        Measure.sum (fun a : Addr d => cellMeasure T (d := d + 1) (j, a) ω) := by
      have hm : Measurable (T.map ω j) := measurable_ext (T.shut ω j)
      rw [ih (h.2 j), Measure.map_sum hm.aemeasurable]
      ext S hS
      simp only [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hS,
        cellMeasure_succ, ENNReal.tsum_mul_left]
    simp_rw [he]
    exact Measure.sum_sum _

#print axioms generation_area
end CriticalFK.P492

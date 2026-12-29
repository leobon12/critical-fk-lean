import CriticalFK.P493Readouts
import CriticalFK.P493AreaSplit

/-! Diameter readouts and closed images of the jump pieces. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

theorem lipschitz_range_diam {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [MetricSpace X] : LipschitzWith 2 (fun f : C(K, X) => Metric.diam (range f)) := by
  apply LipschitzWith.of_le_add_mul
  intro f g
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have hxy := Metric.dist_le_diam_of_mem (isCompact_range g.continuous).isBounded
    (mem_range_self x) (mem_range_self y)
  have hx := ContinuousMap.dist_apply_le_dist (f := f) (g := g) x
  have hy := ContinuousMap.dist_apply_le_dist (f := f) (g := g) y
  have ht := dist_triangle (f x) (g x) (f y)
  have ht' := dist_triangle (g x) (g y) (f y)
  rw [dist_comm (g y) (f y)] at ht'
  norm_num only [NNReal.coe_ofNat]
  linarith

theorem closed_image_eq_range (φ : S07.ClosureMap) :
    S48.ext φ '' Metric.closedBall 0 1 = range φ := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, by simp [S48.ext, hw]⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, w.property, by simp [S48.ext, w.property]⟩

theorem continuousOn_ext (φ : S07.ClosureMap) :
    ContinuousOn (S48.ext φ) (Metric.closedBall 0 1) := by
  apply continuousOn_iff_continuous_restrict.mpr
  convert φ.continuous using 1
  ext z
  simp [S48.ext, z.property]

theorem piece_closed_image_subset {S : StepData} {j : ℕ} {c : S05.PinchDisk S05.D}
    (hc : PieceGeometry S j c) :
    S.map j '' Metric.closedBall 0 1 ⊆ Metric.closedBall 0 1 := by
  have hh : MapsTo (S.map j) (closure (Metric.ball 0 1)) (closure (Metric.ball 0 1)) :=
    hc.2.1.closure_of_continuousOn (by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact continuousOn_ext _)
  rw [closure_ball (0 : ℂ) one_ne_zero] at hh
  exact hh.image_subset

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

theorem measurable_piece_diameter (hT : IsDiskTree T) (j : ℕ) :
    Measurable fun ω => Metric.diam (T.map ω j '' Metric.closedBall 0 1) := by
  have hm : Measurable fun ω => T.shut ω j :=
    ContinuousMap.measurable_iff_eval.mpr (hT.2.2.2.2.1 j)
  simpa only [TreeSpace.map, TreeSpace.step, StepData.map, closed_image_eq_range,
    Function.comp_def] using
    lipschitz_range_diam.continuous.measurable.comp hm

theorem eventually_small_piece {ω : Ω} (h : StepGeometry (T.step ω))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in atTop, ∀ j, m ≤ j →
      (T.piece ω j).isSome → Metric.diam (T.map ω j '' Metric.closedBall 0 1) < ε := by
  have hf := h.2.2.2.2.2.2.2.2.2.2.2.2.1 ε hε
  obtain ⟨m, hm⟩ := hf.bddAbove
  filter_upwards [eventually_ge_atTop (m + 1)] with n hn j hj hp
  by_contra hd
  have hh := hm ⟨hp, le_of_not_gt hd⟩
  omega

#print axioms measurable_piece_diameter
#print axioms eventually_small_piece
end CriticalFK.P493

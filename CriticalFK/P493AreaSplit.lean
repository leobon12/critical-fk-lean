import CriticalFK.S48DefsLimit
import MoT.Pf.S18_N5Rb

/-! Area additivity at one level, including its zero skeleton. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

theorem measurable_ext (φ : S07.ClosureMap) : Measurable (S48.ext φ) := by
  have hc : ContinuousOn (S48.ext φ) (Metric.closedBall 0 1) := by
    apply continuousOn_iff_continuous_restrict.mpr
    convert φ.continuous using 1
    ext z
    simp [S48.ext, z.property]
  convert hc.measurable_piecewise (continuous_const.continuousOn :
    ContinuousOn (fun _ : ℂ => (0 : ℂ)) (Metric.closedBall 0 1)ᶜ)
    Metric.isClosed_closedBall.measurableSet using 1
  ext z
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 1 <;> simp [S48.ext, hz, piecewise]

theorem regular_area_ball {y : LoopDisk} (hy : RegularDisk y) :
    y.area (Metric.ball 0 1) = y.area univ := by
  simpa only [hy.2.2.1, add_zero] using
    (measure_add_measure_compl (μ := y.area)
      (Metric.isOpen_ball.measurableSet : MeasurableSet (Metric.ball (0 : ℂ) 1)))

theorem piece_area {S : StepData} {n : ℕ} {c : S05.PinchDisk S05.D}
    (hc : PieceGeometry S n c) (hk : RegularDisk (S.kids n)) :
    S.disk.area (S.map n '' Metric.ball 0 1) =
      ENNReal.ofReal (c.perimeter ^ 2) * (S.kids n).area univ := by
  have he := congrArg (fun μ : Measure ℂ => μ univ) hc.2.2.2.2.1
  simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_ext _) MeasurableSet.univ,
    preimage_univ, regular_area_ball hk] using he

def pieceDomain (S : StepData) (n : ℕ) : Set ℂ :=
  if (S.piece n).isSome then S.map n '' Metric.ball 0 1 else ∅

theorem pieceDomain_open {S : StepData} (h : StepGeometry S) (n : ℕ) :
    IsOpen (pieceDomain S n) := by
  unfold pieceDomain
  split_ifs with hn
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hn
    have hg := h.2.2.2.2.2.2.2.2.2.1 n c hc
    exact MoT.Pf.S18_N5.isOpen_image_of_injOn Metric.isOpen_ball hg.2.2.1.1 hg.2.2.1.2.1
  · exact isOpen_empty

theorem pieceDomain_disjoint {S : StepData} (h : StepGeometry S) :
    Pairwise (fun n m => Disjoint (pieceDomain S n) (pieceDomain S m)) := by
  intro n m hnm
  unfold pieceDomain
  split_ifs with hn hm hm
  · exact h.2.2.2.2.2.2.2.2.2.2.1 n m hnm hn hm
  all_goals simp

theorem pieceDomain_union (S : StepData) :
    (⋃ n, pieceDomain S n) = ⋃ n ∈ {n | (S.piece n).isSome}, S.map n '' Metric.ball 0 1 := by
  ext z
  simp only [mem_iUnion, pieceDomain, mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    split_ifs at hn with he
    · exact ⟨n, he, hn⟩
    · exact hn.elim
  · rintro ⟨n, hn, hz⟩
    exact ⟨n, by simpa only [if_pos hn] using hz⟩

theorem area_split {S : StepData} (h : StepGeometry S)
    (hk : ∀ n, RegularDisk (S.kids n)) :
    S.disk.area univ = ∑' n, (S.piece n).elim 0
      (fun c => ENNReal.ofReal (c.perimeter ^ 2) * (S.kids n).area univ) := by
  let U := ⋃ n, pieceDomain S n
  have hU : MeasurableSet U := MeasurableSet.iUnion fun n => (pieceDomain_open h n).measurableSet
  have hsub : U ⊆ Metric.ball 0 1 := by
    rintro z ⟨_, ⟨n, rfl⟩, hz⟩
    dsimp only [pieceDomain] at hz
    split_ifs at hz with hn
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hn
      exact (h.2.2.2.2.2.2.2.2.2.1 n c hc).2.1.image_subset hz
    · exact hz.elim
  have hz : S.disk.area (Metric.ball 0 1 \ U) = 0 := by
    simpa only [U, pieceDomain_union] using h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he : S.disk.area U = S.disk.area univ := by
    have hh := measure_sdiff_add_inter (μ := S.disk.area) (Metric.ball 0 1) hU
    rw [hz, zero_add, inter_eq_right.mpr hsub, regular_area_ball h.1] at hh
    exact hh
  rw [← he, measure_iUnion (pieceDomain_disjoint h) (fun n => (pieceDomain_open h n).measurableSet)]
  apply tsum_congr
  intro n
  cases hc : S.piece n with
  | none => simp [pieceDomain, hc]
  | some c =>
    simpa only [pieceDomain, hc, Option.isSome_some, if_true, Option.elim_some] using
      piece_area (h.2.2.2.2.2.2.2.2.2.1 n c hc) (hk n)

#print axioms area_split
end CriticalFK.P493

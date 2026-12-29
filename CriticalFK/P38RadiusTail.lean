import CriticalFK.P38ConformalRadius
import CriticalFK.P38PointKernel

/-! Uniform control of a large conformal-radius drop in one layer.
The constants depend only on the height bound, not on the root domain.
This is the tail estimate for the overshoot at a spatial stopping scale. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P38
open S10

theorem ball_subset_layer_cell {U : Window} {A : Layer} {i : ℕ} {z : ℂ}
    (hz : z ∈ points (cell U A i)) {r : ℝ} (hr : 0 < r)
    (hb : ball z r ⊆ points U) (ha : Disjoint A.trace (ball z r)) :
    ball z r ⊆ points (cell U A i) := by
  have hi := P202.index_of_mem hz
  rw [P202.points_cell hi] at hz ⊢
  rw [connectedComponentIn_eq hz]
  apply isPreconnected_ball.subset_connectedComponentIn (mem_ball_self hr)
  intro w hw
  exact ⟨hb hw, fun hwA => Set.disjoint_left.1 ha hwA hw⟩

theorem trace_hits_of_small_cell_radius {U : Window} {A : Layer} {i : ℕ} {z : ℂ}
    (hC : S43.BoundedDisk (cell U A i)) (hz : z ∈ points (cell U A i))
    {r : ℝ} (hr : 0 < r) (hb : ball z r ⊆ points U)
    (hsmall : conformalRadius (cell U A i) z < r) :
    (A.trace ∩ ball z r).Nonempty := by
  by_contra hn
  have ha : Disjoint A.trace (ball z r) := Set.disjoint_iff_inter_eq_empty.2
    (Set.not_nonempty_iff_eq_empty.1 hn)
  have hsub := ball_subset_layer_cell hz hr hb ha
  have hle := radius_le_conformalRadius (boundedDisk_disky hC hz) hr
    (by rwa [boundedDisk_component hC hz])
  exact not_le_of_gt hsmall hle

def SmallPointCell (U : Window) (A : Layer) (z : ℂ) (r : ℝ) : Prop :=
  ∃ i, z ∈ points (cell U A i) ∧ conformalRadius (cell U A i) z < r

theorem measurableSet_smallPointCell (z : ℂ) (r : ℝ) :
    MeasurableSet {p : Window × Layer | SmallPointCell p.1 p.2 z r} := by
  simp only [SmallPointCell, ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  have hc := P202.measurable_cell i
  have hz := (hc.prodMk (measurable_const (a := z))) MoT.S05M2.meas_mem
  exact hz.inter (measurableSet_lt
    (measurable_conformalRadius.comp (hc.prodMk measurable_const)) measurable_const)

theorem coupling_smallPointCell_le {U : Window} (hU : S43.BoundedDisk U)
    {c a b m : ℝ} (hm : 0 < m) (ha : |a| ≤ m) (hb : |b| ≤ m)
    {P : Measure (Fld U × Layer)} (hP : TwoValuedCoupling U c a b P)
    {z : ℂ} {r R : ℝ} (hr : 0 < r) (hR : 4 * r < R)
    (hB : closedBall z R ⊆ points U) :
    P.real {x | SmallPointCell U x.2 z (r / 2)} ≤
      2 * Real.exp (P202.upC / (2 * m ^ 2)) *
        Real.exp (-(Real.log (R / (4 * r)) / (128 * m ^ 2))) := by
  have : IsProbabilityMeasure P := hP.1
  have hUa := P202.admissible_of_dirichlet (Or.inl hU)
  have hne := P202.ne_univ_of_dirichlet (Or.inl hU)
  refine le_trans ?_ (P202.coupling_hit_le hUa hm ha hb hP hr hR hB hne)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hP.2.2.1] with x hx hsmall
  obtain ⟨i, hi, hcr⟩ := hsmall
  exact trace_hits_of_small_cell_radius
    (boundedDisk_cell hU hx.1 hx.2.2.1 (P202.index_of_mem hi)) hi
    (by positivity) ((ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith))).trans hB) hcr

theorem coupling_radius_ratio_tail {U : Window} (hU : S43.BoundedDisk U)
    {c a b m : ℝ} (hm : 0 < m) (ha : |a| ≤ m) (hb : |b| ≤ m)
    {P : Measure (Fld U × Layer)} (hP : TwoValuedCoupling U c a b P)
    {z : ℂ} (hz : z ∈ points U) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 64) :
    P.real {x | SmallPointCell U x.2 z (δ * conformalRadius U z)} ≤
      2 * Real.exp (P202.upC / (2 * m ^ 2)) *
        Real.exp (-(Real.log (1 / (64 * δ)) / (128 * m ^ 2))) := by
  have hd := boundedDisk_disky hU hz
  have hc := conformalRadius_pos hd
  have hB : closedBall z (conformalRadius U z / 8) ⊆ points U := by
    simpa only [boundedDisk_component hU hz] using closedBall_conformalRadius_eighth hd
  have hR : 4 * (2 * δ * conformalRadius U z) < conformalRadius U z / 8 := by
    nlinarith [mul_pos hc (show 1 / 64 - δ > 0 by linarith)]
  have h := coupling_smallPointCell_le hU hm ha hb hP
    (r := 2 * δ * conformalRadius U z) (by positivity) hR hB
  have he : 2 * δ * conformalRadius U z / 2 = δ * conformalRadius U z := by ring
  have he' : (conformalRadius U z / 8) / (4 * (2 * δ * conformalRadius U z)) =
      1 / (64 * δ) := by
    field_simp
    norm_num
  simpa only [he, he'] using h

#print axioms ball_subset_layer_cell
#print axioms coupling_smallPointCell_le
#print axioms coupling_radius_ratio_tail

end CriticalFK.P38

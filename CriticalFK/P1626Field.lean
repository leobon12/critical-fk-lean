import CriticalFK.P1626Mark
import CriticalFK.P54EndArea

/-! P1626, part 3: the field on the whole plane, marks at 0, 1, ∞, when the shape is moved; and countably many
directions which serve all positions of the mark. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1626
open S01 P321 P54 MoT.S03S2

/-- The field of a shape with a sampled point, which is sent to 1. -/
def fld (p : ShapeSample × ℂ) : PlaneField := ST2.localField 2 (endMarkedState (p.1, pt p.2)).1

def Rep (ω : ShapeSample) : Prop :=
  RoundCylinderRep 2 (criticalCylinderField ω) (criticalCylinderState ω).1

theorem critical_move {g : ℂ → ℝ} (hg : Continuous g) (u : ℝ) (ω : ShapeSample) :
    shift (criticalCylinderField (move g u ω)) (oldC ω - oldC (move g u ω)) =
      criticalCylinderField ω + regular deletedPlane (fun z => u * g z) := by
  have e : ∀ a b : ℝ, regular deletedPlane (fun _ => a) + regular deletedPlane (fun _ => b) =
      regular deletedPlane (fun _ => a + b) := fun a b =>
    (reg_add (f := fun _ : ℂ => a) (g := fun _ : ℂ => b) (loc_cont continuousOn_const)
      (loc_cont continuousOn_const)).symm
  change (cylinderShape 0 (move g u ω) + regular deletedPlane (fun _ => oldC (move g u ω))) +
    regular deletedPlane (fun _ => oldC ω - oldC (move g u ω)) =
      (cylinderShape 0 ω + regular deletedPlane (fun _ => oldC ω)) + regular deletedPlane (fun z => u * g z)
  rw [add_assoc, e, add_sub_cancel, cylinderShape_move hg]
  abel

theorem fld_restrict {ω : ShapeSample} {x : ℂ} (hx : x ≠ 0) (h : Rep ω) :
    restrictField deletedPlane (fld (ω, x)) =
      chargedCylinder 2 (MoT.S03F1.comp deletedPlane (fun z => x * z) (criticalCylinderField ω)) := by
  rw [fld, endMarked_localField hx h, charged_mul hx]

/-- Moving the shape and keeping the old constant adds the direction, seen from the new coordinate. -/
theorem fld_move {g : PlaneTest} {ω : ShapeSample} {x : ℂ} (hx : x ≠ 0) (u : ℝ) (h : Rep ω)
    (h' : Rep (move g u ω)) :
    shift (fld (move g u ω, x)) (oldC ω - oldC (move g u ω)) = fld (ω, x) + regular ⊤ (fun z => u * g (x * z)) := by
  have hg : Continuous g := g.continuous
  have hgx : Continuous fun z => u * g (x * z) := by fun_prop
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support g.hasCompactSupport
  obtain ⟨R, hR⟩ := P10.regular_scalar _ hgx ⟨|u| * M, fun z => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)⟩
  obtain ⟨K, hK⟩ := P11.localField_shift 2 (endMarkedState (move g u ω, pt x)).1 (oldC ω - oldC (move g u ω))
  have hL : ST2.localField 2 ((endMarkedState (ω, pt x)).1 + R) = fld (ω, x) + regular ⊤ (fun z => u * g (x * z)) := by
    unfold fld ST2.localField
    rw [P10.scalarPlane_add, hR]
    abel
  have hK' : ST2.localField 2 K = shift (fld (move g u ω, x)) (oldC ω - oldC (move g u ω)) := hK
  have hc := conf_mul_deleted hx
  have key : restrictField deletedPlane (ST2.localField 2 K) =
      restrictField deletedPlane (ST2.localField 2 ((endMarkedState (ω, pt x)).1 + R)) := by
    rw [hK', hL, Lib.N25_2.restrictField_shift, rest_add le_top, rest_reg le_top (loc_cont hgx.continuousOn),
      fld_restrict hx h, fld_restrict hx h']
    have e1 := congrArg (MoT.S03F1.comp deletedPlane (fun z => x * z)) (critical_move hg u ω)
    rw [comp_add hc _ (u := fun z => u * g z) (continuous_const.mul hg).continuousOn] at e1
    have e2 : MoT.S03F1.comp deletedPlane (fun z => x * z)
        (shift (criticalCylinderField (move g u ω)) (oldC ω - oldC (move g u ω))) =
        shift (MoT.S03F1.comp deletedPlane (fun z => x * z) (criticalCylinderField (move g u ω)))
          (oldC ω - oldC (move g u ω)) :=
      comp_add hc _ (u := fun _ => oldC ω - oldC (move g u ω)) continuousOn_const
    rw [e2] at e1
    unfold chargedCylinder shift at *
    rw [sub_add_eq_add_sub, e1, add_sub_right_comm]
  have hH : K = (endMarkedState (ω, pt x)).1 + R := by
    apply P49.restricted_scalar_injective
    unfold ST2.localField at key
    rw [rest_add le_top, rest_add le_top] at key
    exact add_right_cancel key
  rw [← hK', ← hL, hH]

/-! Directions for all positions of the mark. -/

/-- Centres: a dense sequence of nonzero numbers. -/
def centre (n : ℕ) : {y : ℂ // y ≠ 0} :=
  haveI : Nonempty {y : ℂ // y ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  TopologicalSpace.denseSeq _ n

theorem radius_pos {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : 0 < δ * ‖(centre n : ℂ)‖ :=
  mul_pos hδ (norm_pos_iff.2 (centre n).2)

/-- The n-th direction: about y w for the n-th centre y. -/
def way (w : ℂ) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : PlaneTest := dir ((centre n : ℂ) * w) (radius_pos hδ n)

theorem way_direction {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hw : δ < ‖w‖) (n : ℕ) : IsDirection (way w hδ n) := by
  refine dir_direction _ ?_
  rw [norm_mul, mul_comm]
  exact mul_lt_mul_of_pos_left hw (norm_pos_iff.2 (centre n).2)

/-- The n-th direction serves the mark x. -/
def Serves (w : ℂ) (δ : ℝ) (x : ℂ) (n : ℕ) : Prop :=
  x = 0 ∨ δ * ‖(centre n : ℂ)‖ + ‖x - centre n‖ * ‖w‖ < 2 * δ * ‖x‖

theorem serves_measurable (w : ℂ) (δ : ℝ) (n : ℕ) : MeasurableSet {x | Serves w δ x n} :=
  (measurableSet_singleton (0 : ℂ)).union (measurableSet_lt
    (f := fun x : ℂ => δ * ‖(centre n : ℂ)‖ + ‖x - centre n‖ * ‖w‖) (g := fun x : ℂ => 2 * δ * ‖x‖)
    (by fun_prop) (by fun_prop))

theorem serves_exists (w : ℂ) {δ : ℝ} (hδ : 0 < δ) (x : ℂ) : ∃ n, Serves w δ x n := by
  by_cases hx : x = 0
  · exact ⟨0, Or.inl hx⟩
  have : Nonempty {y : ℂ // y ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  have ho : IsOpen {y : {y : ℂ // y ≠ 0} | δ * ‖(y : ℂ)‖ + ‖x - y‖ * ‖w‖ < 2 * δ * ‖x‖} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨y, hy, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq {y : ℂ // y ≠ 0}).inter_open_nonempty _ ho
    ⟨⟨x, hx⟩, by
      have := mul_pos hδ (norm_pos_iff.2 hx)
      simp only [mem_ofPred_eq, sub_self, norm_zero, zero_mul]
      linarith⟩
  exact ⟨n, Or.inr hy⟩

/-- The choice of a direction. -/
def pick (w : ℂ) {δ : ℝ} (hδ : 0 < δ) (x : ℂ) : ℕ := Nat.find (serves_exists w hδ x)

theorem pick_measurable (w : ℂ) {δ : ℝ} (hδ : 0 < δ) : Measurable (pick w hδ) :=
  measurable_find _ fun n => serves_measurable w δ n

theorem way_zero {w : ℂ} {δ : ℝ} (hδ : 0 < δ) {x : ℂ} (hx : x ≠ 0) {z : ℂ} (hz : z ∉ Metric.ball w (2 * δ)) :
    way w hδ (pick w hδ x) (x * z) = 0 := by
  have hs : Serves w δ x (pick w hδ x) := Nat.find_spec (serves_exists w hδ x)
  have h1 := hs.resolve_left hx
  refine dir_zero _ fun hc => hz ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hc
  rw [Metric.mem_ball, dist_eq_norm]
  have e : x * (z - w) = (x * z - (centre (pick w hδ x) : ℂ) * w) - (x - centre (pick w hδ x)) * w := by ring
  have h2 : ‖x‖ * ‖z - w‖ < 2 * δ * ‖x‖ := by
    rw [← norm_mul, e]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul (x - _)]
    linarith
  have h3 := norm_pos_iff.2 hx
  nlinarith

end CriticalFK.P1626

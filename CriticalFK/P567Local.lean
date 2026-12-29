import CriticalFK.P567Defs
import CriticalFK.P519Fields
import CriticalFK.P348Pair
import CriticalFK.P1450
import CriticalFK.P1746Shell

/-! P567: the fields of a compartment are read from the fields in the ring of its shell. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P567
open I01

/-- The fields of the compartment (z,s) read from the fields of a ring; additional height τ. -/
def inner (z : ℂ) (s τ : ℝ) (p : S15.LocalPair shellWindow) : S15.LocalPair nest :=
  (shift (MoT.S03F1.comp nest (fun w => z + s * w) p.1) (2 * Real.log s + τ),
    S10.scalarPullback shellWindow nest (fun w => z + s * w) p.2)

theorem nest_nonempty : (points nest).Nonempty := ⟨0, Metric.mem_ball_self (by norm_num)⟩

theorem ring_window {w : ℂ} (h : w ∈ ring) : w ∈ points shellWindow := by
  have e1 : shellGeometry.inner - shellGeometry.clearance = 3/4 := by norm_num [shellGeometry]
  have e2 : shellGeometry.enlargement = 4 := by norm_num [shellGeometry]
  change shellGeometry.inner - shellGeometry.clearance < ‖w‖ ∧ ‖w‖ < shellGeometry.enlargement
  rw [e1, e2]; exact h

theorem nest_conf {z : ℂ} {s : ℝ} (hs : 0 < s) (hz : Metric.closedBall z (8 * s) ⊆ ring) :
    MoT.Conf (fun w => z + s * w) nest shellWindow := by
  have h := P519.zoom_conf nest z hs
  refine ⟨h.diff, h.inj, fun w hw => ring_window (hz ?_)⟩
  have hw' : ‖w‖ < 8 := by simpa using (show w ∈ Metric.ball (0:ℂ) 8 from hw)
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  nlinarith

theorem inner_measurable {z : ℂ} {s : ℝ} (hs : 0 < s) (hz : Metric.closedBall z (8 * s) ⊆ ring) (τ : ℝ) :
    Measurable (inner z s τ) := by
  have h := nest_conf hs hz
  refine Measurable.prodMk ?_ ((P519.pull_measurable h).comp measurable_snd)
  exact P02.measurable_shift.comp (((MoT.S03F1.measurable_comp h).comp measurable_fst).prodMk measurable_const)

theorem inner_zoom {z : ℂ} {s : ℝ} (hs : 0 < s) (hz : Metric.closedBall z (8 * s) ⊆ ring) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (τ₀ τ : ℝ) (h : PlaneField) (J : S10.AuxiliaryField) :
    inner z s τ (S15.zoomPair shellWindow c r τ₀ h J) = S15.zoomPair nest (c + r * z) (r * s) (τ₀ + τ) h J := by
  have hg := nest_conf hs hz
  have hf := P519.zoom_conf shellWindow c hr
  have hU : (points shellWindow).Nonempty := nest_nonempty.elim fun y hy => ⟨_, hg.maps hy⟩
  have e : (fun w : ℂ => c + r * w) ∘ (fun w => z + s * w) = fun w => (c + r * z) + ((r * s : ℝ) : ℂ) * w := by
    funext w; simp only [Function.comp]; push_cast; ring
  refine Prod.ext ?_ ?_
  · change shift (MoT.S03F1.comp nest _ (shift (MoT.S03F1.comp shellWindow _ h) _)) _ = shift (MoT.S03F1.comp nest _ h) _
    rw [P53.comp_shift hg, P348.comp_comp hf hg, e, P1746.shift_shift']
    congr 1
    rw [Real.log_mul hr.ne' hs.ne']; ring
  · change S10.scalarPullback shellWindow nest _ (S10.scalarPullback ⊤ shellWindow _ (reduceField S10.commonPeriod _)) =
      S10.scalarPullback ⊤ nest _ (reduceField S10.commonPeriod _)
    rw [P348.pull_red hU hf, P348.pull_red nest_nonempty hg, P348.pull_red nest_nonempty (P519.zoom_conf nest _ (mul_pos hr hs)),
      P348.comp_comp hf hg, e]

theorem zoom_shift (U : Window) (c : ℂ) {r : ℝ} (hr : 0 < r) (τ b : ℝ) (h : PlaneField) (J : S10.AuxiliaryField) :
    S15.zoomPair U c r τ (shift h b) J = S15.zoomPair U c r (τ + b) h J := by
  refine Prod.ext ?_ rfl
  change shift (MoT.S03F1.comp U _ (shift h b)) _ = shift (MoT.S03F1.comp U _ h) _
  rw [P53.comp_shift (P519.zoom_conf U c hr), P1746.shift_shift']
  congr 1; ring

/-- The chance χ of the compartment (z,s) at offset m and height b, read from the ring. -/
theorem chance_read {z : ℂ} {s : ℝ} (hs : 0 < s) (hz : Metric.closedBall z (8 * s) ⊆ ring) (c : S15.GridCode) (m : ℕ)
    (b : ℚ) (F : FieldPair) :
    S15.zoomPair nest (sub (actualShell c) z s m).center (sub (actualShell c) z s m).radius
        (((actualShell c).label + m : ℤ) * Real.log 2) (shift F.1 b) F.2 =
      inner z s (m * Real.log 2 + b) (zoom c F) := by
  have hr := P1450.radius_pos c
  rw [zoom, inner_zoom hs hz _ hr]
  refine (zoom_shift nest _ (mul_pos hr hs) _ _ _ _).trans ?_
  congr 1
  push_cast; ring

end CriticalFK.P567

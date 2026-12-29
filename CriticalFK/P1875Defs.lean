import CriticalFK.H20Defs

/-! P1875: the shapes of `H20Defs` (names exported) and their scaling. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1875
open I01 P567
open scoped Pointwise

export H20 (CapShape MetricFit PlacedShortcut Able)

/-! ### Scaling of a shape -/

theorem band_smul {t : ℝ} (ht : 0 < t) : t • H20.band 1 = H20.band t := by
  ext w
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  simp only [H20.band, mem_ofPred_eq, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, mul_one]
  rw [lt_inv_mul_iff₀ ht, inv_mul_lt_iff₀ ht, mul_comm t, mul_comm t]

theorem ball_smul {t : ℝ} (ht : 0 < t) (z : ℂ) (s : ℝ) : t • Metric.ball z s = Metric.ball (t * z) (t * s) := by
  rw [_root_.smul_ball ht.ne', Real.norm_of_nonneg ht.le, Complex.real_smul]

theorem closedBall_smul {t : ℝ} (ht : 0 < t) (z : ℂ) (s : ℝ) :
    t • Metric.closedBall z s = Metric.closedBall (t * z) (t * s) := by
  rw [_root_.smul_closedBall' ht.ne', Real.norm_of_nonneg ht.le, Complex.real_smul]

/-- The shape r, shrunk by the factor t. -/
def shrink (r : CapShape) (t : ℝ) : CapShape :=
  ⟨r.bins, t, r.corridor, t * r.rad, t * r.wide, fun k => t • r.V k, fun k j => t * r.tip k j⟩

theorem shrink_geometry {r : CapShape} (h : r.Geometry) (h1 : r.scale = 1) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (shrink r t).Geometry := by
  obtain ⟨⟨b1, -, -⟩, b2, ⟨b3, b4⟩, h⟩ := h
  refine ⟨⟨b1, ht, ht1⟩, b2, ⟨mul_pos ht b3, mul_le_mul_of_nonneg_left b4 ht.le⟩, fun k => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h k
  rw [h1] at g4 g5
  have hcl : closure (t • r.V k) = t • closure (r.V k) := closure_smul₀ t _
  refine ⟨g1.smul₀ ht.ne', g2.smul t, ?_, ?_, fun j => ⟨?_, ?_⟩, ?_⟩
  · change IsCompact (closure (t • r.V k)); rw [hcl]; exact g3.smul t
  · change closure (t • r.V k) ⊆ H20.band t; rw [hcl, ← band_smul ht]; exact smul_set_mono g4
  · change Metric.closedBall ((t:ℂ) * r.tip k j) (t * r.wide) ⊆ H20.band t
    rw [← closedBall_smul ht, ← band_smul ht]; exact smul_set_mono (g5 j).1
  · change (Metric.ball ((t:ℂ) * r.tip k j) (t * r.rad) \ closure (t • r.V k)).Nonempty
    rw [← ball_smul ht, hcl, ← smul_set_sdiff₀ ht.ne']
    exact (g5 j).2.smul_set
  · change Disjoint (Metric.closedBall ((t:ℂ) * r.tip k 0) (t * r.wide)) (Metric.closedBall ((t:ℂ) * r.tip k 1) (t * r.wide))
    rw [← closedBall_smul ht, ← closedBall_smul ht]
    exact (disjoint_image_iff (smul_right_injective ℂ ht.ne')).2 g6

/-- Places of the shrunk pieces. -/
theorem placed_smul (s : S15.Shell) (t : ℝ) (X : Set ℂ) :
    placed s (t • X) = {p : Chart | ∃ w ∈ X, s.center + ((s.radius * t : ℝ) : ℂ) * w = p.1} := by
  ext p
  simp only [placed, mem_preimage, mem_image, mem_smul_set, mem_ofPred_eq, exists_exists_and_eq_and, place, Complex.real_smul]
  push_cast
  simp only [mul_assoc]

end CriticalFK.P1875

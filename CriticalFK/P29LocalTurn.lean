import CriticalFK.P29TurnPerturb
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

noncomputable section
open Set Topology Filter Metric

namespace CriticalFK.P29
open S15

def circleLoop (x : ℂ) (r : ℝ) : Curve ℂ :=
  ⟨fun t => x + (r : ℂ) * unitLoop t, by fun_prop⟩

theorem circleLoop_closed (x : ℂ) (r : ℝ) : circleLoop x r 1 = circleLoop x r 0 := by
  simp [circleLoop, unitLoop_one, unitLoop_zero]

theorem circleLoop_dist (x : ℂ) {r : ℝ} (hr : 0 ≤ r) (t : Time) :
    dist (circleLoop x r t) x = r := by
  simp [circleLoop, dist_eq_norm, norm_mul, norm_unitLoop, Real.norm_of_nonneg hr]

theorem circleLoop_ne (x : ℂ) {r : ℝ} (hr : 0 < r) (t : Time) :
    circleLoop x r t ≠ x := by
  intro he
  have := circleLoop_dist x hr.le t
  rw [he, dist_self] at this
  exact hr.ne this

/-- The turn of every sufficiently small circle about the image of its center. -/
def LocalTurn (f : ℂ → ℂ) (x v : ℂ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ r, 0 < r → r ≤ R →
    HasTurn (fun t => f (circleLoop x r t) - f x) v

theorem localTurn_id (x : ℂ) : LocalTurn id x (2 * Real.pi * Complex.I) := by
  refine ⟨1, one_pos, fun r hr _ => ?_⟩
  have h := (hasTurn_const (Complex.ofReal_ne_zero.mpr hr.ne')).mul unitLoop_hasTurn
  simpa [circleLoop] using h

theorem LocalTurn.congr {f g : ℂ → ℂ} {x v : ℂ}
    (h : LocalTurn f x v) (he : f =ᶠ[𝓝 x] g) : LocalTurn g x v := by
  obtain ⟨R, hR, h⟩ := h
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp he
  have hx : f x = g x := he.self_of_nhds
  refine ⟨min R (δ / 2), lt_min hR (half_pos hδ), fun r hr hrR => ?_⟩
  have hc : ∀ t, f (circleLoop x r t) = g (circleLoop x r t) := fun t =>
    hd (by rw [circleLoop_dist x hr.le]; exact lt_of_le_of_lt (hrR.trans (min_le_right _ _)) (half_lt_self hδ))
  simpa only [hc, hx] using h r hr (hrR.trans (min_le_left _ _))

/-- Turns are invariant under an injective homotopy on a common small disk. -/
theorem localTurn_homotopy (F : Time × ℂ → ℂ) (x : ℂ) {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn F (univ ×ˢ closedBall x R))
    (hi : ∀ s, InjOn (fun z => F (s, z)) (closedBall x R)) (v : ℂ) :
    LocalTurn (fun z => F (0, z)) x v ↔ LocalTurn (fun z => F (1, z)) x v := by
  have main : ∀ r, 0 < r → r ≤ R →
      (HasTurn (fun t => F (0, circleLoop x r t) - F (0, x)) v ↔
      HasTurn (fun t => F (1, circleLoop x r t) - F (1, x)) v) := by
    intro r hr hrR
    have hm : ∀ t, circleLoop x r t ∈ closedBall x R := fun t => by
      rw [mem_closedBall, circleLoop_dist x hr.le]; exact hrR
    have hx : x ∈ closedBall x R := mem_closedBall_self hR.le
    let H : C(Time × Time, ℂ) := ⟨fun p => F (p.1, circleLoop x r p.2) - F (p.1, x),
      (hc.comp_continuous (by fun_prop) (fun p => ⟨mem_univ _, hm p.2⟩)).sub
        (hc.comp_continuous (by fun_prop) (fun _ => ⟨mem_univ _, hx⟩))⟩
    exact hasTurn_homotopy H
      (fun p he => circleLoop_ne x hr p.2 (hi p.1 (hm p.2) hx (sub_eq_zero.mp he)))
      (fun s => by change F (s, circleLoop x r 1) - _ = F (s, circleLoop x r 0) - _
                   rw [circleLoop_closed]) v
  constructor <;> rintro ⟨δ, hδ, hd⟩
  · exact ⟨min δ R, lt_min hδ hR, fun r hr hrδ =>
      (main r hr (hrδ.trans (min_le_right _ _))).mp
        (hd r hr (hrδ.trans (min_le_left _ _)))⟩
  · exact ⟨min δ R, lt_min hδ hR, fun r hr hrδ =>
      (main r hr (hrδ.trans (min_le_right _ _))).mpr
        (hd r hr (hrδ.trans (min_le_left _ _)))⟩

end CriticalFK.P29

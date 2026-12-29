import CriticalFK.P29LocalTurn

noncomputable section
open Set Topology Filter Metric

namespace CriticalFK.P29
open S15

theorem LocalTurn.inv {f : ℂ → ℂ} {x v : ℂ} (h : LocalTurn f x v)
    (hc : ContinuousAt f x) (hn : f x ≠ 0) : LocalTurn (fun z => (f z)⁻¹) x v := by
  obtain ⟨R, hR, h⟩ := h
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc ‖f x‖ (norm_pos_iff.mpr hn)
  refine ⟨min R (δ / 2), lt_min hR (half_pos hδ), fun r hr hrR => ?_⟩
  have ht := h r hr (hrR.trans (min_le_left _ _))
  have hs : ∀ t, ‖f (circleLoop x r t) - f x‖ < ‖f x‖ := fun t => by
    rw [← dist_eq_norm]
    apply hd
    rw [circleLoop_dist x hr.le]
    exact lt_of_le_of_lt (hrR.trans (min_le_right _ _)) (half_lt_self hδ)
  let γ : Curve ℂ := ⟨fun t => f (circleLoop x r t), by
    have hc' := ht.continuous.add_const (f x)
    simpa only [sub_add_cancel] using hc'⟩
  have hγ : HasTurn γ 0 := hasTurn_near_const γ (by
    change f (circleLoop x r 1) = f (circleLoop x r 0)
    rw [circleLoop_closed]) hs
  have hnum := (hasTurn_const (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0))).mul ht
  have hden := hγ.mul (hasTurn_const hn)
  have hout := hnum.div hden
  have he : (fun t => (-1 * (f (circleLoop x r t) - f x)) /
      (γ t * f x)) = (fun t => (f (circleLoop x r t))⁻¹ - (f x)⁻¹) := by
    funext t
    have hnt : f (circleLoop x r t) ≠ 0 := hγ.ne_zero t
    change (-1 * (f (circleLoop x r t) - f x)) /
      (f (circleLoop x r t) * f x) = _
    field_simp [hnt, hn]
    <;> ring
  simpa only [zero_add, add_zero, sub_zero, he] using hout

theorem localTurn_inv_iff {f : ℂ → ℂ} {x v : ℂ}
    (hc : ContinuousAt f x) (hn : f x ≠ 0) :
    LocalTurn (fun z => (f z)⁻¹) x v ↔ LocalTurn f x v := by
  constructor
  · intro h
    simpa only [inv_inv] using h.inv (hc.inv₀ hn) (inv_ne_zero hn)
  · exact fun h => h.inv hc hn

end CriticalFK.P29

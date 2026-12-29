import CriticalFK.F01ConePower

/-! Fibres of the union of small corner sectors in the triangle quotient. -/

noncomputable section
open Set

namespace CriticalFK.F01

theorem near_corner_isCorner {r : ℝ} (hr : r < 1) {j : Fin 3} {p : Triangle}
    (hp : ‖triangleCoord (sideReparam j p)‖ ≤ r) (hc : IsCorner p) : p = corner j := by
  obtain ⟨k, rfl⟩ := hc
  by_cases hk : k = j
  · rw [hk]
  · rw [sideCoord_dist_corner, equilateral k j hk] at hp
    linarith

theorem near_corner_regular {r : ℝ} (hr : r < 1) {j : Fin 3} {p : Triangle}
    (hp : ‖triangleCoord (sideReparam j p)‖ ≤ r)
    (hne : triangleCoord (sideReparam j p) ≠ 0) : ¬ IsCorner p := by
  intro hc
  rw [near_corner_isCorner hr hp hc, sideReparam_corner_self,
    triangleCoord_corner_zero] at hne
  exact hne rfl

theorem opposite_edge_barycentric (j a : Fin 3) (hja : j ≠ a) (hjn : j ≠ a + 1)
    (t : Interval) :
    (sideReparam j (edge a t)).val.1 + (sideReparam j (edge a t)).val.2 = 1 := by
  fin_cases j <;> fin_cases a
  all_goals first
    | exact (hja rfl).elim
    | exact (hjn rfl).elim
    | (dsimp [sideReparam, rotateTriangle, Homeomorph.refl, edge]; ring)

theorem near_corner_edge_sides {r : ℝ} (hr : 2 * r < 1) (j a : Fin 3) (t : Interval)
    (h : ‖triangleCoord (sideReparam j (edge a t))‖ ≤ r) : j = a ∨ j = a + 1 := by
  by_contra hn
  push Not at hn
  have hb := barycentric_sum_le_norm (sideReparam j (edge a t)).val
    (sideReparam j (edge a t)).property.1
  change (sideReparam j (edge a t)).val.1 + (sideReparam j (edge a t)).val.2 ≤
    2 * ‖triangleCoord (sideReparam j (edge a t))‖ at hb
  rw [opposite_edge_barycentric j a hn.1 hn.2 t] at hb
  linarith

theorem sideCoord_edge_norm (j : Fin 3) (t : Interval) :
    ‖triangleCoord (sideReparam j (edge j t))‖ = t.val := by
  rw [triangleCoord_sideReparam_edge, Complex.norm_real, Real.norm_of_nonneg t.property.1]

theorem sideCoord_incoming_norm (j : Fin 3) (t : Interval) :
    ‖triangleCoord (sideReparam (j + 1) (edge j t))‖ = 1 - t.val := by
  have h := incoming_sideCoord_norm j (reverseParam t)
  rw [reverseParam_involutive] at h
  exact h

namespace SidePairing
variable {n : ℕ} (P : SidePairing n)

/-- The only identifications between small punctured corners are the cyclic
successor identifications on their two rays. -/
theorem corner_face_eq {ρ : ℝ} (hρ : 2 * ρ < 1) {s r : Fin n × Fin 3}
    {p q : Triangle} (hp : ‖triangleCoord (sideReparam s.2 p)‖ ≤ ρ)
    (hq : ‖triangleCoord (sideReparam r.2 q)‖ ≤ ρ) (hreg : ¬ IsCorner p)
    (he : P.face s.1 p = P.face r.1 q) :
    (s = r ∧ p = q) ∨
      (r = P.vertexPerm s ∧ ∃ t : Interval,
        p = edge s.2 t ∧ q = edge (P.pair s).2 (reverseParam t)) ∨
      (s = P.vertexPerm r ∧ ∃ t : Interval,
        q = edge r.2 t ∧ p = edge (P.pair r).2 (reverseParam t)) := by
  rcases (P.face_eq_iff_of_regular hreg).mp he with h | h
  · obtain ⟨hi, hpq⟩ := Prod.mk.inj h
    have hj : s.2 = r.2 := by
      by_contra hn
      exact small_corner_sectors_disjoint hn hρ p hp (hpq ▸ hq)
    exact Or.inl ⟨Prod.ext hi hj, hpq⟩
  · obtain ⟨a, t, hx, hy⟩ := h
    have hpi : s.1 = a.1 := (Prod.mk.inj hx).1
    have hpe : p = edge a.2 t := (Prod.mk.inj hx).2
    have hqi : r.1 = (P.pair a).1 := (Prod.mk.inj hy).1
    have hqe : q = edge (P.pair a).2 (reverseParam t) := (Prod.mk.inj hy).2
    rcases near_corner_edge_sides hρ s.2 a.2 t (hpe ▸ hp) with hs | hs
    · have hsa : s = a := Prod.ext hpi hs
      have ht : t.val ≤ ρ := by
        simpa only [hpe, hs, sideCoord_edge_norm] using hp
      have hqnext : ‖triangleCoord (sideReparam ((P.pair a).2 + 1) q)‖ ≤ ρ := by
        rw [hqe, incoming_sideCoord_norm]
        exact ht
      have hr : r.2 = (P.pair a).2 + 1 := by
        by_contra hn
        exact small_corner_sectors_disjoint hn hρ q hq hqnext
      right; left
      refine ⟨?_, t, ?_, ?_⟩
      · rw [hsa, P.vertexPerm_apply]
        exact Prod.ext hqi hr
      · simpa [hsa] using hpe
      · simpa [hsa] using hqe
    · have ht : (reverseParam t).val ≤ ρ := by
        change 1 - t.val ≤ ρ
        simpa only [hpe, hs, sideCoord_incoming_norm] using hp
      have hqprev : ‖triangleCoord (sideReparam (P.pair a).2 q)‖ ≤ ρ := by
        rw [hqe, sideCoord_edge_norm]
        exact ht
      have hr : r.2 = (P.pair a).2 := by
        by_contra hn
        exact small_corner_sectors_disjoint hn hρ q hq hqprev
      have hra : r = P.pair a := Prod.ext hqi hr
      right; right
      refine ⟨?_, reverseParam t, ?_, ?_⟩
      · rw [hra, P.vertexPerm_apply, P.involutive]
        exact Prod.ext hpi hs
      · simpa [hra] using hqe
      · rw [hra, P.involutive, reverseParam_involutive]
        exact hpe

end SidePairing
end CriticalFK.F01

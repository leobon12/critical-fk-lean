import CriticalFK.F01FiniteFibers
import CriticalFK.F01Triangle

/-! An arbitrary flat chart sends the local triangle seams into finitely many lines. -/

noncomputable section
open Set Filter Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01

def edgeVector (j : Fin 3) : ℂ := triangleCoord (corner (j + 1)) - triangleCoord (corner j)

theorem norm_edgeVector (j : Fin 3) : ‖edgeVector j‖ = 1 := by
  rw [edgeVector, ← dist_eq_norm]
  exact equilateral _ _ (by fin_cases j <;> decide)

theorem edgeVector_ne_zero (j : Fin 3) : edgeVector j ≠ 0 := by
  intro h
  have := norm_edgeVector j
  rw [h, norm_zero] at this
  norm_num at this

theorem triangleCoord_edge (j : Fin 3) (t : Interval) :
    triangleCoord (edge j t) = edgeVector j * (t.val : ℂ) + triangleCoord (corner j) := by
  fin_cases j <;> simp [edgeVector, edge, corner, triangleCoord] <;> ring

namespace SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem flatChart_local_affine_family (S : P.Space ≃ₜ Sph)
    (e : OpenPartialHomeomorph P.Space ℂ) (he : P.IsFlatChart e) {x : P.Space}
    (hx : x ∈ e.source) :
    ∃ R : Set (ℂ × ℂ), R.Finite ∧ (∀ r ∈ R, ‖r.1‖ = 1) ∧
      ∀ᶠ y in 𝓝 x, ∀ (i : Fin n) (p : Triangle), P.face i p = y →
        ∃ r ∈ R, e y = r.1 * triangleCoord p + r.2 := by
  classical
  let F := {q : Fin n × Triangle // P.faceProjection q = x}
  let : Finite F := (P.faceProjection_fiber_finite x).to_subtype
  have hF : ∀ q : F, ∃ a b : ℂ, ‖a‖ = 1 ∧
      ∀ᶠ p in 𝓝 q.val.2, P.face q.val.1 p ∈ e.source ∧
        e (P.face q.val.1 p) = a * triangleCoord p + b := by
    intro q
    apply he.2
    change P.faceProjection q.val ∈ e.source
    rw [q.property]
    exact hx
  choose a b hab using hF
  let R : Set (ℂ × ℂ) := range (fun q : F => (a q, b q))
  refine ⟨R, finite_range _, ?_, ?_⟩
  · rintro r ⟨q, rfl⟩
    exact (hab q).1
  · have hlocal : ∀ᶠ y in 𝓝 x, ∀ (i : Fin n) (p : Triangle), P.face i p = y →
        ∃ r ∈ R, e (P.face i p) = r.1 * triangleCoord p + r.2 := by
      apply P.eventually_forall_faces S
      intro i p hp
      let q : F := ⟨(i, p), hp⟩
      filter_upwards [(hab q).2] with p' hp'
      exact ⟨(a q, b q), ⟨q, rfl⟩, hp'.2⟩
    filter_upwards [hlocal] with y hy
    intro i p hp
    simpa only [hp] using hy i p hp

theorem flatChart_local_seams (S : P.Space ≃ₜ Sph)
    (e : OpenPartialHomeomorph P.Space ℂ) (he : P.IsFlatChart e) {x : P.Space}
    (hx : x ∈ e.source) :
    ∃ L : Set (ℂ × ℂ), L.Finite ∧ (∀ l ∈ L, l.1 ≠ 0) ∧
      ∀ᶠ y in 𝓝 x, ∀ (i : Fin n) (p : Triangle), P.face i p = y →
        ¬ IsInterior p → ∃ l ∈ L, ((e y - l.2) / l.1).im = 0 := by
  classical
  obtain ⟨R, hRfin, hRunit, hRlocal⟩ := P.flatChart_local_affine_family S e he hx
  let line : (ℂ × ℂ) × Fin 3 → ℂ × ℂ := fun r =>
    (r.1.1 * edgeVector r.2, r.1.2 + r.1.1 * triangleCoord (corner r.2))
  let L : Set (ℂ × ℂ) := line '' (R ×ˢ univ)
  refine ⟨L, (hRfin.prod (finite_univ : (univ : Set (Fin 3)).Finite)).image line, ?_, ?_⟩
  · rintro l ⟨⟨r, j⟩, ⟨hr, _⟩, rfl⟩
    apply mul_ne_zero _ (edgeVector_ne_zero j)
    intro hn
    have hnorm := hRunit r hr
    rw [hn, norm_zero] at hnorm
    norm_num at hnorm
  · filter_upwards [hRlocal] with y hy
    intro i p hp hpi
    obtain ⟨r, hr, heq⟩ := hy i p hp
    obtain ⟨j, t, rfl⟩ := exists_edge_of_not_interior hpi
    refine ⟨line (r, j), ⟨(r, j), ⟨hr, mem_univ _⟩, rfl⟩, ?_⟩
    have hn : r.1 ≠ 0 := by
      intro hn
      have hnorm := hRunit r hr
      rw [hn, norm_zero] at hnorm
      norm_num at hnorm
    have hcoord : (e y - (line (r, j)).2) / (line (r, j)).1 = (t.val : ℂ) := by
      rw [heq, triangleCoord_edge]
      dsimp [line]
      field_simp [edgeVector_ne_zero j]
      ring
    rw [hcoord, Complex.ofReal_im]

end SidePairing
end CriticalFK.F01

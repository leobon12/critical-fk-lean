import CriticalFK.P1930Raw
import CriticalFK.P1503Inner

/-! P1930: the displacement and the anchor distances of the charge of an ordinary sample, as residues. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1930
open I01

variable {e : PassageCase} {r : ℝ} {y : TargetedSample} {q : Charge}

theorem dist_mod {p x s : ℕ} (hs : s < p) : (((x + p - s) % p : ℕ) : ℤ) ≡ x - s [ZMOD (p : ℤ)] := by
  have h : ((x + p - s : ℕ) : ℤ) = x - s + p := by omega
  rw [Int.natCast_mod, h]
  exact (Int.mod_modEq _ _).trans (Int.add_modEq_right)

theorem slot_lt (hq : (targetedView e r y).charge = some q) (h : 0 < q.before.margin (y.offspring e r) q.slot true) :
    q.slot < (y.offspring e r).1 := by
  obtain ⟨x, E, -, -, -, rfl⟩ := charge_read hq
  by_contra h1
  dsimp only at h h1
  have h2 : (initialPolygons (y.offspring e r)).place x = none := by
    simp only [initialPolygons]; exact ite_eq_right h1
  unfold PolygonState.margin at h
  rw [h2] at h
  exact lt_irrefl _ h

theorem offset_mod (hq : (targetedView e r y).charge = some q) (hs : y.source < (y.offspring e r).1)
    (hx : q.slot < (y.offspring e r).1) : q.offset ≡ q.slot - y.source [ZMOD ((y.offspring e r).1 : ℤ)] := by
  obtain ⟨x, E, -, -, -, rfl⟩ := charge_read hq
  unfold Charge.offset Charge.leftDepth Charge.rightDepth
  dsimp only at hx ⊢
  split_ifs
  · exact dist_mod hs
  · have := (dist_mod (x := y.source) hx).neg
    rwa [neg_sub] at this

theorem anchor_mod (hq : (targetedView e r y).charge = some q) (hs : y.source < (y.offspring e r).1) {L : ℤ} {ccw : Bool}
    (h : 0 < q.anchorDistance y.trace L ccw) : ∃ x < (y.offspring e r).1,
      y.trace.apertureSlot (y.aperture e r).step L = some x ∧
      (q.anchorDistance y.trace L ccw : ℤ) ≡ (if ccw then (x:ℤ) - y.source else y.source - x) [ZMOD ((y.offspring e r).1 : ℤ)] := by
  obtain ⟨x, E, -, -, -, rfl⟩ := charge_read hq
  unfold Charge.anchorDistance at h ⊢
  dsimp only at h ⊢
  cases hL : y.trace.apertureSlot (y.aperture e r).step L with
  | none => rw [hL] at h; exact absurd h (lt_irrefl _)
  | some z =>
    rw [hL] at h
    simp only [Option.bind_some] at h ⊢
    by_cases hz : z < (y.offspring e r).1
    · have h2 : (initialPolygons (y.offspring e r)).place z = some ([], z) := by
        simp only [initialPolygons]; exact ite_eq_left hz
      refine ⟨z, hz, rfl, ?_⟩
      rw [h2]
      simp only [ite_true]
      cases ccw
      · exact dist_mod hz
      · exact dist_mod hs
    · have h2 : (initialPolygons (y.offspring e r)).place z = none := by
        simp only [initialPolygons]; exact ite_eq_right hz
      rw [h2] at h; exact absurd h (lt_irrefl _)

/-- A slot given by a residue. -/
theorem slot_of_mod {p x : ℕ} (hx : x < p) {k : ℤ} (h : k ≡ x [ZMOD (p : ℤ)]) : x = (k % (p : ℤ)).toNat := by
  rw [h, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx)]; simp

end CriticalFK.P1930

import CriticalFK.P1765Stop
import CriticalFK.P1734Plan

/-! P1765: one route in two maps with the same outside, also when it stops in the exchanged disk (`P1734.Gap1`). The same induction gives
`P1158.TraceLift` (`P1158.Gap4`), where the exchanged disk is apart or cut off. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1765
open S03 I01 S08 S48 P490 P656 P1158 P659 P1734

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

theorem fuel_enough {E : ED x} (h : Function.Injective E.dart) : Fintype.card (DiskDart E.filling.2) < fuelOf x := by
  have hc := Fintype.card_le_of_injective E.dart h
  rw [P70.tutteSide_card] at hc
  exact Nat.lt_succ_of_le hc

/-- The routes of corresponding callers correspond, if D lies well along the first route. -/
theorem lift_of_good (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (j : ℕ)
    (hP : ∀ (φ : Equiv.Perm ℕ), (∀ i i', Lab ρ i i' → i' = φ i) → ∀ (z : St x) (z' : St x'), SL D D' ρ φ z z' → Stop D j z →
      nextPeel x.2.1 z = none → nextPeel x'.2.1 z' = none)
    {c : FC x} {c' : FC x'} (hv : CallerValid (x := x.2.1) c) (hv' : CallerValid (x := x'.2.1) c') (hl : Located c.disk) (hl' : Located c'.disk)
    (hc : CallerLift D D' ρ c c') (hG : ∀ t, c.target x.2.1 = some t → Good D j (callerTrace x.2.1 c) (first c t)) :
    List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c') := by
  obtain ⟨φ, hφ⟩ := h.names
  have h1 := hc.target ht hφ hv hv'
  cases h2 : c.target x.2.1 with
  | none =>
    rw [h2] at h1
    have h1 : c'.target x'.2.1 = none := h1
    simp [callerTrace, h1, h2]
  | some t =>
    rw [h2] at h1
    have h1 : c'.target x'.2.1 = some (φ t) := h1
    have hG := hG t h2
    rw [trace_eq h2] at hG ⊢
    rw [trace_eq h1]
    have hb := lab_map hφ hc.disk.boundary
    have hp : 0 < c.disk.boundary.length := lt_of_le_of_lt (Nat.zero_le _) (source_lt hv h2)
    have hf : (first c' (φ t)).frame = frameMap φ (first c t).frame := by
      change frameAt c'.disk.boundary c'.sourceIndex (c'.disk.boundary.idxOf (φ t)) = _
      rw [hb, hc.source, idxOf_map_perm, frameAt_map hp]
      rfl
    exact routes h ht hφ (hP φ hφ) _ _ _ _ ⟨caller_initial hv h2, caller_initial hv' h1, hl, hl', hc.disk, hf⟩ hG
      (fuel_enough hv.1) (fuel_enough hv'.1)

/-- **One route in two maps, if D is the disk where a route at or below the caller stops.** -/
theorem Gap1_of : CriticalFK.P1734.Gap1 := by
  intro x x' D D' ρ j h ht hP c c' hv hv' hl hl' hc hs
  obtain ⟨a, g, hg, hi, h1, h2⟩ := hs
  exact lift_of_good h ht j (fun φ hφ z z' S hz hn => stop_same h hφ hP S hz hn) hv hv' hl hl' hc
    fun t h3 => stop_good hi h1 h2 a c hv hg t h3

/-- One route in two maps, if D is apart from the caller or cut off at or below it. -/
theorem traceLift : CriticalFK.P1158.TraceLift := by
  intro x x' D D' ρ h ht c c' hv hv' hl hl' hc hs
  refine lift_of_good h ht D.filling.1 (fun φ hφ z z' S hz hn => ?_) hv hv' hl hl' hc fun t h3 => ?_
  · -- a state in D has its active slot below the length of D
    have h1 := List.idxOf_lt_length_iff.2 (valid_active (x := x.2.1) S.v)
    rw [hz.2, (slotKey_core (j := 0) hz.1).2.2, boundary_length] at h1
    exact (lt_irrefl _ h1).elim
  · rcases hs with hs | hs
    · rw [trace_eq h3]; exact good_disjoint _ _ hs
    · exact cut_good hv hs t h3

end CriticalFK.P1765
#print axioms CriticalFK.P1765.Gap1_of
#print axioms CriticalFK.P1765.traceLift

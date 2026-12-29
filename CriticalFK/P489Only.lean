import CriticalFK.P480Run
import CriticalFK.P489Embed

/-! P489: a step of the peeling determines its two parts with their darts, so a run determines its pieces. -/
noncomputable section
open Function
open scoped Classical
namespace CriticalFK.P489
open S03 S48 F14

variable {T : S08.Filling}

theorem reroot_unique {E E₀ : S08.Filling} {i : ℕ} {r r' : DiskDart E.2 ≃ DiskDart E₀.2} (h : S48.IsReroot E E₀ i r)
    (h' : S48.IsReroot E E₀ i r') : r = r' := by
  refine Equiv.ext fun a => ?_
  have hp := darts_pos a
  have key := auto_id E.2 (fun a => r'.symm (r a)) (fun a => by
      apply r'.injective; rw [h'.2.1, r'.apply_symm_apply, r'.apply_symm_apply, h.2.1])
    (fun a => by apply r'.injective; rw [h'.2.2.1, r'.apply_symm_apply, r'.apply_symm_apply, h.2.2.1])
    (fun hp => by
      have h1 := h.2.2.2.2 0 hp
      rw [← h'.2.2.2.2 0 hp, slot_spec E.2 hp] at h1
      have h2 : r (slot E.2 hp 0) = r' (slot E.2 hp 0) := Option.some.inj h1
      simp only [h2, Equiv.symm_apply_apply]) a
  have := congrArg r' key
  rw [r'.apply_symm_apply] at this
  exact this

theorem join_unique {α : Type} {flip next : α → α} {crossed : α → Prop} {root : α} {e e' : α ≃ DiskDart T.2}
    (h : IsJoin T flip next crossed root e) (h' : IsJoin T flip next crossed root e') : e = e' := by
  refine Equiv.ext fun x => ?_
  have hp := darts_pos (D := T.2) (e x)
  have key := auto_id T.2 (fun a => e' (e.symm a)) (fun a => by
      rw [← h'.1]; congr 1; apply e.injective; rw [h.1, e.apply_symm_apply, e.apply_symm_apply])
    (fun a => by rw [← h'.2.1]; congr 1; apply e.injective; rw [h.2.1, e.apply_symm_apply, e.apply_symm_apply])
    (fun hp => by
      have h1 := h.2.2.2 0 hp
      have h2 := h'.2.2.2 0 hp
      rw [slot_spec T.2 hp] at h1 h2
      have h1 : slot T.2 hp 0 = e root := Option.some.inj h1
      have h2 : slot T.2 hp 0 = e' root := Option.some.inj h2
      rw [h1, e.symm_apply_apply, ← h2, h1]) (e x)
  rw [e.symm_apply_apply] at key
  exact key.symm

/-- One step has unique parts, as pieces. -/
theorem attach_unique {b c : S08.SideLengths} {a : Step} (hT : T.1 = b.perimeter) (hc : S08.lengthStep b a = some c)
    {C E C' E' : Piece T} (h : Attach T a C E) (h' : Attach T a C' E') : C = C' ∧ E = E' := by
  obtain ⟨-, h1, h2⟩ := P480.FAttach.unique (s := a.side) hT ⟨C, E, rfl, rfl, h⟩ ⟨C', E', rfl, rfl, h'⟩
    (by cases a <;> trivial) (by cases a <;> trivial) (by simp [hc]) (by simp [hc])
  obtain ⟨C, u⟩ := C
  obtain ⟨E, v⟩ := E
  obtain ⟨C', u'⟩ := C'
  obtain ⟨E', v'⟩ := E'
  obtain rfl : C = C' := h1
  obtain rfl : E = E' := h2
  rcases a with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨-, E₀, r, e, hr, hq, hJ, p1, p2⟩ := h
    obtain ⟨-, E₀', r', e', hr', hq', hJ', p1', p2'⟩ := h'
    have hE := hr.1
    have hE' := hr'.1
    dsimp only at *
    rw [← hE] at hr
    rw [← hE'] at hr'
    obtain rfl := P480.Rer.right_unique ⟨r, hr⟩ ⟨r', hr'⟩
    obtain rfl := reroot_unique hr hr'
    obtain rfl := join_unique hJ hJ'
    rw [show u = u' from funext fun a => (p1 a).trans (p1' a).symm, show v = v' from funext fun a => (p2 a).trans (p2' a).symm]
    exact ⟨rfl, rfl⟩
  · obtain ⟨-, E₀, r, e, hr, hq, hJ, p1, p2⟩ := h
    obtain ⟨-, E₀', r', e', hr', hq', hJ', p1', p2'⟩ := h'
    have hE := hr.1
    have hE' := hr'.1
    dsimp only at *
    rw [← hE] at hr
    rw [← hE'] at hr'
    obtain rfl := P480.Rer.right_unique ⟨r, hr⟩ ⟨r', hr'⟩
    obtain rfl := reroot_unique hr hr'
    obtain rfl := join_unique hJ hJ'
    rw [show u = u' from funext fun a => (p1 a).trans (p1' a).symm, show v = v' from funext fun a => (p2 a).trans (p2' a).symm]
    exact ⟨rfl, rfl⟩
  · obtain ⟨-, -, E₀, r, e, hr, hq, hJ, p1, p2⟩ := h
    obtain ⟨-, -, E₀', r', e', hr', hq', hJ', p1', p2'⟩ := h'
    have hE := hr.1
    have hE' := hr'.1
    dsimp only at *
    rw [← hE] at hr
    rw [← hE'] at hr'
    obtain rfl := P480.Rer.right_unique ⟨r, hr⟩ ⟨r', hr'⟩
    obtain rfl := reroot_unique hr hr'
    obtain rfl := join_unique hJ hJ'
    rw [show u = u' from funext fun a => (p1 a).trans (p1' a).symm, show v = v' from funext fun a => (p2 a).trans (p2' a).symm]
    exact ⟨rfl, rfl⟩

theorem run_unique {D : S08.Filling} {T : Piece D} {b : S08.SideLengths} {w : List Step} {l : List (Piece D)}
    (h : Run D T b w l) : ∀ {l'}, Run D T b w l' → l = l' := by
  induction h with
  | stop E b h => intro l' h'; cases h'; rfl
  | step T b c a w l C E hT hc hC h hr ih =>
    intro l' h'
    cases h' with
    | step _ _ c' _ _ l' C' E' hT' hc' hC' h' hr' =>
      rw [hc] at hc'
      obtain rfl := Option.some.inj hc'
      obtain ⟨rfl, rfl⟩ := attach_unique hT hc h h'
      rw [ih hr']

end CriticalFK.P489

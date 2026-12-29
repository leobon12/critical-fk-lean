import CriticalFK.P1663Modes

/-! P1727: the slots of a detached disk which come from an interval of slots of the root form an interval. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1727
open S08 P1193 P1663

/-- Heights on the side `a` of the slots `[A, B)`: first one and one after the last. -/
def low (b : SideLengths) (a : F14.Side) (A B : ℕ) : ℕ := match a with | .left => b.left + 1 - B | .right => A - (b.left + 2)
def high (b : SideLengths) (a : F14.Side) (A B : ℕ) : ℕ := match a with | .left => b.left + 1 - A | .right => B - (b.left + 2)

/-- Number of slots of `[A, B)` which the disk of the bridge keeps. -/
def share (q : Word) (e : ℕ) (a : F14.Side) (c j A B : ℕ) : ℕ :=
  min ((P1230.kept q.1 q.1 q.2 e).get a) (high q.1 a A B) - max (c - j) (low q.1 a A B)

variable {q : Word} {e : ℕ}

theorem childSpot_bridge {a : F14.Side} {j : ℕ} {d : SideLengths} (h : q.2[e]? = some (.bridge a j))
    (h' : runLengths q.1 (q.2.take e) = some d) (s s' : ℕ) : childSpot q e s = some s' ↔
      ∃ m, spot q.1 s = some (a, m) ∧ d.get a - j ≤ m ∧ m < (P1230.kept q.1 q.1 q.2 e).get a ∧
        s' = match (generalizing := false) a with | .left => d.left - 1 - m | .right => m - (d.right - j) := by
  unfold childSpot
  simp only [h, h']
  cases hs : spot q.1 s with
  | none => simp
  | some z =>
    obtain ⟨a', m⟩ := z
    dsimp only
    constructor
    · intro h1
      split_ifs at h1 with h2
      obtain ⟨rfl, h3, h4⟩ := h2
      refine ⟨m, rfl, h3, h4, ?_⟩
      cases a' <;> exact (Option.some.inj h1).symm
    · rintro ⟨m', h1, h3, h4, h5⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
      rw [ite_eq_left ⟨rfl, h3, h4⟩, h5]
      cases a' <;> rfl

theorem childSpot_face {a : F14.Side} {r : List ℕ} (h : q.2[e]? = some (.face a r)) (s : ℕ) : childSpot q e s = none := by
  unfold childSpot
  rw [h]
  split
  · rename_i h1 _; cases h1
  · rfl

/-- One interval. -/
theorem arc_kept {a : F14.Side} {j : ℕ} {d : SideLengths} (h : q.2[e]? = some (.bridge a j))
    (h' : runLengths q.1 (q.2.take e) = some d) (A B : ℕ) : ∃ A' B' : ℕ, B' ≤ j ∧ B' - A' = share q e a (d.get a) j A B ∧
      ∀ s', (∃ s, (A ≤ s ∧ s < B) ∧ childSpot q e s = some s') ↔ A' ≤ s' ∧ s' < B' := by
  have h1 := (P1230.kept_spec q.2 q.1 q.1 e (fun _ => le_rfl) a).1
  have h2 := (P1230.kept_spec q.2 q.1 q.1 e (fun _ => le_rfl) a).2.1 e le_rfl d h'
  have key := childSpot_bridge h h'
  unfold share
  set K := (P1230.kept q.1 q.1 q.2 e).get a
  cases a
  · simp only [SideLengths.get] at h1 h2
    simp only [low, high, SideLengths.get]
    refine ⟨d.left - min K (q.1.left + 1 - A), d.left - max (d.left - j) (q.1.left + 1 - B), by omega, by omega, fun s' => ⟨?_, ?_⟩⟩
    · rintro ⟨s, ⟨h3, h4⟩, h5⟩
      obtain ⟨m, h6, h7, h8, h9⟩ := (key s s').1 h5
      simp only [SideLengths.get] at h7 h9
      unfold spot at h6
      split_ifs at h6 with h10 h11 <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at h6
      omega
    · rintro ⟨h3, h4⟩
      have h5 : 0 < q.1.left - (d.left - 1 - s') ∧ q.1.left - (d.left - 1 - s') ≤ q.1.left := by omega
      refine ⟨q.1.left - (d.left - 1 - s'), by omega, (key _ s').2 ⟨d.left - 1 - s', ?_, ?_, by omega, ?_⟩⟩
      · unfold spot; rw [ite_eq_left h5]; congr 2; omega
      · simp only [SideLengths.get]; omega
      · dsimp only; omega
  · simp only [SideLengths.get] at h1 h2
    simp only [low, high, SideLengths.get]
    refine ⟨max (d.right - j) (A - (q.1.left + 2)) - (d.right - j), min K (B - (q.1.left + 2)) - (d.right - j), by omega, by omega, fun s' => ⟨?_, ?_⟩⟩
    · rintro ⟨s, ⟨h3, h4⟩, h5⟩
      obtain ⟨m, h6, h7, h8, h9⟩ := (key s s').1 h5
      simp only [SideLengths.get] at h7 h9
      unfold spot at h6
      split_ifs at h6 with h10 h11 <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and, true_and] at h6
      omega
    · rintro ⟨h3, h4⟩
      refine ⟨q.1.left + 2 + (s' + (d.right - j)), by omega, (key _ s').2 ⟨s' + (d.right - j), ?_, ?_, by omega, ?_⟩⟩
      · unfold spot
        rw [ite_eq_right (by omega), ite_eq_left (by unfold SideLengths.perimeter; omega)]; congr 2; omega
      · simp only [SideLengths.get]; omega
      · dsimp only; omega

/-- Two intervals: nothing is kept or the kept part is wide. -/
theorem kept_wide {a : F14.Side} {j : ℕ} {d : SideLengths} (h : q.2[e]? = some (.bridge a j))
    (h' : runLengths q.1 (q.2.take e) = some d) {ρ : ℝ} {A B : Fin 2 → ℕ}
    (hs : ∀ i, share q e a (d.get a) j (A i) (B i) = 0 ∨ ρ * j ≤ share q e a (d.get a) j (A i) (B i)) :
    P1663.kept q e (arcs A B) = ∅ ∨ Wide ρ j (P1663.kept q e (arcs A B)) := by
  choose A' B' h1 h2 h3 using fun i => arc_kept h h' (A i) (B i)
  have he : P1663.kept q e (arcs A B) = arcs A' B' := by
    ext s'
    constructor
    · rintro ⟨s, ⟨i, hi⟩, hs⟩
      exact ⟨i, (h3 i s').1 ⟨s, hi, hs⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨s, h4, h5⟩ := (h3 i s').2 hi
      exact ⟨s, ⟨i, h4⟩, h5⟩
  by_cases hne : ∃ i, A' i < B' i
  · refine .inr ⟨A', B', he, fun i => ⟨h1 i, ?_⟩, hne⟩
    rcases le_or_gt (B' i) (A' i) with h4 | h4
    · exact .inl h4
    · refine .inr ?_
      rw [← Nat.cast_sub h4.le, h2 i]
      exact (hs i).resolve_left (by rw [← h2 i]; omega)
  · refine .inl ?_
    rw [he]
    push Not at hne
    exact Set.eq_empty_iff_forall_notMem.2 fun s ⟨i, h4, h5⟩ => by have := hne i; omega

theorem kept_face {a : F14.Side} {r : List ℕ} (h : q.2[e]? = some (.face a r)) (E : Set ℕ) : P1663.kept q e E = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun s ⟨t, _, ht⟩ => by rw [childSpot_face h] at ht; cases ht

end CriticalFK.P1727

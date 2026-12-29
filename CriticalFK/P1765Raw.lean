import CriticalFK.P1765Dec
import CriticalFK.P659Raw
import CriticalFK.P480Attach
import CriticalFK.P480Runs

/-! P1765: every rooted disk decomposes at its root, and a peeling step is a decomposition with a choice of the survivor. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1765
open S03 Function I01 S08 S48 P490 P659 F14

variable {F F' : Filling} {sh sh' : ℕ ⊕ List Bool}

theorem ring_dec {A B : Piece F} {s : Side} {runs : List ℕ} (h2 : 2 ≤ F.1) (h : Raw F (.face s runs) A B) : Dec F (.inr (runWord s runs)) A B := by
  obtain ⟨hk, hj, hp, e, he, hC, hR⟩ := h
  exact ⟨run_RW _ _ s hk hj (by omega), by rw [run_true]; exact hp, e, he, hC, hR⟩

theorem dec_ring {A B : Piece F} {s : Side} {runs : List ℕ} (hk : 0 < runs.length) (h : Dec F (.inr (runWord s runs)) A B) :
    Raw F (.face s runs) A B := by
  obtain ⟨H, hp, e, he, hC, hR⟩ := h
  exact ⟨hk, by rw [← H.inner, run_false], by rwa [run_true] at hp, e, he, hC, hR⟩

/-- A step is a decomposition, with the same choice of the survivor in every disk of the same length and shape. -/
theorem raw_dec {a : Step} {C R : Piece F} (h2 : 2 ≤ F.1) (h : Raw F a C R) :
    (∃ sh, Dec F sh C R ∧ ∀ (G : Filling), G.1 = F.1 → ∀ A' B' : Piece G, Dec G sh A' B' → Raw G a A' B') ∨
    ∃ sh, Dec F sh R C ∧ ∀ (G : Filling), G.1 = F.1 → ∀ A' B' : Piece G, Dec G sh A' B' → Raw G a B' A' := by
  rcases a with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨hj, hp, e, he, hC, hR⟩ := h
    refine .inl ⟨.inl j, ⟨hj, hp, e, he, hC, hR⟩, fun G _ A' B' h' => ?_⟩
    obtain ⟨hj', hp', e', he', hC', hR'⟩ := h'
    exact ⟨hj', hp', e', he', hC', hR'⟩
  · obtain ⟨hj, hp, e, he, hC, hR⟩ := h
    refine .inr ⟨.inl R.filling.1, ⟨rfl, hp, e, he, hR, hC⟩, fun G hG A' B' h' => ?_⟩
    obtain ⟨hj', hp', e', he', hC', hR'⟩ := h'
    exact ⟨by omega, hp', e', he', hR', hC'⟩
  · refine .inl ⟨_, ring_dec h2 h, fun G _ A' B' h' => dec_ring h.1 h'⟩

/-- **Every disk of length at least 2 decomposes at its root.** -/
theorem dec_exists (h2 : 2 ≤ F.1) : ∃ sh A B, Dec F sh A B := by
  obtain ⟨p, u | T⟩ := F
  · exact absurd u.2 (by dsimp only at h2; omega)
  dsimp only at h2
  by_cases hb : P73.IsBridgeDisk T
  · obtain ⟨⟨i, C, E⟩, hr⟩ := P73.bridgeRel_exists ⟨T, hb⟩
    obtain ⟨e, he⟩ := (P480.brJ_iff T C E).2 hr
    have := i.isLt
    exact ⟨.inl i, ⟨⟨i, C⟩, fun a => e (.inl (.inl a))⟩, ⟨⟨_, E⟩, fun a => e (.inl (.inr a))⟩, rfl, by dsimp only; omega, e, he,
      fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨⟨j, ⟨l, w, C⟩, E⟩, hr⟩ := P73.faceRel_exists (by omega) ⟨T, hb⟩
    obtain ⟨runs, h1, h3, h4, h5⟩ := P480.runs_of_ring .left (Nat.succ_pos j) w
    obtain ⟨e, he⟩ := (P480.fcJ_iff T C E (Nat.succ_pos j) (by omega) w _ h4 h5).2 hr
    refine ⟨.inr (runWord .left runs), ⟨⟨l, C⟩, fun a => e (.inl (.inl (.inl a)))⟩, ⟨⟨_, E⟩, fun a => e (.inl (.inl (.inr a)))⟩, ?_⟩
    refine ring_dec (F := ⟨p, .inr T⟩) h2 ⟨by omega, h3.symm, by dsimp only; omega, e, he, fun _ => rfl, fun _ => rfl⟩

theorem dec_shape {A B A' B' : Piece F} (hp : 0 < F.1) (h : Dec F sh A B) (h' : Dec F sh' A' B') : sh = sh' :=
  (dec_half (Bis.refl hp) h h' (.inl fun _ h => h)).1

/-- A step at the root of F' is a step at the root of F, if the exchanged part lies in a piece of F or nowhere. -/
theorem raw_back {σ : DiskDart F.2 → DiskDart F'.2 → Prop} {S S'} (h : Bis F F' σ S S') {A B : Piece F} (h2 : 2 ≤ F.1)
    (hD : Dec F sh A B) (hS : Sep S A B) {a : Step} {C' R' : Piece F'} (hR : Raw F' a C' R') : ∃ C R, Raw F a C R := by
  have h2' : 2 ≤ F'.1 := by rw [h.per]; exact h2
  obtain ⟨sh', A', B', hD'⟩ := dec_exists h2'
  obtain rfl := (dec_half h hD hD' hS).1
  rcases raw_dec h2' hR with ⟨sh', h3, h4⟩ | ⟨sh', h3, h4⟩ <;> obtain rfl := dec_shape h.pos' hD' h3
  · exact ⟨_, _, h4 F h.per.symm _ _ hD⟩
  · exact ⟨_, _, h4 F h.per.symm _ _ hD⟩

theorem Sep.symm {S : DiskDart F.2 → Prop} {A B : Piece F} (h : Sep S A B) : Sep S B A := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inr h)
  · exact .inr (.inl h)

/-- A step at the root of F is a step at the root of F', and the pieces correspond. -/
theorem raw_forth {σ : DiskDart F.2 → DiskDart F'.2 → Prop} {S S'} (h : Bis F F' σ S S') (h2 : 2 ≤ F.1) {a : Step} {C R : Piece F}
    (hR : Raw F a C R) (hS : Sep S C R) : ∃ C' R', Raw F' a C' R' ∧ Half σ S S' C C' ∧ Half σ S S' R R' := by
  have h2' : 2 ≤ F'.1 := by rw [h.per]; exact h2
  obtain ⟨sh', A', B', hD'⟩ := dec_exists h2'
  rcases raw_dec h2 hR with ⟨sh, h3, h4⟩ | ⟨sh, h3, h4⟩
  · obtain ⟨rfl, h5, h6⟩ := dec_half h h3 hD' hS
    exact ⟨_, _, h4 F' h.per _ _ hD', h5, h6⟩
  · obtain ⟨rfl, h5, h6⟩ := dec_half h h3 hD' hS.symm
    exact ⟨_, _, h4 F' h.per _ _ hD', h6, h5⟩

end CriticalFK.P1765

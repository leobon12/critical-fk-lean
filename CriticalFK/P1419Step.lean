import CriticalFK.P490Walk
import CriticalFK.P491FaceStep

/-! P1419, one step of one disk: what the step takes off touches a tip of the survivor before it, or the outer vertices of
the ring which it exposes. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1419
open S03 I01 S48 S08 F14 P490

section attach
variable {T : Filling} {β : Type*} {s : DiskDart T.2 → β}

/-- The active edge and its partner start at the tips. -/
theorem root_tips {α : Type} {flip next : α → α} {crossed : α → Prop} {root : α} {e : α ≃ DiskDart T.2}
    (h : IsJoin T flip next crossed root e) (hT : 0 < T.1) (hs : Turn T s) :
    At T s 0 (s (e root)) ∧ At T s 1 (s (e (flip root))) := by
  have h0 : boundaryDart T.2 0 = some (e root) := h.2.2.2 0 hT
  refine ⟨⟨_, h0, rfl⟩, ⟨_, bd_next _ h0, ?_⟩⟩
  rw [hs.next, h.1]

theorem bridge_exposed {side : Side} {j : ℕ} {C E : Piece T} (h : Attach T (.bridge side j) C E) (hs : Turn T s)
    {x : DiskDart T.2} (hx : Exposed C E x) : ¬ diskCrossed T.2 x ∧ ∃ m ≤ 1, At T s m (s x) := by
  cases side
  · obtain ⟨-, E₀, r, e, -, hq, hJ, h1, h2⟩ := h
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨t0, t1⟩ := root_tips hJ (by omega) hs
    rcases y with (a | a) | b
    · exact (hx.1 a (h1 a).symm).elim
    · exact (hx.2 (r.symm a) (by rw [h2, r.apply_symm_apply])).elim
    · refine ⟨fun hc => (hJ.2.2.1 (.inr b)).2 hc, ?_⟩
      cases b
      · exact ⟨0, by omega, t0⟩
      · exact ⟨1, le_rfl, t1⟩
  · obtain ⟨-, E₀, r, e, -, hq, hJ, h1, h2⟩ := h
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨t0, t1⟩ := root_tips hJ (by omega) hs
    rcases y with (a | a) | b
    · exact (hx.2 (r.symm a) (by rw [h2, r.apply_symm_apply])).elim
    · exact (hx.1 a (h1 a).symm).elim
    · refine ⟨fun hc => (hJ.2.2.1 (.inr b)).2 hc, ?_⟩
      cases b
      · exact ⟨0, by omega, t0⟩
      · exact ⟨1, le_rfl, t1⟩

/-- The piece behind a bridge contains a tip. -/
theorem bridge_child {side : Side} {j : ℕ} {C E : Piece T} (h : Attach T (.bridge side j) C E) (hs : Turn T s)
    (hC : 0 < C.filling.1) : ∃ b, ∃ m ≤ 1, At T s m (s (C.dart b)) := by
  cases side
  · obtain ⟨-, E₀, r, e, -, hq, hJ, h1, h2⟩ := h
    obtain ⟨t0, t1⟩ := root_tips hJ (by omega) hs
    obtain ⟨b, -, hb⟩ := bridge_at_left hJ hq (m := 0) hC t1
    exact ⟨b, 1, le_rfl, by rw [h1]; exact (congrArg (At T s 1) hb).mpr t1⟩
  · obtain ⟨-, E₀, r, e, -, hq, hJ, h1, h2⟩ := h
    obtain ⟨t0, t1⟩ := root_tips hJ (by omega) hs
    obtain ⟨b, -, hb⟩ := bridge_at_root hJ hq hs hC t0
    exact ⟨b, 0, by omega, by rw [h1]; exact (congrArg (At T s 0) hb).mpr t0⟩
end attach

section face
variable {D : Filling} {S N : Piece D} {c c' : SideLengths} {side : Side} {runs : List ℕ} {β : Type*}
  {s : DiskDart S.filling.2 → β} (A : P491.FaceStep S N c c' side runs)

theorem face_exposed (hs : Turn S.filling s) {x : DiskDart S.filling.2} (hx : Exposed A.child A.tail x) :
    (¬ diskCrossed S.filling.2 x ∧ ∃ m ≤ 1, At S.filling s m (s x)) ∨
    (diskCrossed S.filling.2 x ∧ ∃ k, s x = s (A.equiv (.inr (k, true))) ∨ s (diskFlip _ x) = s (A.equiv (.inr (k, true)))) := by
  obtain ⟨y, rfl⟩ := A.equiv.surjective x
  have hp : 0 < S.filling.1 := by rw [A.per]; unfold SideLengths.perimeter; omega
  obtain ⟨t0, t1⟩ := root_tips A.joined hp hs
  rcases y with ((a | a) | b) | ⟨k, b⟩
  · exact (hx.1 a (A.childDart a).symm).elim
  · exact (hx.2 (A.reroot.symm a) (by rw [A.tailDart, Equiv.apply_symm_apply])).elim
  · refine .inl ⟨fun hc => (A.joined.2.2.1 (.inl (.inr b))).2 hc, ?_⟩
    cases b
    · exact ⟨0, by omega, t0⟩
    · exact ⟨1, le_rfl, t1⟩
  · refine .inr ⟨(A.joined.2.2.1 (.inr (k, b))).1 trivial, ?_⟩
    cases b
    · exact ⟨cyclicPrev k, .inr (by rw [← A.joined.1]; rfl)⟩
    · exact ⟨k, .inl rfl⟩

/-- The inside of a ring touches a link of the ring. -/
theorem face_child (hs : Turn S.filling s) (hC : 0 < A.child.filling.1) :
    ∃ b x, Exposed A.child A.tail x ∧ diskCrossed S.filling.2 x ∧ s x = s (A.child.dart b) := by
  obtain ⟨a, ha⟩ := bd_exists A.child.filling.2 hC 0
  have H : RW A.child.filling.2 A.outer.2 (runWord side runs) := run_RW _ _ side A.positive A.childPer (by
    have h1 := A.outerPer
    have h2 : S.filling.1 = c.left + c.right + 2 := A.per
    omega)
  have hq : A.outer.1 + 2 = S.filling.1 + ct (runWord side runs) true (runWord side runs).length := by
    rw [run_true]; exact A.outerPer
  obtain ⟨-, ⟨y, h2⟩, -, h4, -⟩ := face_slot_inner H A.joined hq ⟨0, ha⟩
  rw [← A.childDart] at h2 h4
  refine ⟨diskFlip _ a, _, ⟨fun b h => ?_, fun b h => ?_⟩, h4, ?_⟩
  · rw [h2, A.childDart] at h; exact absurd (A.equiv.injective h) (by simp)
  · rw [h2, A.tailDart] at h; exact absurd (A.equiv.injective h) (by simp)
  · rw [hs.next, A.childDart, A.childDart, ← A.joined.1]; rfl
end face

/-- `y` is within `r` of the set `Z`. -/
def Nr (Z : Set ℂ) (r : ℝ) (y : ℂ) : Prop := ∃ z ∈ Z, dist y z < r

theorem Nr.step {Z : Set ℂ} {r ε : ℝ} {x y : ℂ} (h : Nr Z r y) (hx : dist x y < ε) : Nr Z (r + ε) x :=
  let ⟨z, hz, hy⟩ := h; ⟨z, hz, (dist_triangle x y z).trans_lt (by linarith)⟩

theorem track_of {D : Filling} {T : Piece D} {b : SideLengths} {w : List Step} {l : List (Piece D)} {c : ℕ → SideLengths} {E : ℕ → Piece D}
    (h : P491.R.Track D T b w l c E) : Track D T b w l c E :=
  ⟨h.start, h.len0, h.run, h.per, h.last, h.length, fun i hi =>
    let ⟨C, E', h1, h2, h3, _, h5⟩ := h.step i hi; ⟨C, E', h1, h2, h3, h5⟩⟩

section disk
variable {D : Filling} {J : JoinedDisk D.1 D.2} {l : List (Piece D)} {G : Cap J → ℂ} {ε : ℝ}
  {b : SideLengths} {w : List Step} {c : ℕ → SideLengths} {E : ℕ → Piece D}

/-- The tips are the slots 0 and 1. -/
theorem slot_tip (_ : Track D (wholePiece D) b w l c E) {i : ℕ} (hi : i ≤ w.length) {m : ℕ} (hm : m ≤ 1) {x : Cap J}
    (hx : At (E i).filling (origin J ∘ (E i).dart) m x) : ∃ a, x = fr J w c E i ⟨a, (c i).get a⟩ := by
  have hp : (c i).perimeter = (c i).left + (c i).right + 2 := rfl
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · refine ⟨.right, (Front.fr_eq ⟨hi, le_rfl, at_cast hx ?_⟩).symm⟩
    simp only [occSlot, SideLengths.get]
    rw [show (c i).left + 2 + (c i).right = (c i).perimeter by omega, Nat.mod_self]
  · refine ⟨.left, (Front.fr_eq ⟨hi, le_rfl, at_cast hx ?_⟩).symm⟩
    simp only [occSlot, SideLengths.get]; omega

/-- A loose crossed dart has a small cell which contains its two ends. -/
theorem loose_cell (hJ : J.Exact) (hS : FreeSmall J l G ε) {d : DiskDart D.2} (hd : Loose l d) (hc : diskCrossed D.2 d) :
    (∀ u ∈ dartCell J d, dist (G u) (G (origin J d)) < ε) ∧ ∀ u ∈ dartCell J d, dist (G u) (G (origin J (diskFlip D.2 d))) < ε := by
  obtain ⟨t, ht⟩ := darts_inl hc hJ
  have h1 := link_joined hJ ht
  rw [cell_crossed ht]
  refine ⟨?_, ?_⟩ <;> rintro _ ⟨p, rfl⟩
  · exact hS t (loose_free ht hd) _ ⟨⟨p, rfl⟩, spot_side hJ ht p⟩ _ h1.source_mem
  · exact hS t (loose_free ht hd) _ ⟨⟨p, rfl⟩, spot_side hJ ht p⟩ _ h1.target_mem

theorem uncrossed_cell (hJ : J.Exact) {d : DiskDart D.2} (hc : ¬ diskCrossed D.2 d) : dartCell J d = {origin J d} := by
  unfold dartCell origin
  rcases h1 : J.darts.symm (.inl (.inl d)) with t | q
  · have := (hJ.2.2.2.1 (.inl t)).1 ⟨t, rfl⟩
    rw [← h1, Equiv.apply_symm_apply] at this
    exact (hc this).elim
  · rfl

/-- **What a step takes off is near `Z`, or it is in the detached piece, which has a vertex near `Z`**, if the tips before the step and the
outer vertices of its ring are near `Z`. -/
theorem step_near (hJ : J.Exact) (hR : P491.R.Track D (wholePiece D) b w l c E) (hS : FreeSmall J l G ε) (hε : 0 < ε) {Z : Set ℂ} {i : ℕ}
    (hi : i < w.length) (htip : ∀ a, Nr Z ε (G (fr J w c E i ⟨a, (c i).get a⟩)))
    (hring : ∀ side runs (hw : w[i]? = some (.face side runs)) k, Nr Z ε (G (origin J ((E i).dart ((hR.face hw).equiv (.inr (k, true)))))))
    {d : DiskDart D.2} (hd : d ∈ range (E i).dart) (hd' : d ∉ range (E (i + 1)).dart) :
    (∀ u ∈ dartCell J d, Nr Z (2 * ε) (G u)) ∨
    ∃ P a a', l[i]? = some P ∧ d = P.dart a ∧ Nr Z (3 * ε) (G (origin J (P.dart a'))) := by
  have hT := track_of hR
  obtain ⟨hsub, hturn⟩ := hT.cuts (Sub.whole D) (whole_turn hJ hT) hi.le
  obtain ⟨x, rfl⟩ := hd
  -- the common end of both cases
  have key : ∀ (C E' : Piece (E i).filling), l[i]? = some ((E i).under C) → E (i+1) = (E i).under E' →
      (∀ y, Exposed C E' y → (¬ diskCrossed (E i).filling.2 y ∧ ∃ m ≤ 1, At (E i).filling (origin J ∘ (E i).dart) m (origin J ((E i).dart y))) ∨
        (diskCrossed (E i).filling.2 y ∧ (Nr Z ε (G (origin J ((E i).dart y))) ∨ Nr Z ε (G (origin J ((E i).dart (diskFlip _ y))))))) →
      (0 < C.filling.1 → ∃ b, (∃ m ≤ 1, At (E i).filling (origin J ∘ (E i).dart) m (origin J ((E i).dart (C.dart b)))) ∨
        ∃ y, Exposed C E' y ∧ diskCrossed (E i).filling.2 y ∧ origin J ((E i).dart y) = origin J ((E i).dart (C.dart b))) →
      (∀ u ∈ dartCell J ((E i).dart x), Nr Z (2 * ε) (G u)) ∨
      ∃ P a a', l[i]? = some P ∧ (E i).dart x = P.dart a ∧ Nr Z (3 * ε) (G (origin J (P.dart a'))) := by
    intro C E' h1 h2 h3 h4
    have hcell : ∀ y, Exposed C E' y → ∀ u ∈ dartCell J ((E i).dart y), Nr Z (2 * ε) (G u) := by
      intro y hy u hu
      rcases h3 y hy with ⟨h5, m, hm, h6⟩ | ⟨h5, h6⟩
      · rw [uncrossed_cell hJ fun h => h5 ((hsub.cross y).2 h)] at hu
        obtain rfl : u = _ := hu
        obtain ⟨a, ha⟩ := slot_tip hT hi.le hm h6
        rw [ha]
        obtain ⟨z, hz, h7⟩ := htip a
        exact ⟨z, hz, by linarith⟩
      · obtain ⟨h7, h8⟩ := loose_cell hJ hS (hT.loose (Sub.whole D) (whole_turn hJ hT) hi h1 h2 hy) ((hsub.cross y).1 h5)
        rw [two_mul]
        rcases h6 with h6 | h6
        · exact h6.step (h7 u hu)
        · rw [hsub.flip] at h6; exact h6.step (h8 u hu)
    by_cases hx : ∃ a, x = C.dart a
    · obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, h5⟩ := h4 (pos_of_dart a)
      refine .inr ⟨_, a, b, h1, rfl, ?_⟩
      change Nr Z (3 * ε) (G (origin J ((E i).dart (C.dart b))))
      rcases h5 with ⟨m, hm, h6⟩ | ⟨y, h6, h7, h8⟩
      · obtain ⟨a, ha⟩ := slot_tip hT hi.le hm h6
        rw [ha]
        obtain ⟨z, hz, h7⟩ := htip a
        exact ⟨z, hz, by linarith⟩
      · rw [← h8]
        obtain ⟨z, hz, h9⟩ := hcell y h6 _ (origin_cell hJ _)
        exact ⟨z, hz, by linarith⟩
    · refine .inl (hcell x ⟨fun a h => hx ⟨a, h⟩, fun a h => hd' ?_⟩)
      rw [h2, h]; exact ⟨a, rfl⟩
  rcases hw : w[i] with ⟨side, j⟩ | ⟨side, runs⟩
  · obtain ⟨C, E', h1, h2, -, h3⟩ := hT.step i hi
    rw [hw] at h3
    refine key C E' h1 h2 (fun y hy => .inl ?_) fun hC => ?_
    · exact bridge_exposed (s := origin J ∘ (E i).dart) h3 hturn hy
    · obtain ⟨b, hb⟩ := bridge_child (s := origin J ∘ (E i).dart) h3 hturn hC
      exact ⟨b, .inl hb⟩
  · have hw' : w[i]? = some (.face side runs) := (List.getElem?_eq_getElem hi).trans (congrArg some hw)
    refine key (hR.face hw').child (hR.face hw').tail (hR.face_child hw') (hR.face hw').next (fun y hy => ?_) fun hC => ?_
    · refine (face_exposed (s := origin J ∘ (E i).dart) (hR.face hw') hturn hy).imp id fun ⟨h5, k, h6⟩ => ⟨h5, ?_⟩
      have h7 := hring side runs hw' k
      rcases h6 with h6 | h6
      · left; rw [show origin J ((E i).dart y) = _ from h6]; exact h7
      · right; rw [show origin J ((E i).dart (diskFlip _ y)) = _ from h6]; exact h7
    · obtain ⟨b, y, h5, h6, h7⟩ := face_child (s := origin J ∘ (E i).dart) (hR.face hw') hturn hC
      exact ⟨b, .inr ⟨y, h5, h6, h7⟩⟩
end disk
#print axioms step_near
end CriticalFK.P1419

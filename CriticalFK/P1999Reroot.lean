import CriticalFK.P1999Events
import CriticalFK.P1291Resume

/-! P1999: a disk and the same disk with another root have the same flags, the same cell, and the same exposed triangles in a step. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1999
open ST1 S03 S08 S48 I01 P526 P656 P659

variable {n : ℕ+} {M : Decorated n}

/-- D' is D with its root at the slot i. -/
structure Turned (D D' : EmbeddedDisk M) (i : ℕ) (r : DiskDart D'.filling.2 ≃ DiskDart D.filling.2) : Prop where
  root : IsReroot D'.filling D.filling i r
  dart : ∀ a, D'.dart a = D.dart (r a)
  blue : D'.blue = D.blue
  pos : 0 < D.filling.1

variable {D D' : EmbeddedDisk M} {i : ℕ} {r : DiskDart D'.filling.2 ≃ DiskDart D.filling.2}

theorem Turned.slots (T : Turned D D' i r) (a) : (∀ m < D'.filling.1, boundaryDart D'.filling.2 m ≠ some a) ↔
    ∀ m < D.filling.1, boundaryDart D.filling.2 m ≠ some (r a) := by
  obtain ⟨h1, -, -, -, h5⟩ := T.root
  constructor
  · intro h m hm he
    have hp := T.pos
    let m' := (m + (D.filling.1 - i % D.filling.1)) % D.filling.1
    have hm' : m' < D'.filling.1 := by rw [h1]; exact Nat.mod_lt _ hp
    have e : (m' + i) % D.filling.1 = m := by
      have hi := Nat.mod_lt i hp
      have : m' + i ≡ m [MOD D.filling.1] := by
        have a1 : m' ≡ m + (D.filling.1 - i % D.filling.1) [MOD D.filling.1] := Nat.mod_modEq _ _
        have a2 : i ≡ i % D.filling.1 [MOD D.filling.1] := (Nat.mod_modEq _ _).symm
        refine (a1.add a2).trans ?_
        rw [show m + (D.filling.1 - i % D.filling.1) + i % D.filling.1 = m + D.filling.1 by omega]
        simp [Nat.ModEq]
      have h2 : (m' + i) % D.filling.1 = m % D.filling.1 := this
      rw [h2, Nat.mod_eq_of_lt hm]
    have h2 := h5 m' hm'
    rw [e, he] at h2
    obtain ⟨b, hb, hb'⟩ := Option.map_eq_some_iff.1 h2
    exact h m' hm' (hb.trans (congrArg some (r.injective hb')))
  · intro h m hm he
    have h2 := h5 m hm
    rw [he] at h2
    exact h _ (Nat.mod_lt _ T.pos) h2.symm

theorem Turned.flags (T : Turned D D' i r) (t : Flag n) : t ∈ D'.flags ↔ t ∈ D.flags := by
  constructor
  · rintro ⟨a, ha, u, hu, htu⟩
    exact ⟨r a, (T.slots a).1 ha, u, (T.dart a).symm.trans hu, htu⟩
  · rintro ⟨a, ha, u, hu, htu⟩
    obtain ⟨a, rfl⟩ := r.surjective a
    exact ⟨a, (T.slots a).2 ha, u, (T.dart a).trans hu, htu⟩

theorem Turned.cell (T : Turned D D' i r) : D'.cell = D.cell := by
  have h1 : D'.edgeSkeleton = D.edgeSkeleton := by
    unfold EmbeddedDisk.edgeSkeleton
    simp only [T.dart]
    exact r.surjective.iUnion_comp (fun a => tutteSideTrace M (D.dart a))
  have h2 : D'.filling.1 = D.filling.1 := T.root.1
  have h3 : D'.flags = D.flags := Set.ext T.flags
  have h4 := T.pos.ne'
  unfold EmbeddedDisk.cell
  rw [h1, h2, h3]
  simp [h4]

theorem Turned.boundary (T : Turned D D' i r) : D'.boundary = D.boundary.rotate i := by
  rw [← atRoot_boundary D T.root]
  have : D'.dart = D.dart ∘ r := funext T.dart
  unfold EmbeddedDisk.boundary atRoot
  dsimp only
  rw [this]

variable {k : ℕ} {x : FiniteSample k} {D D' : EmbeddedDisk (representative x.1.1)} {r : DiskDart D'.filling.2 ≃ DiskDart D.filling.2}
  {b : SlotFrame} {a : PeelEvent (representative x.1.1)}

theorem Turned.active (T : Turned D D' i r) : activeEdgeTrace (⟨D', b⟩ : PeelState _) = activeEdgeTrace ⟨D, b⟩ := by
  unfold activeEdgeTrace
  simp only [T.dart]
  exact r.surjective.iUnion_comp (fun a => ⋃ (_ : sideNumber (D.dart a) = b.active), tutteSideTrace _ (D.dart a))

theorem Turned.panel (T : Turned D D' i r) (h : IsPeelEvent x ⟨D, b⟩ a) (h' : IsPeelEvent x ⟨D', b⟩ a) {s : F14.Side} {runs : List ℕ}
    (hs : a.step = .face s runs) : (facePanel x ⟨D', b⟩ a).outer = (facePanel x ⟨D, b⟩ a).outer ∧
      ∀ lo hi t, t ∈ (facePanel x ⟨D', b⟩ a).sliceFlags lo hi ↔ t ∈ (facePanel x ⟨D, b⟩ a).sliceFlags lo hi := by
  obtain ⟨e, he, ho, hm⟩ := P1351.panel_face hs h
  obtain ⟨e', he', ho', hm'⟩ := P1351.panel_face hs h'
  refine ⟨ho'.trans ho.symm, fun lo hi t => ?_⟩
  obtain ⟨F, r₀, hT⟩ := valid_rooted h.1
  have hA : ActiveModel (⟨D, b⟩ : PeelState _) (faceFlip a.child.filling.2 a.after.disk.filling.2)
      (faceNext a.child.filling.2 a.after.disk.filling.2 (runWord s runs)) (faceCrossed a.child.filling.2 a.after.disk.filling.2)
      (.inl (.inr false)) (e'.trans r) := by
    obtain ⟨c1, c2, c3, c4⟩ := he'.1
    obtain ⟨-, h2, h3, h4, -⟩ := T.root
    refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, ?_⟩
    · exact (congrArg r (c1 y)).trans (h2 _)
    · exact (congrArg r (c2 y)).trans (h3 _)
    · exact (c3 y).trans (h4 _)
    · rw [← c4]; exact congrArg sideNumber (T.dart _).symm
  have key : ∀ j, D'.dart (e' (.inr j)) = D.dart (e (.inr j)) := fun j => by
    have := P1351.ring_unique rfl rfl _ (hT.join h.1.1 he.1) (hT.join h.1.1 hA) j
    rw [T.dart]
    exact congrArg D.dart (r₀.symm.injective this).symm
  rw [hm, hm']
  simp only [key]

/-- **The exposed triangles do not depend on the root.** -/
theorem Turned.exposed (T : Turned D D' i r) (h : IsPeelEvent x ⟨D, b⟩ a) (h' : IsPeelEvent x ⟨D', b⟩ a) :
    exposedOperation x ⟨D', b⟩ a = exposedOperation x ⟨D, b⟩ a := by
  unfold exposedOperation
  cases hs : a.step with
  | bridge s j => exact T.active
  | face s runs =>
    obtain ⟨h1, h2⟩ := T.panel h h' hs
    dsimp only
    unfold RingPanel.slice
    rw [T.active, h1, Set.ext (h2 0 _)]
theorem Turned.symm (T : Turned D D' i r) : ∃ j, Turned D' D j r.symm := by
  obtain ⟨j, hj⟩ := P1291.reroot_symm T.root
  exact ⟨j, hj, fun a => by rw [T.dart, r.apply_symm_apply], T.blue.symm, by rw [T.root.1]; exact T.pos⟩

theorem Turned.back (T : Turned D D' i r) (hz : PeelState.Valid ⟨D, b⟩) (h : IsPeelEvent x ⟨D', b⟩ a) : IsPeelEvent x ⟨D, b⟩ a := by
  refine event_unroot (z := ⟨D, b⟩) hz T.root ?_
  obtain ⟨F, f, s, bl⟩ := D'
  have h1 : f = D.dart ∘ r := funext T.dart
  have h2 : bl = D.blue := T.blue
  clear T
  dsimp only at r
  rw [h1, h2] at h
  exact h

/-- The steps do not depend on the root. -/
theorem Turned.event (T : Turned D D' i r) (hz : PeelState.Valid ⟨D, b⟩) (hz' : PeelState.Valid ⟨D', b⟩) :
    IsPeelEvent x ⟨D', b⟩ = IsPeelEvent x ⟨D, b⟩ := by
  obtain ⟨j, T'⟩ := T.symm
  exact funext fun a => propext ⟨T.back hz, T'.back hz'⟩
end CriticalFK.P1999

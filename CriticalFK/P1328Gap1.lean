import CriticalFK.P1284Plan
import CriticalFK.P503Assemblies

/-! A function which is constant at the vertices of a ring gluing restricts to
functions constant at the vertices of both glued disks, for every number of
consumed outer slots, the full one included (`CriticalFK.P1284.Gap1`). -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1328
open Equiv ST1 S03 P73 I01

section Ring
open P84 P84.RingData
variable {R I β : Type} [Finite I] (G : RingData R I) {f : G.Y → β}

/-- The common value at the blue corners. -/
theorem blue_value (hf : ∀ y, f (G.gFlip y) = f (G.gNext y)) (i : I) (hb : ∃ i, G.w i = true) :
    f (.inr (G.s⁻¹ i, true)) = f (.inl (G.b i)) := by
  obtain ⟨j, hj⟩ := hb
  have hstep : ∀ i, f (.inr (G.s⁻¹ i, true)) = f (G.gNext (.inr (i, false))) :=
    fun i => hf (.inr (i, false))
  have h1 : ∀ i, G.w i = true → f (.inr (G.s⁻¹ i, true)) = f (.inl (G.b i)) := by
    intro i hi
    have h := G.gNext_diff i
    rw [hi] at h
    rw [hstep, (G.b_true i hi).1]
    exact congrArg f h
  refine G.ind_bwd (Q := fun i => f (.inr (G.s⁻¹ i, true)) = f (.inl (G.b i))) ?_ (h1 j hj) i
  intro i hi
  cases hw : G.w i
  · have h := G.gNext_same i
    rw [hw] at h
    rw [hstep, ← G.b_false i hw, ← hi, show G.s⁻¹ (G.s i) = i from G.s.symm_apply_apply i]
    exact congrArg f h
  · exact h1 i hw

/-- The common value at the red corners. -/
theorem red_value (hf : ∀ y, f (G.gFlip y) = f (G.gNext y)) (i : I) (hb : ∃ i, G.w i = false) :
    f (.inr (i, false)) = f (.inl (G.r i)) := by
  obtain ⟨j, hj⟩ := hb
  have hstep : ∀ i, f (.inr (G.s i, false)) = f (G.gNext (.inr (i, true))) :=
    fun i => hf (.inr (i, true))
  have h1 : ∀ i, G.w i = false → f (.inr (G.s i, false)) = f (.inl (G.r (G.s i))) := by
    intro i hi
    have h := G.gNext_diff i
    rw [hi] at h
    rw [hstep, (G.r_false i hi).1]
    exact congrArg f h
  refine G.ind_fwd (Q := fun i => f (.inr (i, false)) = f (.inl (G.r i))) ?_ (h1 j hj) i
  intro i hi
  cases hw : G.w i
  · exact h1 i hw
  · have h := G.gNext_same i
    rw [hw] at h
    rw [hstep, G.r_true i hw, ← hi]
    exact congrArg f h

/-- Restriction to the darts outside the ring. -/
theorem ring_restrict (hf : ∀ y, f (G.gFlip y) = f (G.gNext y)) (x : R) :
    f (.inl (G.a x)) = f (.inl (G.p x)) := by
  have h := hf (.inl x)
  change f (.inl (G.a x)) = _ at h
  rw [h]
  by_cases hx : ∃ i, G.base i = x
  · obtain ⟨i, rfl⟩ := hx
    rw [G.gNext_base]
    cases hw : G.w i
    · rw [red_value G hf i ⟨i, hw⟩, (G.r_false i hw).2]
    · have h2 := blue_value G hf (G.s i) ⟨i, hw⟩
      rw [show G.s⁻¹ (G.s i) = i from G.s.symm_apply_apply i, (G.b_true i hw).2] at h2
      exact h2
  · rw [G.gNext_out x (fun i hi => hx ⟨i, hi⟩)]

end Ring

/-- Removing an inserted point keeps the invariance of a function. -/
theorem pointInsert_restrict {α β : Type} [Finite α] (r : Perm α) (a : α) {g : α ⊕ Unit → β}
    (hg : ∀ x, g (pointInsert r a x) = g x) (x : α) : g (.inl (r x)) = g (.inl x) := by
  by_cases h : x = a
  · subst h
    have h1 := hg (.inl x)
    have h2 := hg (.inr ())
    rw [pointInsert_at] at h1
    rw [pointInsert_new] at h2
    exact h2.trans h1
  · have h1 := hg (.inl x)
    rwa [pointInsert_other r a x h] at h1

/-- Removing the chord and the cap of a disk. -/
theorem chord_restrict {q : ℕ} {β : Type} (E : Disk q) (k : ℕ) {g : ChordDart E → β}
    (hg : ∀ x, g (chordFlip E x) = g (chordFace E k x)) (a : DiskDart E) :
    g (.inl (.inl (diskNext E (diskFlip E a)))) = g (.inl (.inl a)) := by
  have h1 : ∀ x, g (chordRotation E k x) = g x := by
    intro x
    have h := hg (chordFlip E (chordRotation E k x))
    rw [chordFlip_involutive E] at h
    rw [h]
    change g ((chordRotation E k)⁻¹ (chordFlip E (chordFlip E _))) = _
    rw [chordFlip_involutive E]
    exact congrArg g ((chordRotation E k).symm_apply_apply x)
  have h2 : ∀ x, g (.inl (capRotation E x)) = g (.inl x) := pointInsert_restrict _ _ h1
  cases E with
  | inl E => exact Fin.elim0 a
  | inr T =>
    have h3 := pointInsert_restrict (g := fun x => g (.inl x))
      (representative T.2.val).1.val (root T.1) h2
    let r : Perm (Dart T.1) := (representative T.2.val).1.val
    have ha : edgeFlip T.1 (edgeFlip T.1 a) = a := P72.flip_flip a
    refine (congrArg (fun x : Dart T.1 => g (.inl (.inl (r.symm x)))) ha).trans ?_
    exact (h3 (r.symm a)).symm.trans
      (congrArg (fun x : Dart T.1 => g (.inl (.inl x))) (r.apply_symm_apply a))

theorem diskFlip_flip {p : ℕ} (D : Disk p) (a : DiskDart D) : diskFlip D (diskFlip D a) = a := by
  cases D with
  | inl D => exact Fin.elim0 a
  | inr T => exact P72.flip_flip a

theorem faceFlip_flip {p q m : ℕ} (D : Disk p) (E : Disk q)
    (a : FaceDart D E m) : faceFlip D E (faceFlip D E a) = a := by
  rcases a with ((a | a) | b) | ⟨i, _ | _⟩
  · exact congrArg (fun x => Sum.inl (Sum.inl (Sum.inl x))) (diskFlip_flip D a)
  · exact congrArg (fun x => Sum.inl (Sum.inl (Sum.inr x))) (diskFlip_flip E a)
  · exact congrArg (fun x => Sum.inl (Sum.inr x)) (Bool.not_not b)
  · exact congrArg (fun x => Sum.inr (x, false)) (P84.next_prev i)
  · exact congrArg (fun x => Sum.inr (x, true)) (P84.prev_next i)

/-- Vertex restriction for every word with `k ≤ q + 1` blue letters. -/
theorem face_restrict {l q k : ℕ} (D : Disk l) (E : Disk q) (hk : 0 < k) (hle : k ≤ q+1)
    (w : RingWord k l) (word : List Bool) (hlen : word.length = k+l)
    (hw : ∀ i : Fin (k+l), word[finCongr hlen.symm i] = w.val i)
    {β : Type} (v : FaceDart D E word.length → β)
    (hv : ∀ a, v (faceNext D E word (faceFlip D E a)) = v a) :
    P490.Turn ⟨l, D⟩ (fun a => v (.inl (.inl (.inl a)))) ∧
    P490.Turn ⟨q, E⟩ (fun a => v (.inl (.inl (.inr a)))) := by
  let G := faceRing E D k hk hle w
  let f : G.Y → β := fun y => v (P503.faceLabels D E hk hle w word hlen y)
  have hf : ∀ y, f (G.gFlip y) = f (G.gNext y) := by
    intro y
    change v (P503.faceLabels D E hk hle w word hlen _) = v (P503.faceLabels D E hk hle w word hlen _)
    rw [P503.faceLabels_flip, P503.faceLabels_next D E hk hle w word hlen hw, ← hv,
      faceFlip_flip D E]
  have hr := ring_restrict G hf
  constructor
  · intro a
    have h := hr (.inr (diskFlip D a))
    change v (.inl (.inl (.inl (P84.dA D _)))) = v (.inl (.inl (.inl (P84.dP D _)))) at h
    rw [P84.dA_apply, P84.dP_apply, diskFlip_flip] at h
    exact h.symm
  · exact chord_restrict E k (g := fun x => f (.inl (.inl x))) (fun x => hr (.inl x))

theorem Gap1_of : P1284.Gap1 := by
  intro k q D E side runs hk hsum hmono β v hv
  have hlen : (runWord side runs).length = runs.length + k :=
    (P503.runWord_counts side runs).1.trans (by rw [hsum])
  exact face_restrict D E hk (by omega)
    (P503.ringWordOfList _ hlen (P503.runWord_counts side runs).2) _ hlen (fun _ => rfl) v hv

#print axioms Gap1_of
end CriticalFK.P1328

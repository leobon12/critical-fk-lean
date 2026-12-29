import CriticalFK.P1376Vertex
import CriticalFK.P1312Jump
import CriticalFK.P506Repair

/-! P1376: after a step of the peeling the new active edge touches what the step has exposed. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1376
open I01 S03 S08 S48 P490 P1312

variable {n : ℕ+} {M : ST1.Decorated n}

/-- The edges with labels `u` and `v` have a common point. -/
def Meet (M : ST1.Decorated n) (u v : ℕ) : Prop :=
  ∃ p, (∃ a : TutteSide M, sideNumber a = u ∧ p ∈ tutteSideTrace M a) ∧
    ∃ a : TutteSide M, sideNumber a = v ∧ p ∈ tutteSideTrace M a

theorem Meet.symm {u v : ℕ} (h : Meet M u v) : Meet M v u := by
  obtain ⟨p, h1, h2⟩ := h; exact ⟨p, h2, h1⟩

theorem slot_meet {D : EmbeddedDisk M} (hx : P872.Exact D) (hv : Vert D)
    {a : DiskDart D.filling.2} (ha : Slot D.filling.2 a) :
    Meet M (sideNumber (D.dart a)) (sideNumber (D.dart (diskNext D.filling.2 a))) := by
  refine ⟨sideOrigin M (D.dart (diskNext D.filling.2 a)), ⟨_, rfl, ?_⟩, _, rfl,
    P506.sideOrigin_mem_trace M _⟩
  have h : sideOrigin M (D.dart (diskNext D.filling.2 a)) =
    sideOrigin M (D.dart (diskFlip D.filling.2 a)) := Turn.next hv a
  rw [h]
  obtain ⟨q, hq⟩ := P872.uncrossed hx ha.uncrossed
  have h2 : tutteSideTrace M (D.dart (diskFlip D.filling.2 a)) = tutteSideTrace M (D.dart a) := by
    rw [hx.1, hq, P872.base_flip]
  rw [← h2]
  exact P506.sideOrigin_mem_trace M _

/-- Neighbours in the cyclic boundary. -/
theorem rotate_meet {D : EmbeddedDisk M} (hx : P872.Exact D) (hv : Vert D) {i j : ℕ} {u v : ℕ}
    (hu : (D.boundary.rotate i)[j]? = some u) (hw : (D.boundary.rotate i)[j+1]? = some v) :
    Meet M u v := by
  have hl : j + 1 < D.boundary.length := by
    have := (List.getElem?_eq_some_iff.mp hw).1
    simpa using this
  have hlen := P656.boundary_length D
  have hp : 0 < D.filling.1 := by omega
  rw [List.getElem?_rotate (by omega), hlen] at hu hw
  obtain ⟨a, ha⟩ := P487.bd_exists D.filling.2 hp (j+i)
  have key : ∀ m b, boundaryDart D.filling.2 m = some b →
      D.boundary[m % D.filling.1]? = some (sideNumber (D.dart b)) := by
    intro m b hb
    have hm := Nat.mod_lt m hp
    rw [P656.boundary_get D hm]
    have h1 := P656.slotDart_spec D hp (m % D.filling.1)
    rw [P160.boundary_mod, hb] at h1
    rw [Option.some.inj h1]
  have h1 := key _ _ ha
  have h2 := key _ _ (bd_next D.filling.2 ha)
  rw [hu] at h1
  rw [show j + 1 + i = j + i + 1 by omega, h2] at hw
  rw [Option.some.inj h1, ← Option.some.inj hw]
  exact slot_meet hx hv ⟨_, ha⟩

theorem slots_meet {z : PeelState M} (hz : z.Valid) (hx : P872.Exact z.disk) (hv : Vert z.disk)
    {u v : ℕ} {A B : List ℕ} (h : z.frame.slots.reverse = A ++ u :: v :: B) : Meet M u v := by
  obtain ⟨-, -, i, hi⟩ := hz
  refine rotate_meet hx hv (i := i) (j := A.length) ?_ ?_ <;> rw [← hi, h] <;> simp

theorem slots_reverse (b : SlotFrame) :
    b.slots.reverse = b.right ++ [b.active] ++ b.left.reverse ++ [b.target] := by
  simp [SlotFrame.slots]

theorem bridge_split {b c : SlotFrame} {s : F14.Side} {j p : ℕ}
    (h : bridgeSlots b s j p = some c) :
    (∃ A B, b.slots.reverse = A ++ p :: c.active :: B) ∨
      ∃ A B, b.slots.reverse = A ++ c.active :: p :: B := by
  unfold bridgeSlots at h
  simp only [bind, Option.bind] at h
  split_ifs at h with h0 h1
  cases hd : (b.sideList s)[(b.sideList s).length - j - 1]? with
  | none => rw [hd] at h; cases h
  | some d =>
  cases ha : (b.sideList s)[(b.sideList s).length - j - 2]? with
  | none => rw [hd, ha] at h; cases h
  | some a =>
  rw [hd, ha] at h
  dsimp only at h
  split_ifs at h with h2
  obtain ⟨rfl, -, -⟩ := h2
  cases Option.some.inj h
  have hs : b.sideList s = (b.sideList s).take ((b.sideList s).length - j - 2) ++
      a :: d :: (b.sideList s).drop ((b.sideList s).length - j) := by
    obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.mp hd
    conv_lhs => rw [← List.take_append_drop ((b.sideList s).length - j - 2) (b.sideList s)]
    rw [List.drop_eq_getElem_cons l1]
    congr 2
    rw [show (b.sideList s).length - j - 2 + 1 = (b.sideList s).length - j - 1 by omega,
      List.drop_eq_getElem_cons l2]
    congr 2; omega
  have hc : (b.replace s ((b.sideList s).take ((b.sideList s).length - j - 2)) a).active = a := by
    cases s <;> rfl
  rw [hc, slots_reverse]
  generalize (b.sideList s).take ((b.sideList s).length - j - 2) = U at hs
  generalize (b.sideList s).drop ((b.sideList s).length - j) = V at hs
  cases s with
  | left =>
    left
    change b.left = _ at hs
    exact ⟨b.right ++ [b.active] ++ V.reverse, U.reverse ++ [b.target], by rw [hs]; simp⟩
  | right =>
    right
    change b.right = _ at hs
    exact ⟨U, V ++ [b.active] ++ b.left.reverse ++ [b.target], by rw [hs]; simp⟩

theorem face_split {b c : SlotFrame} {s : F14.Side} {k : ℕ} {xs : List ℕ} {o : Bool}
    (h : faceSlots b s k xs o = some c) :
    c.active ∈ xs ∨ (∃ A B, b.slots.reverse = A ++ b.active :: c.active :: B) ∨
      ∃ A B, b.slots.reverse = A ++ c.active :: b.active :: B := by
  unfold faceSlots at h
  simp only [bind, Option.bind] at h
  split_ifs at h with h0 h1 h2 h3
  · cases ha : (b.sideList s).getLast? with
    | none => rw [ha] at h; cases h
    | some a =>
    rw [ha] at h
    dsimp only at h
    split_ifs at h
    cases Option.some.inj h
    obtain ⟨U, hU⟩ := List.getLast?_eq_some_iff.mp ha
    right
    rw [slots_reverse]
    cases s with
    | left =>
      left
      change b.left = _ at hU
      exact ⟨b.right, U.reverse ++ [b.target], by rw [hU]; simp [SlotFrame.replace]⟩
    | right =>
      right
      change b.right = _ at hU
      exact ⟨U, b.left.reverse ++ [b.target], by rw [hU]; simp [SlotFrame.replace]⟩
  · cases ha : xs.getLast? with
    | none => rw [ha] at h; cases h
    | some a =>
    rw [ha] at h
    cases Option.some.inj h
    left
    have := List.mem_of_getLast? ha
    cases s <;> exact this

theorem active_dart {z : PeelState M} (hz : z.Valid) :
    ∃ d, Slot z.disk.filling.2 d ∧ sideNumber (z.disk.dart d) = z.frame.active :=
  mem_boundary.mp (P874.active_boundary hz)

/-- A dart with the active label shows its whole edge in the active trace. -/
theorem active_of {z : PeelState M} (hz : z.Valid) {a : TutteSide M}
    (ha : sideNumber a = z.frame.active) : tutteSideTrace M a ⊆ activeEdgeTrace z := by
  obtain ⟨d, -, hd⟩ := active_dart hz
  rw [P656.sideNumber_injective (ha.trans hd.symm)]
  exact P872.active_trace hd

theorem active_nonempty {z : PeelState M} (hz : z.Valid) : (activeEdgeTrace z).Nonempty := by
  obtain ⟨d, -, hd⟩ := active_dart hz
  exact ⟨_, P872.active_trace hd (P506.sideOrigin_mem_trace M _)⟩

/-- The new active edge touches the exposed operation. -/
theorem touch {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)}
    {a : PeelEvent (ST1.representative x.1.1)} (hx : P872.Exact z.disk) (hv : Vert z.disk)
    (h : IsPeelEvent x z a) :
    ∃ p, p ∈ activeEdgeTrace a.after ∧ p ∈ exposedOperation x z a := by
  have h' := h
  obtain ⟨hz, hZ, hs, -, hm⟩ := h
  have meet : ∀ {u}, Meet (ST1.representative x.1.1) u a.after.frame.active → (∀ b : TutteSide (ST1.representative x.1.1),
      sideNumber b = u → tutteSideTrace _ b ⊆ activeEdgeTrace z) →
      ∃ p, p ∈ activeEdgeTrace a.after ∧ p ∈ exposedOperation x z a := by
    rintro u ⟨p, ⟨b, hb, h1⟩, c, hc, h2⟩ hu
    exact ⟨p, active_of hZ hc h2, active_exposed (hu b hb h1)⟩
  rcases a with ⟨step, inst, C, Z⟩
  dsimp only at hZ hs hm meet ⊢
  cases step with
  | bridge s j =>
    cases inst with
    | face => cases hm
    | bridge s' j' p =>
      obtain ⟨-, -, -, -, d, hd, hp⟩ := hm
      have hu : ∀ b : TutteSide (ST1.representative x.1.1),
          sideNumber b = p → tutteSideTrace _ b ⊆ activeEdgeTrace z := by
        intro b hb
        obtain rfl := P656.sideNumber_injective (hb.trans hp.symm)
        obtain ⟨d', hd', h1⟩ := active_dart hz
        have h2 := hz.1 (P656.sideNumber_injective (hd.trans h1.symm))
        subst h2
        obtain ⟨q, hq⟩ := P872.uncrossed hx hd'.uncrossed
        rw [hx.1, hq, P872.base_flip, ← hq]
        exact P872.active_trace hd
      rcases bridge_split hs with ⟨A, B, h1⟩ | ⟨A, B, h1⟩
      · exact meet (slots_meet hz hx hv h1) hu
      · exact meet (slots_meet hz hx hv h1).symm hu
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree xs o =>
      obtain ⟨-, -, -, hr, -⟩ := hm
      rcases face_split hs with h1 | ⟨A, B, h1⟩ | ⟨A, B, h1⟩
      · obtain ⟨h2, h3⟩ := hr _ h1
        obtain ⟨d, -, hd⟩ := active_dart hZ
        exact ⟨_, P872.active_trace hd (P506.sideOrigin_mem_trace _ _),
          step_enter hx h' h3 h2 _ hd (P506.sideOrigin_mem_trace _ _)⟩
      · exact meet (slots_meet hz hx hv h1) fun b hb => active_of hz hb
      · exact meet (slots_meet hz hx hv h1).symm fun b hb => active_of hz hb

end CriticalFK.P1376
#print axioms CriticalFK.P1376.touch

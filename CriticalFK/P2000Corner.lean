import CriticalFK.P490Face
import CriticalFK.P1286Turns
import CriticalFK.P490Bridge
import CriticalFK.P84Words

/-! P2000: a function on the darts of a piece which is constant at each vertex extends to the whole disk, for the three pieces
of a peeling step (inside of a ring, survivor of a ring, side of a bridge). So a step never glues two corners of a piece. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P2000
open I01 S03 S08 S48 P490

section face
variable {k q : ℕ} {D : Disk k} {E : Disk q} {w : List Bool} {β : Type}

theorem prev_cases {m : ℕ} (i : Fin m) : (cyclicPrev i).val + 1 = i.val ∨ i.val = 0 ∧ (cyclicPrev i).val + 1 = m := by
  have h := P160.next_cases (cyclicPrev i)
  rw [P84.next_prev] at h
  tauto

/-- The inside of a ring: values f there, the empty value on the survivor and at the outer ends of the ring. -/
theorem inner_extend (H : RW D E w) (f : DiskDart D → β) (hf : Turn ⟨k,D⟩ f) : ∃ g : FaceDart D E w.length → Option β,
    (∀ x, g (faceNext D E w (faceFlip D E x)) = g x) ∧ (∀ a, g (.inl (.inl (.inl a))) = some (f a)) ∧
      (∀ a, g (.inl (.inl (.inr a))) = none) ∧ ∀ b, g (.inl (.inr b)) = none := by
  let g : FaceDart D E w.length → Option β := fun x => match x with
    | .inl (.inl (.inl a)) => some (f a)
    | .inr (i,false) => (boundaryDart D (k - ct w false i.val + 1)).map f
    | _ => none
  have hk (i : ℕ) (hi : i ≤ w.length) : ct w false i ≤ k := H.inner ▸ ct_mono w false hi
  refine ⟨g, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  rintro (((a | a) | (_ | _)) | ⟨i, (_ | _)⟩)
  · change g (faceNext D E w (.inl (.inl (.inl (diskFlip D a))))) = some (f a)
    by_cases h : ∃ i, faceBase D E w i = some (.inl (.inl (.inl (diskFlip D a))))
    · obtain ⟨i, h1, h2⟩ := next_base h
      rw [h2]
      rcases base_cases i _ h1 with ⟨-, -, h⟩ | ⟨-, -, _, -, h⟩ | ⟨h3, -⟩
      · cases h
      · cases h
      rw [h3]
      rw [ring_base_false h3] at h1
      obtain ⟨b, hb, h4⟩ := Option.map_eq_some_iff.1 h1
      obtain rfl : b = diskFlip D a := by simpa using h4
      have h5 := bd_next D hb
      change (boundaryDart D _).map f = _
      rw [P160.boundary_mod] at hb
      rw [bd_next D hb, Option.map_some, hf a]
    · rw [next_nobase h]
      change some (f _) = _
      rw [hf a]
  · change g (faceNext D E w (.inl (.inl (.inr (diskFlip E a))))) = none
    rcases H.next_outer (diskFlip E a) with ⟨i, -, -, -, h⟩ | ⟨-, h⟩ <;> rw [h]
    split_ifs <;> rfl
  · change g (faceNext D E w (.inl (.inr true))) = none
    obtain ⟨i, -, -, h⟩ := H.next_flipRoot
    rw [h]
  · change g (faceNext D E w (.inl (.inr false))) = none
    obtain ⟨a, -, h⟩ := H.next_root
    rw [h]
  · change g (faceNext D E w (.inr (cyclicPrev i,true))) = (boundaryDart D (k - ct w false i.val + 1)).map f
    have hs := ct_succ false (cyclicPrev i)
    have hl : ct w false ((cyclicPrev i).val + 1) ≤ k := hk _ (cyclicPrev i).isLt
    have hi := hk _ i.isLt.le
    have e1 : boundaryDart D (k - ct w false ((cyclicPrev i).val + 1) + 1) = boundaryDart D (k - ct w false i.val + 1) := by
      rcases prev_cases i with h | ⟨h, h'⟩
      · rw [h]
      · rw [h, h', H.inner, ct_zero, Nat.sub_self, Nat.sub_zero, Nat.zero_add, Nat.add_comm k 1, P160.boundary_period]
    rw [next_ring, ← e1]
    cases hw : w[cyclicPrev i] with
    | true => rw [hw] at hs; simp only [ite_true]; change (boundaryDart D _).map f = _; rw [hs]; rfl
    | false =>
      rw [hw] at hs
      simp only [ite_true] at hs
      have hk0 : 0 < k := by omega
      obtain ⟨b, hb⟩ := bd_exists D hk0 (k - ct w false (cyclicPrev i).val)
      rw [ite_eq_right (by simp), ring_base_false hw, P160.boundary_mod, hb]
      change some (f b) = _
      rw [show k - ct w false ((cyclicPrev i).val + 1) + 1 = k - ct w false (cyclicPrev i).val by omega, hb]; rfl
  · change g (faceNext D E w (.inr (cyclicNext i,false))) = none
    rcases H.turn_link i with ⟨-, h⟩ | ⟨_, -, h⟩ | ⟨_, -, _, -, h⟩ <;> rw [h]

/-- The survivor of a ring: values f there, the empty value inside and at the inner ends of the ring. -/
theorem outer_extend (H : RW D E w) (f : DiskDart E → β) (hf : Turn ⟨q,E⟩ f) : ∃ g : FaceDart D E w.length → Option β,
    (∀ x, g (faceNext D E w (faceFlip D E x)) = g x) ∧ (∀ a, g (.inl (.inl (.inr a))) = some (f a)) ∧
      (∀ a, g (.inl (.inl (.inl a))) = none) ∧ ∀ i, g (.inr (i,false)) = none := by
  let v (m : ℕ) : Option β := (boundaryDart E m).map f
  let g : FaceDart D E w.length → Option β := fun x => match x with
    | .inl (.inl (.inr a)) => some (f a)
    | .inl (.inr false) => v 0
    | .inl (.inr true) => v (ct w true w.length - 1)
    | .inr (i,true) => v (ct w true (i.val+1) - 1)
    | _ => none
  have hv {m a} (h : boundaryDart E m = some a) : v m = some (f a) := by simp [v, h]
  have hq : 0 < q := (H.ct_pos H.pos).trans_le H.outer
  refine ⟨g, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  rintro (((a | a) | (_ | _)) | ⟨i, (_ | _)⟩)
  · change g (faceNext D E w (.inl (.inl (.inl (diskFlip D a))))) = none
    by_cases h : ∃ i, faceBase D E w i = some (.inl (.inl (.inl (diskFlip D a))))
    · obtain ⟨i, h1, h2⟩ := next_base h
      rcases base_cases i _ h1 with ⟨-, -, h⟩ | ⟨-, -, _, -, h⟩ | ⟨h3, -⟩
      · cases h
      · cases h
      rw [h2, h3]
    · rw [next_nobase h]
  · change g (faceNext D E w (.inl (.inl (.inr (diskFlip E a))))) = some (f a)
    rw [← hf a]
    rcases H.next_outer (diskFlip E a) with ⟨i, h1, h2, h3, h⟩ | ⟨-, h⟩ <;> rw [h]
    · change v _ = _
      have := ct_succ true i
      rw [h1] at this
      simp only [ite_true] at this
      rw [show ct w true (i.val+1) - 1 = ct w true i.val - 1 + 1 by omega, hv (bd_next E h3)]
    · split_ifs with h4
      · change v 0 = _
        have h5 := bd_next E h4
        rw [show q - 1 + 1 = 0 + q by omega, P160.boundary_period] at h5
        exact hv h5
      · rfl
  · change g (faceNext D E w (.inl (.inr true))) = v 0
    obtain ⟨i, h1, h2, h⟩ := H.next_flipRoot
    rw [h]
    change v _ = _
    rw [ct_succ, h1, h2]; rfl
  · change g (faceNext D E w (.inl (.inr false))) = v _
    obtain ⟨a, h1, h⟩ := H.next_root
    rw [h, hv h1]
  · change g (faceNext D E w (.inr (cyclicPrev i,true))) = none
    rw [next_ring]
    cases hw : w[cyclicPrev i] with
    | true => rfl
    | false =>
      rw [ite_eq_right (by simp)]
      cases h0 : faceBase D E w (cyclicPrev i) with
      | none =>
        exfalso
        rw [ring_base_false hw] at h0
        have := ct_lt hw
        rw [H.inner] at this
        obtain ⟨b, hb⟩ := bd_exists D (by omega : 0 < k) ((k - ct w false (cyclicPrev i).val) % k)
        rw [hb] at h0; cases h0
      | some y =>
        rcases base_cases _ y h0 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, b, -, rfl⟩
        · rw [hw] at h; cases h
        · rw [hw] at h; cases h
        · rfl
  · change g (faceNext D E w (.inr (cyclicNext i,false))) = v _
    rcases H.turn_link i with ⟨h1, h⟩ | ⟨hl, h1, h⟩ | ⟨_, -, a, ha, h⟩ <;> rw [h]
    · rw [h1]
    · change v (ct w true (i.val+1+1) - 1) = _
      have := ct_succ true (⟨i.val+1,hl⟩ : Fin w.length)
      have h1 : w[(⟨i.val + 1, hl⟩ : Fin w.length)] = false := h1
      rw [h1] at this
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at this
      rw [this]
    · rw [hv ha]
end face

section bridge
variable {p q : ℕ} {A : Disk p} {B : Disk q} {β : Type}

theorem left_extend (f : DiskDart A → β) (hf : Turn ⟨p,A⟩ f) : ∃ g : BridgeDart A B → Option β,
    (∀ x, g (bridgeNext A B (bridgeFlip A B x)) = g x) ∧ (∀ a, g (.inl (.inl a)) = some (f a)) ∧
      (∀ a, g (.inl (.inr a)) = none) ∧ g (.inr false) = none := by
  let g : BridgeDart A B → Option β := fun x => match x with
    | .inl (.inl a) => some (f a)
    | .inr true => (boundaryDart A 0).map f
    | _ => none
  refine ⟨g, ?_, fun _ => rfl, fun _ => rfl, rfl⟩
  rintro ((a | a) | (_ | _))
  · change g (bridgeNext A B (.inl (.inl (diskFlip A a)))) = some (f a)
    rw [next_left, ← hf a]
    split_ifs with h4
    · have h5 := bd_next A h4
      have := pos_of_dart a
      rw [show p - 1 + 1 = 0 + p by omega, P160.boundary_period] at h5
      change (boundaryDart A 0).map f = _
      rw [h5]; rfl
    · rfl
  · change g (bridgeNext A B (.inl (.inr (diskFlip B a)))) = none
    rw [next_right]; split_ifs <;> rfl
  · change g (bridgeNext A B (.inr true)) = none
    cases h : boundaryDart B 0 with
    | none => simp only [bridgeNext, h, Option.map_none, Option.getD_none]; rfl
    | some b => rw [next_true h]
  · change g (bridgeNext A B (.inr false)) = (boundaryDart A 0).map f
    cases h : boundaryDart A 0 with
    | none => rw [next_false_none h]; change (boundaryDart A 0).map f = _; rw [h]
    | some b => rw [next_false h]; rfl

theorem right_extend (f : DiskDart B → β) (hf : Turn ⟨q,B⟩ f) : ∃ g : BridgeDart A B → Option β,
    (∀ x, g (bridgeNext A B (bridgeFlip A B x)) = g x) ∧ (∀ a, g (.inl (.inr a)) = some (f a)) ∧
      (∀ a, g (.inl (.inl a)) = none) ∧ g (.inr true) = none := by
  let g : BridgeDart A B → Option β := fun x => match x with
    | .inl (.inr a) => some (f a)
    | .inr false => (boundaryDart B 0).map f
    | _ => none
  refine ⟨g, ?_, fun _ => rfl, fun _ => rfl, rfl⟩
  rintro ((a | a) | (_ | _))
  · change g (bridgeNext A B (.inl (.inl (diskFlip A a)))) = none
    rw [next_left]; split_ifs <;> rfl
  · change g (bridgeNext A B (.inl (.inr (diskFlip B a)))) = some (f a)
    rw [next_right, ← hf a]
    split_ifs with h4
    · have h5 := bd_next B h4
      have := pos_of_dart a
      rw [show q - 1 + 1 = 0 + q by omega, P160.boundary_period] at h5
      change (boundaryDart B 0).map f = _
      rw [h5]; rfl
    · rfl
  · change g (bridgeNext A B (.inr true)) = (boundaryDart B 0).map f
    cases h : boundaryDart B 0 with
    | none => simp only [bridgeNext, h, Option.map_none, Option.getD_none]; change (boundaryDart B 0).map f = _; rw [h]; rfl
    | some b => rw [next_true h]; rfl
  · change g (bridgeNext A B (.inr false)) = none
    cases h : boundaryDart A 0 with
    | none => rw [next_false_none h]
    | some b => rw [next_false h]
end bridge

end CriticalFK.P2000

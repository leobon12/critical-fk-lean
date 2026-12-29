import CriticalFK.P491RDisk

/-! P491: a bridge at the root. The two sides are pieces, and vertices are kept (pattern of `P487Bridge`). -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491.R
open S03 Function I01 S08 S48

variable {p q : ℕ} {A : Disk p} {B : Disk q}

theorem next_false {a : DiskDart A} (h : boundaryDart A 0 = some a) :
    bridgeNext A B (.inr false) = .inl (.inl a) := by simp [bridgeNext, h]
theorem next_true {a : DiskDart B} (h : boundaryDart B 0 = some a) :
    bridgeNext A B (.inr true) = .inl (.inr a) := by simp [bridgeNext, h]
theorem next_false_none (h : boundaryDart A 0 = none) :
    bridgeNext A B (.inr false) = .inr true := by simp [bridgeNext, h]
theorem next_left (a : DiskDart A) : bridgeNext A B (.inl (.inl a)) =
    if boundaryDart A (p-1) = some a then .inr true else .inl (.inl (diskNext A a)) := rfl
theorem next_right (a : DiskDart B) : bridgeNext A B (.inl (.inr a)) =
    if boundaryDart B (q-1) = some a then .inr false else .inl (.inr (diskNext B a)) := rfl

theorem iter_left {i : ℕ} (hi : i < p) : ∀ {a}, boundaryDart A i = some a →
    (bridgeNext A B)^[i+1] (.inr false) = .inl (.inl a) := by
  induction i with
  | zero => intro a h; exact next_false h
  | succ i ih =>
    intro a h
    obtain ⟨a', h'⟩ := bd_exists A (by omega) i
    rw [iterate_succ_apply', ih (by omega) h', next_left, ite_eq_right]
    · rw [bd_next A h'] at h; cases h; rfl
    · intro h2
      have := bd_inj A (by omega) (by omega) (h2.trans h'.symm)
      omega

theorem iter_mid : (bridgeNext A B)^[p+1] (.inr false) = .inr true := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine next_false_none ?_
    cases A with
    | inl u => rfl
    | inr T => exact absurd T.2.property.1 (by omega)
  · obtain ⟨a, h⟩ := bd_exists A hp (p-1)
    have h1 := iter_left (B := B) (by omega) h
    rw [show p - 1 + 1 = p by omega] at h1
    rw [iterate_succ_apply', h1, next_left, ite_eq_left h]

theorem iter_right {i : ℕ} (hi : i < q) : ∀ {a}, boundaryDart B i = some a →
    (bridgeNext A B)^[p+2+i] (.inr false) = .inl (.inr a) := by
  induction i with
  | zero =>
    intro a h
    rw [show p + 2 + 0 = (p + 1) + 1 by omega, iterate_succ_apply', iter_mid]; exact next_true h
  | succ i ih =>
    intro a h
    obtain ⟨a', h'⟩ := bd_exists B (by omega) i
    rw [show p + 2 + (i+1) = (p + 2 + i) + 1 by omega, iterate_succ_apply', ih (by omega) h',
      next_right, ite_eq_right]
    · rw [bd_next B h'] at h; cases h; rfl
    · intro h2
      have := bd_inj B (by omega) (by omega) (h2.trans h'.symm)
      omega

section
variable {T : Filling} {e : BridgeDart A B ≃ DiskDart T.2}

abbrev BJoin (A : Disk p) (B : Disk q) (T : Filling) (e : BridgeDart A B ≃ DiskDart T.2) : Prop :=
  IsJoin T (bridgeFlip A B) (bridgeNext A B) (bridgeCrossed A B) (.inr false) e

/-- The boundary darts of the join. -/
theorem bridge_slots (h : BJoin A B T e) (hT : p + q + 2 = T.1) {x : BridgeDart A B} (hx : Slot T.2 (e x)) :
    (∃ b, x = .inr b) ∨ (∃ a, x = .inl (.inl a) ∧ Slot A a) ∨ ∃ a, x = .inl (.inr a) ∧ Slot B a := by
  obtain ⟨m, hm, h1⟩ := hx.lt
  rw [h.2.2.2 m hm] at h1
  have h2 := e.injective (Option.some.inj h1)
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · exact .inl ⟨_, h2.symm⟩
  rcases Nat.lt_or_ge m (p + 1) with h3 | h3
  · obtain ⟨a, ha⟩ := bd_exists A (by omega) (m - 1)
    have := iter_left (B := B) (by omega) ha
    rw [show m - 1 + 1 = m by omega, h2] at this
    exact .inr (.inl ⟨a, this, _, ha⟩)
  rcases Nat.lt_or_ge m (p + 2) with h4 | h4
  · obtain rfl : m = p + 1 := by omega
    exact .inl ⟨_, h2.symm.trans iter_mid⟩
  · obtain ⟨a, ha⟩ := bd_exists B (by omega) (m - (p + 2))
    have := iter_right (A := A) (by omega) ha
    rw [show p + 2 + (m - (p + 2)) = m by omega, h2] at this
    exact .inr (.inr ⟨a, this, _, ha⟩)

theorem bridge_sub_left (h : BJoin A B T e) (hT : p + q + 2 = T.1) : Sub T ⟨⟨p, A⟩, fun a => e (.inl (.inl a))⟩ where
  inj _ _ h1 := Sum.inl.inj (Sum.inl.inj (e.injective h1))
  flip a := h.1 (.inl (.inl a))
  cross a := h.2.2.1 (.inl (.inl a))
  next a ha := by
    refine ⟨?_, fun h1 => ?_⟩
    · rw [← h.2.1, next_left, ite_eq_right fun h1 => ha ⟨_, h1⟩]
    · rcases bridge_slots h hT h1 with ⟨b, h2⟩ | ⟨b, h2, h3⟩ | ⟨b, h2, -⟩
      · cases h2
      · cases h2; exact ha h3
      · cases h2

theorem bridge_sub_right (h : BJoin A B T e) (hT : p + q + 2 = T.1) : Sub T ⟨⟨q, B⟩, fun a => e (.inl (.inr a))⟩ where
  inj _ _ h1 := Sum.inr.inj (Sum.inl.inj (e.injective h1))
  flip a := h.1 (.inl (.inr a))
  cross a := h.2.2.1 (.inl (.inr a))
  next a ha := by
    refine ⟨?_, fun h1 => ?_⟩
    · rw [← h.2.1, next_right, ite_eq_right fun h1 => ha ⟨_, h1⟩]
    · rcases bridge_slots h hT h1 with ⟨b, h2⟩ | ⟨b, h2, -⟩ | ⟨b, h2, h3⟩
      · cases h2
      · cases h2
      · cases h2; exact ha h3

theorem bridge_slot_left (h : BJoin A B T e) (hT : p + q + 2 = T.1) {a : DiskDart A} (ha : Slot A a) :
    Slot T.2 (e (.inl (.inl a))) := by
  obtain ⟨m, hm, ha⟩ := ha.lt
  exact ⟨m + 1, by rw [h.2.2.2 _ (by omega), iter_left hm ha]⟩

theorem bridge_slot_right (h : BJoin A B T e) (hT : p + q + 2 = T.1) {a : DiskDart B} (ha : Slot B a) :
    Slot T.2 (e (.inl (.inr a))) := by
  obtain ⟨m, hm, ha⟩ := ha.lt
  exact ⟨p + 2 + m, by rw [h.2.2.2 _ (by omega), iter_right hm ha]⟩

variable {β : Type*} {s : DiskDart T.2 → β}

theorem join_turn {α : Type} {flip next : α → α} {crossed : α → Prop} {root : α} {e : α ≃ DiskDart T.2}
    (h : IsJoin T flip next crossed root e) (hs : Turn T s) (x : α) : s (e (next (flip x))) = s (e x) := by
  rw [h.2.1, h.1, hs]

theorem bridge_turn_left (h : BJoin A B T e) (hs : Turn T s) : Turn ⟨p, A⟩ (fun a => s (e (.inl (.inl a)))) := by
  intro a
  change s (e (.inl (.inl (diskNext A (diskFlip A a))))) = s (e (.inl (.inl a)))
  rw [← join_turn h hs (.inl (.inl a))]
  change _ = s (e (bridgeNext A B (.inl (.inl (diskFlip A a)))))
  rw [next_left]
  split_ifs with h1
  · have h2 := bd_next A h1
    have hp : 0 < p := pos_of_dart (D := A) a
    rw [show p - 1 + 1 = 0 + p by omega, P160.boundary_period] at h2
    rw [← join_turn h hs (.inr true)]
    change _ = s (e (bridgeNext A B (.inr false)))
    rw [next_false h2]
  · rfl

theorem bridge_root_right (h : BJoin A B T e) (hs : Turn T s) {a : DiskDart B} (ha : boundaryDart B 0 = some a) :
    s (e (.inl (.inr a))) = s (e (.inr false)) := by
  rw [← join_turn h hs (.inr false)]
  change _ = s (e (bridgeNext A B (.inr true)))
  rw [next_true ha]

theorem bridge_turn_right (h : BJoin A B T e) (hs : Turn T s) : Turn ⟨q, B⟩ (fun a => s (e (.inl (.inr a)))) := by
  intro a
  change s (e (.inl (.inr (diskNext B (diskFlip B a))))) = s (e (.inl (.inr a)))
  rw [← join_turn h hs (.inl (.inr a))]
  change _ = s (e (bridgeNext A B (.inl (.inr (diskFlip B a)))))
  rw [next_right]
  split_ifs with h1
  · have h2 := bd_next B h1
    have hp : 0 < q := pos_of_dart (D := B) a
    rw [show q - 1 + 1 = 0 + q by omega, P160.boundary_period] at h2
    exact bridge_root_right h hs h2
  · rfl

/-- Slots of the two sides as slots of the whole. -/
theorem bridge_at_left (h : BJoin A B T e) (hT : p + q + 2 = T.1) {m : ℕ} {x : β} (hm : m < p)
    (hx : At T s (m + 1) x) : At ⟨p, A⟩ (fun a => s (e (.inl (.inl a)))) m x := by
  obtain ⟨a, ha⟩ := bd_exists A (by omega) m
  obtain ⟨b, hb, rfl⟩ := hx
  rw [h.2.2.2 _ (by omega), iter_left hm ha] at hb
  exact ⟨a, ha, congrArg s (Option.some.inj hb)⟩

theorem bridge_at_right (h : BJoin A B T e) (hT : p + q + 2 = T.1) {m : ℕ} {x : β} (hm : m < q)
    (hx : At T s (p + 2 + m) x) : At ⟨q, B⟩ (fun a => s (e (.inl (.inr a)))) m x := by
  obtain ⟨a, ha⟩ := bd_exists B (by omega) m
  obtain ⟨b, hb, rfl⟩ := hx
  rw [h.2.2.2 _ (by omega), iter_right hm ha] at hb
  exact ⟨a, ha, congrArg s (Option.some.inj hb)⟩

theorem bridge_at_root (h : BJoin A B T e) (hT : p + q + 2 = T.1) (hs : Turn T s) {x : β} (hq : 0 < q)
    (hx : At T s 0 x) : At ⟨q, B⟩ (fun a => s (e (.inl (.inr a)))) 0 x := by
  obtain ⟨a, ha⟩ := bd_exists B hq 0
  obtain ⟨b, hb, rfl⟩ := hx
  rw [h.2.2.2 _ (by omega)] at hb
  exact ⟨a, ha, (bridge_root_right h hs ha).trans (congrArg s (Option.some.inj hb))⟩
end
end CriticalFK.P491.R

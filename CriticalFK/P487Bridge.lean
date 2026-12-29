import CriticalFK.P487Disk
import CriticalFK.P160Vertices

/-! The vertices of a map with a bridge at the root: those of the two sides, unchanged. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P487
open S03 Function I01 S08 P160

theorem bv_mod {p : ℕ} (D : Disk p) {i j : ℕ} (h : i % p = j % p) :
    boundaryVertex D i = boundaryVertex D j := by
  rw [← bd_equal, P182.boundaryEqual_mod, h, bd_equal]

section
variable {p q : ℕ} (A : Disk p) (B : Disk q)

def bLabel : BridgeDart A B → FillingVertex ⟨p, A⟩ ⊕ FillingVertex ⟨q, B⟩
  | .inl (.inl a) => .inl (diskVertex A a)
  | .inl (.inr a) => .inr (diskVertex B a)
  | .inr true => .inl (boundaryVertex A 0)
  | .inr false => .inr (boundaryVertex B 0)

variable {A B}

theorem next_false {a : DiskDart A} (h : boundaryDart A 0 = some a) :
    bridgeNext A B (.inr false) = .inl (.inl a) := by simp [bridgeNext, h]
theorem next_true {a : DiskDart B} (h : boundaryDart B 0 = some a) :
    bridgeNext A B (.inr true) = .inl (.inr a) := by simp [bridgeNext, h]
theorem next_false_none (h : boundaryDart A 0 = none) :
    bridgeNext A B (.inr false) = .inr true := by simp [bridgeNext, h]
theorem next_true_none (h : boundaryDart B 0 = none) :
    bridgeNext A B (.inr true) = .inr false := by simp [bridgeNext, h]
theorem next_left (a : DiskDart A) : bridgeNext A B (.inl (.inl a)) =
    if boundaryDart A (p-1) = some a then .inr true else .inl (.inl (diskNext A a)) := rfl
theorem next_right (a : DiskDart B) : bridgeNext A B (.inl (.inr a)) =
    if boundaryDart B (q-1) = some a then .inr false else .inl (.inr (diskNext B a)) := rfl

theorem pos_of_bd {p : ℕ} {D : Disk p} {i : ℕ} {a : DiskDart D} (_ : boundaryDart D i = some a) :
    0 < p := by
  cases D with
  | inl u => exact a.elim0
  | inr T => exact T.2.property.1

/-- After the last boundary dart comes the first one. -/
theorem bd_last {p : ℕ} {D : Disk p} {a : DiskDart D} (h : boundaryDart D (p-1) = some a) :
    boundaryDart D 0 = some (diskNext D a) := by
  have hp := pos_of_bd h
  have h1 := bd_next D h
  rw [show p - 1 + 1 = 0 + p by omega, boundary_period] at h1
  exact h1

theorem bLabel_turn (x : BridgeDart A B) :
    bLabel A B (bridgeNext A B (bridgeFlip A B x)) = bLabel A B x := by
  rcases x with (a | a) | (_ | _)
  · change bLabel A B (bridgeNext A B (.inl (.inl (diskFlip A a)))) = _
    rw [next_left]
    split_ifs with h
    · change Sum.inl _ = Sum.inl _
      rw [← bd_vertex A (bd_last h), vertex_step]
    · exact congrArg Sum.inl (vertex_step A a)
  · change bLabel A B (bridgeNext A B (.inl (.inr (diskFlip B a)))) = _
    rw [next_right]
    split_ifs with h
    · change Sum.inr _ = Sum.inr _
      rw [← bd_vertex B (bd_last h), vertex_step]
    · exact congrArg Sum.inr (vertex_step B a)
  · change bLabel A B (bridgeNext A B (.inr true)) = _
    cases h : boundaryDart B 0 with
    | none => rw [next_true_none h]
    | some a => rw [next_true h]; exact congrArg Sum.inr (bd_vertex B h)
  · change bLabel A B (bridgeNext A B (.inr false)) = _
    cases h : boundaryDart A 0 with
    | none => rw [next_false_none h]
    | some a => rw [next_false h]; exact congrArg Sum.inl (bd_vertex A h)

theorem bridge_left_inv {β : Type} (s : BridgeDart A B → β)
    (hs : ∀ x, s (bridgeNext A B (bridgeFlip A B x)) = s x) :
    (∀ a, s (.inl (.inl (diskNext A (diskFlip A a)))) = s (.inl (.inl a))) ∧
    (∀ a, boundaryDart A 0 = some a → s (.inl (.inl a)) = s (.inr true)) := by
  have h2 : ∀ a, boundaryDart A 0 = some a → s (.inl (.inl a)) = s (.inr true) := fun a h => by
    rw [← hs (.inr true)]
    change _ = s (bridgeNext A B (.inr false))
    rw [next_false h]
  refine ⟨fun a => ?_, h2⟩
  rw [← hs (.inl (.inl a))]
  change _ = s (bridgeNext A B (.inl (.inl (diskFlip A a))))
  rw [next_left]
  split_ifs with h
  · exact h2 _ (bd_last h)
  · rfl

theorem bridge_right_inv {β : Type} (s : BridgeDart A B → β)
    (hs : ∀ x, s (bridgeNext A B (bridgeFlip A B x)) = s x) :
    (∀ a, s (.inl (.inr (diskNext B (diskFlip B a)))) = s (.inl (.inr a))) ∧
    (∀ a, boundaryDart B 0 = some a → s (.inl (.inr a)) = s (.inr false)) := by
  have h2 : ∀ a, boundaryDart B 0 = some a → s (.inl (.inr a)) = s (.inr false) := fun a h => by
    rw [← hs (.inr false)]
    change _ = s (bridgeNext A B (.inr true))
    rw [next_true h]
  refine ⟨fun a => ?_, h2⟩
  rw [← hs (.inl (.inr a))]
  change _ = s (bridgeNext A B (.inl (.inr (diskFlip B a))))
  rw [next_right]
  split_ifs with h
  · exact h2 _ (bd_last h)
  · rfl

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
end

section
variable {T : Filling} {α : Type} {flip next : α → α} {crossed : α → Prop} {root : α}
  {e : α ≃ DiskDart T.2}

theorem join_turn (h : S48.IsJoin T flip next crossed root e) (x : α) :
    diskVertex T.2 (e (next (flip x))) = diskVertex T.2 (e x) := by
  rw [h.2.1, h.1, vertex_step]

/-- A label which is constant along the turns is a function of the vertex. -/
theorem join_label (h : S48.IsJoin T flip next crossed root e) {β : Type} (v : α → β)
    (hv : ∀ x, v (next (flip x)) = v x) {x y : α}
    (hxy : diskVertex T.2 (e x) = diskVertex T.2 (e y)) : v x = v y := by
  have := vertex_factor T.2 (fun a => v (e.symm a)) (fun a => by
    obtain ⟨x, rfl⟩ := e.surjective a
    rw [← h.1, ← h.2.1, e.symm_apply_apply, e.symm_apply_apply, hv]) hxy
  simpa only [e.symm_apply_apply] using this

theorem join_slot (h : S48.IsJoin T flip next crossed root e) {i : ℕ} (hi : i < T.1) :
    boundaryVertex T.2 i = diskVertex T.2 (e (next^[i] root)) := (bd_vertex T.2 (h.2.2.2 i hi)).symm
end

theorem point_vertex {p : ℕ} (hp : p = 0) (D : Disk p) (x y : FillingVertex ⟨p, D⟩) : x = y :=
  vertex_zero hp D x y

theorem bridge_join {p q : ℕ} (A : Disk p) (B : Disk q) (T : Filling) (hT : T.1 = p + q + 2)
    (e : BridgeDart A B ≃ DiskDart T.2)
    (h : S48.IsJoin T (bridgeFlip A B) (bridgeNext A B) (bridgeCrossed A B) (.inr false) e) :
    ∃ (jA : FillingVertex ⟨p, A⟩ → FillingVertex T) (jB : FillingVertex ⟨q, B⟩ → FillingVertex T),
      Injective jA ∧ Injective jB ∧ (∀ x y, jA x ≠ jB y) ∧
      (∀ a, jA (diskVertex A a) = diskVertex T.2 (e (.inl (.inl a)))) ∧
      (∀ a, jB (diskVertex B a) = diskVertex T.2 (e (.inl (.inr a)))) ∧
      (∀ i ≤ p, boundaryVertex T.2 (i + 1) = jA (boundaryVertex A i)) ∧
      ∀ i ≤ q, boundaryVertex T.2 (p + 2 + i) = jB (boundaryVertex B i) := by
  let s : BridgeDart A B → FillingVertex T := fun x => diskVertex T.2 (e x)
  have hs : ∀ x, s (bridgeNext A B (bridgeFlip A B x)) = s x := join_turn h
  obtain ⟨l1, l2⟩ := bridge_left_inv s hs
  obtain ⟨r1, r2⟩ := bridge_right_inv s hs
  obtain ⟨jA, a1, a2, a3⟩ := disk_lift A (fun a => s (.inl (.inl a))) (s (.inr true)) l1
  obtain ⟨jB, b1, b2, b3⟩ := disk_lift B (fun a => s (.inl (.inr a))) (s (.inr false)) r1
  have key : ∀ {x y}, s x = s y → bLabel A B x = bLabel A B y := join_label h _ bLabel_turn
  have hA : ∀ v, ∃ x, jA v = s x ∧ bLabel A B x = .inl v := by
    intro v
    rcases a3 v with h0 | ⟨a, rfl⟩
    · exact ⟨_, a2 h0 v, congrArg Sum.inl (point_vertex h0 A _ _)⟩
    · exact ⟨_, a1 a, rfl⟩
  have hB : ∀ v, ∃ x, jB v = s x ∧ bLabel A B x = .inr v := by
    intro v
    rcases b3 v with h0 | ⟨a, rfl⟩
    · exact ⟨_, b2 h0 v, congrArg Sum.inr (point_vertex h0 B _ _)⟩
    · exact ⟨_, b1 a, rfl⟩
  have hA0 : jA (boundaryVertex A 0) = s (.inr true) := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · exact a2 h0 _
    · obtain ⟨a, ha⟩ := bd_exists A h0 0
      rw [← bd_vertex A ha, a1]; exact l2 a ha
  have hB0 : jB (boundaryVertex B 0) = s (.inr false) := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · exact b2 h0 _
    · obtain ⟨a, ha⟩ := bd_exists B h0 0
      rw [← bd_vertex B ha, b1]; exact r2 a ha
  refine ⟨jA, jB, ?_, ?_, ?_, a1, b1, ?_, ?_⟩
  · intro v w hvw
    obtain ⟨x, hx, hx'⟩ := hA v
    obtain ⟨y, hy, hy'⟩ := hA w
    have := key (hx.symm.trans (hvw.trans hy))
    rw [hx', hy'] at this; exact Sum.inl.inj this
  · intro v w hvw
    obtain ⟨x, hx, hx'⟩ := hB v
    obtain ⟨y, hy, hy'⟩ := hB w
    have := key (hx.symm.trans (hvw.trans hy))
    rw [hx', hy'] at this; exact Sum.inr.inj this
  · intro v w hvw
    obtain ⟨x, hx, hx'⟩ := hA v
    obtain ⟨y, hy, hy'⟩ := hB w
    have := key (hx.symm.trans (hvw.trans hy))
    rw [hx', hy'] at this; cases this
  · intro i hi
    rw [join_slot h (by omega)]
    rcases Nat.lt_or_ge i p with h1 | h1
    · obtain ⟨a, ha⟩ := bd_exists A (by omega) i
      rw [iter_left h1 ha, ← bd_vertex A ha]; exact (a1 a).symm
    · obtain rfl : i = p := by omega
      rw [iter_mid, bv_mod A (show i % i = 0 % i by simp)]; exact hA0.symm
  · intro i hi
    rcases Nat.lt_or_ge i q with h1 | h1
    · obtain ⟨a, ha⟩ := bd_exists B (by omega) i
      rw [join_slot h (by omega), iter_right h1 ha, ← bd_vertex B ha]; exact (b1 a).symm
    · obtain rfl : i = q := by omega
      rw [bv_mod T.2 (show (p + 2 + i) % T.1 = 0 % T.1 by
        rw [hT, show p + 2 + i = p + i + 2 by omega]; simp), join_slot h (by omega),
        bv_mod B (show i % i = 0 % i by simp)]
      exact hB0.symm

#print axioms bridge_join
end CriticalFK.P487

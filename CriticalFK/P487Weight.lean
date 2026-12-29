import CriticalFK.P487Disk

/-! Volumes and loops of assembled disks; a disk is determined by its parts. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P487
open S03 Function I01 S08 S48

section join
variable {T T' : Filling} {α : Type} {flip next : α → α} {crossed : α → Prop} {root : α}
  {e : α ≃ DiskDart T.2} {e' : α ≃ DiskDart T'.2}

theorem join_iter (h : IsJoin T flip next crossed root e) (k : ℕ) (x : α) :
    e (next^[k] x) = (diskNext T.2)^[k] (e x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', h.2.1, ih]

theorem join_unique (h : IsJoin T flip next crossed root e)
    (h' : IsJoin T' flip next crossed root e') (hp : T.1 = T'.1) (h0 : 0 < T.1) : T = T' := by
  obtain ⟨p, D⟩ := T
  obtain ⟨p', D'⟩ := T'
  obtain rfl : p = p' := hp
  refine congrArg (Sigma.mk p) (rigid (e.symm.trans e') ?_ ?_ ?_ ?_)
  · intro a
    obtain ⟨x, rfl⟩ := e.surjective a
    rw [← h.1]; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; exact h'.1 x
  · intro a
    obtain ⟨x, rfl⟩ := e.surjective a
    rw [← h.2.1]; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; exact h'.2.1 x
  · intro a
    obtain ⟨x, rfl⟩ := e.surjective a
    rw [← h.2.2.1]; simp only [Equiv.trans_apply, Equiv.symm_apply_apply]; exact h'.2.2.1 x
  · have h1 := h.2.2.2 0 h0
    have h2 := h'.2.2.2 0 h0
    simp only at h1 h2
    rw [h1, h2]; simp

/-- Crossed darts of a part give loops of the whole. -/
theorem part_loops (h : IsJoin T flip next crossed root e) {p : ℕ} (D : Disk p)
    (j : DiskDart D → α) (hf : ∀ a, flip (j a) = j (diskFlip D a))
    (hn : ∀ a, diskCrossed D a → ∀ k, next^[k] (j a) = j ((diskNext D)^[k] a))
    (hc : ∀ a, diskCrossed D a → crossed (j a)) :
    ∃ g : Quot (loopRel D) → Quot (loopRel T.2), ∀ a (ha : diskCrossed D a),
      g (Quot.mk _ ⟨a, ha⟩) = Quot.mk _ ⟨e (j a), (h.2.2.1 _).1 (hc a ha)⟩ := by
  refine ⟨Quot.map (fun a => ⟨e (j a.1), (h.2.2.1 _).1 (hc a.1 a.2)⟩) ?_, fun a ha => rfl⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩ (⟨k, hk⟩ | hk)
  · refine .inl ⟨k, ?_⟩
    simp only at hk ⊢
    rw [← join_iter h, hn a ha, hk]
  · refine .inr ?_
    simp only at hk ⊢
    rw [← h.1, hf, hk]
end join

theorem bridge_iter_left {p q : ℕ} (A : Disk p) (B : Disk q) {a : DiskDart A}
    (ha : diskCrossed A a) (k : ℕ) :
    (bridgeNext A B)^[k] (.inl (.inl a)) = .inl (.inl ((diskNext A)^[k] a)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    exact ite_eq_right (crossed_iter A ha k _)

theorem bridge_iter_right {p q : ℕ} (A : Disk p) (B : Disk q) {a : DiskDart B}
    (ha : diskCrossed B a) (k : ℕ) :
    (bridgeNext A B)^[k] (.inl (.inr a)) = .inl (.inr ((diskNext B)^[k] a)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    exact ite_eq_right (crossed_iter B ha k _)

theorem bridge_weight {p q : ℕ} (A : Disk p) (B : Disk q) (T : Filling) (hT : p + q + 2 = T.1)
    (e : BridgeDart A B ≃ DiskDart T.2)
    (h : IsJoin T (bridgeFlip A B) (bridgeNext A B) (bridgeCrossed A B) (.inr false) e) :
    diskVolume T.2 = diskVolume A + diskVolume B ∧ diskLoops T.2 ≤ diskLoops A + diskLoops B := by
  constructor
  · have h1 := Nat.card_congr e
    rw [Nat.card_sum, Nat.card_sum, card_dart, card_dart, card_dart, Nat.card_eq_fintype_card,
      Fintype.card_bool] at h1
    omega
  · obtain ⟨g1, hg1⟩ := part_loops h A (fun a => .inl (.inl a)) (fun _ => rfl)
      (fun a ha => bridge_iter_left A B ha) (fun _ h => h)
    obtain ⟨g2, hg2⟩ := part_loops h B (fun a => .inl (.inr a)) (fun _ => rfl)
      (fun a ha => bridge_iter_right A B ha) (fun _ h => h)
    rw [card_loops, card_loops, card_loops, ← Nat.card_sum]
    refine Nat.card_le_card_of_surjective (Sum.elim g1 g2) fun x => ?_
    obtain ⟨⟨a, ha⟩, rfl⟩ := x.exists_rep
    obtain ⟨y, rfl⟩ := e.surjective a
    have hy := (h.2.2.1 y).2 ha
    rcases y with (y | y) | y
    · exact ⟨.inl (Quot.mk _ ⟨y, hy⟩), hg1 y hy⟩
    · exact ⟨.inr (Quot.mk _ ⟨y, hy⟩), hg2 y hy⟩
    · exact hy.elim

section face
variable {k q : ℕ} (D : Disk k) (E : Disk q) (w : List Bool)

theorem base_bd (i : Fin w.length) {x : FaceDart D E w.length} (h : faceBase D E w i = some x) :
    (∀ a, x = .inl (.inl (.inl a)) → ∃ r, boundaryDart D r = some a) ∧
    (∀ a, x = .inl (.inl (.inr a)) → ∃ r, boundaryDart E r = some a) := by
  unfold faceBase at h
  simp only at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h
    exact ⟨fun a h => (by cases h), fun a h => (by cases h)⟩
  · obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.1 h
    subst he
    exact ⟨fun b h => (by cases h), fun b h => (by cases h; exact ⟨_, ha⟩)⟩
  · obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.1 h
    subst he
    exact ⟨fun b h => (by cases h; exact ⟨_, ha⟩), fun b h => (by cases h)⟩

theorem face_iter_left {a : DiskDart D} (ha : diskCrossed D a) (m : ℕ) :
    (faceNext D E w)^[m] (.inl (.inl (.inl a))) = .inl (.inl (.inl ((diskNext D)^[m] a))) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    simp only [faceNext]
    refine dite_eq_right ?_
    rintro ⟨i, hi⟩
    obtain ⟨r, hr⟩ := (base_bd D E w i hi).1 _ rfl
    exact crossed_iter D ha m r hr

theorem face_iter_right {a : DiskDart E} (ha : diskCrossed E a) (m : ℕ) :
    (faceNext D E w)^[m] (.inl (.inl (.inr a))) = .inl (.inl (.inr ((diskNext E)^[m] a))) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    simp only [faceNext]
    refine (dite_eq_right ?_).trans (ite_eq_right (crossed_iter E ha m _))
    rintro ⟨i, hi⟩
    obtain ⟨r, hr⟩ := (base_bd D E w i hi).2 _ rfl
    exact crossed_iter E ha m r hr

theorem face_weight (T : Filling) (hT : T.1 + (w.filter id).length = q + 2)
    (hw : w.length = (w.filter id).length + k) (h0 : 0 < w.length)
    (e : FaceDart D E w.length ≃ DiskDart T.2)
    (h : IsJoin T (faceFlip D E) (faceNext D E w) (faceCrossed D E) (.inl (.inr false)) e) :
    diskVolume T.2 = diskVolume D + diskVolume E + w.length ∧
      diskLoops T.2 ≤ diskLoops D + diskLoops E + 1 := by
  constructor
  · have h1 := Nat.card_congr e
    rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_prod, card_dart, card_dart, card_dart,
      Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    omega
  · obtain ⟨g1, hg1⟩ := part_loops h D (fun a => .inl (.inl (.inl a))) (fun _ => rfl)
      (fun a ha => face_iter_left D E w ha) (fun _ h => h)
    obtain ⟨g2, hg2⟩ := part_loops h E (fun a => .inl (.inl (.inr a))) (fun _ => rfl)
      (fun a ha => face_iter_right D E w ha) (fun _ h => h)
    let R : Fin w.length → Bool → Quot (loopRel T.2) := fun i b =>
      Quot.mk _ ⟨e (.inr (i, b)), (h.2.2.1 _).1 trivial⟩
    have r1 : ∀ i, R i true = R i false := by
      intro i
      have h1 : faceNext D E w (.inr (i, w[i])) = .inr (i, !w[i]) := ite_eq_left rfl
      have h2 : R i w[i] = R i (!w[i]) := by
        refine Quot.sound (.inl ⟨1, ?_⟩)
        change diskNext T.2 (e _) = e _
        rw [← h.2.1, h1]
      cases h3 : w[i] with
      | true => rw [h3] at h2; exact h2
      | false => rw [h3] at h2; exact h2.symm
    have r2 : ∀ i, R i true = R (cyclicNext i) false := by
      intro i
      refine Quot.sound (.inr ?_)
      change diskFlip T.2 (e _) = e _
      rw [← h.1]; rfl
    have r3 : ∀ (m : ℕ) (hm : m < w.length) b, R ⟨m, hm⟩ b = R ⟨0, by omega⟩ true := by
      intro m
      induction m with
      | zero => intro hm b; cases b; exacts [(r1 _).symm, rfl]
      | succ m ih =>
        intro hm b
        have e1 : cyclicNext (⟨m, by omega⟩ : Fin w.length) = ⟨m + 1, hm⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hm)
        have e2 := (r2 ⟨m, by omega⟩).symm.trans (ih (by omega) true)
        rw [e1] at e2
        cases b
        · exact e2
        · exact (r1 _).trans e2
    rw [card_loops, card_loops, card_loops, ← Nat.card_sum, ← Nat.card_unique (α := Unit),
      ← Nat.card_sum]
    let g3 : Unit → Quot (loopRel T.2) := fun _ => R ⟨0, h0⟩ true
    refine Nat.card_le_card_of_surjective (Sum.elim (Sum.elim g1 g2) g3) fun x => ?_
    obtain ⟨⟨a, ha⟩, rfl⟩ := x.exists_rep
    obtain ⟨y, rfl⟩ := e.surjective a
    have hy := (h.2.2.1 y).2 ha
    rcases y with ((y | y) | y) | ⟨⟨m, hm⟩, y⟩
    · exact ⟨.inl (.inl (Quot.mk _ ⟨y, hy⟩)), hg1 y hy⟩
    · exact ⟨.inl (.inr (Quot.mk _ ⟨y, hy⟩)), hg2 y hy⟩
    · exact hy.elim
    · refine ⟨.inr (), ?_⟩
      change g3 () = R ⟨m, hm⟩ y
      exact (r3 m hm y).symm
end face

#print axioms face_weight
end CriticalFK.P487

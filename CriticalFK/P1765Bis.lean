import CriticalFK.P490Face
import CriticalFK.P490Bridge

/-! P1765: two rooted disks which agree outside of an exchanged part. `Bis F F' σ S S'`: σ relates the darts outside, S and S' are the
exchanged parts. If the bridge or the ring at the root misses S, the other disk has the same bridge or the same ring there. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1765
open S03 Function I01 S08 S48 P490

structure Bis (F F' : Filling) (σ : DiskDart F.2 → DiskDart F'.2 → Prop) (S : DiskDart F.2 → Prop) (S' : DiskDart F'.2 → Prop) : Prop where
  pos : 0 < F.1
  per : F'.1 = F.1
  one : ∀ a b a' b', σ a a' → σ b b' → (a = b ↔ a' = b')
  next : ∀ a a', σ a a' → σ (diskNext F.2 a) (diskNext F'.2 a')
  flip : ∀ a a', σ a a' → ¬ S a → σ (diskFlip F.2 a) (diskFlip F'.2 a')
  link : ∀ a a', σ a a' → (diskCrossed F.2 a ↔ diskCrossed F'.2 a')
  slots : ∀ i b b', boundaryDart F.2 i = some b → boundaryDart F'.2 i = some b' → σ b b'
  mem : ∀ a a', σ a a' → (S a ↔ S' a')
  right : ∀ a', (∃ a, σ a a') ∨ S' a'
  flip' : ∀ a', S' a' → S' (diskFlip F'.2 a')
  next' : ∀ a', S' a' → (¬ ∃ a, σ a a') → S' (diskNext F'.2 a')
  emp : (∀ a, ¬ S a) → ∀ a', ¬ S' a'

theorem Bis.refl {F : Filling} (h : 0 < F.1) : Bis F F Eq (fun _ => False) (fun _ => False) where
  pos := h
  per := rfl
  one := by rintro a b _ _ rfl rfl; rfl
  next := by rintro a _ rfl; rfl
  flip := by rintro a _ rfl _; rfl
  link := by rintro a _ rfl; rfl
  slots := by intro i b b' h1 h2; exact Option.some.inj (h1.symm.trans h2)
  mem := by simp
  right a' := .inl ⟨a', rfl⟩
  flip' := by simp
  next' := by simp
  emp := by simp

variable {F F' : Filling} {σ : DiskDart F.2 → DiskDart F'.2 → Prop} {S : DiskDart F.2 → Prop} {S' : DiskDart F'.2 → Prop}

theorem Bis.pos' (h : Bis F F' σ S S') : 0 < F'.1 := by rw [h.per]; exact h.pos

/-- A dart related to a boundary dart is the boundary dart at the same place. -/
theorem Bis.slot_eq (h : Bis F F' σ S S') {i : ℕ} {a a'} (h1 : σ a a') (h2 : boundaryDart F.2 i = some a) :
    boundaryDart F'.2 i = some a' := by
  obtain ⟨b, hb⟩ := bd_exists F'.2 h.pos' i
  rw [hb, (h.one _ _ _ _ (h.slots i a b h2 hb) h1).1 rfl]

theorem Bis.slot_eq' (h : Bis F F' σ S S') {i : ℕ} {a a'} (h1 : σ a a') (h2 : boundaryDart F'.2 i = some a') :
    boundaryDart F.2 i = some a := by
  obtain ⟨b, hb⟩ := bd_exists F.2 h.pos i
  rw [hb, (h.one _ _ _ _ (h.slots i b a' hb h2) h1).2 rfl]

theorem Bis.slot_iff (h : Bis F F' σ S S') {a a'} (h1 : σ a a') : Slot F.2 a ↔ Slot F'.2 a' :=
  ⟨fun ⟨i, hi⟩ => ⟨i, h.slot_eq h1 hi⟩, fun ⟨i, hi⟩ => ⟨i, h.slot_eq' h1 hi⟩⟩

section bridge
variable {p q p' q' : ℕ} {A : Disk p} {B : Disk q} {A' : Disk p'} {B' : Disk q'}
  {e : BridgeDart A B ≃ DiskDart F.2} {e' : BridgeDart A' B' ≃ DiskDart F'.2}

theorem join_root {α α' : Type} {f n : α → α} {c : α → Prop} {r : α} {e : α ≃ DiskDart F.2} {f' n' : α' → α'} {c' : α' → Prop} {r' : α'}
    {e' : α' ≃ DiskDart F'.2} (h : Bis F F' σ S S') (J : IsJoin F f n c r e) (J' : IsJoin F' f' n' c' r' e') : σ (e r) (e' r') :=
  h.slots 0 _ _ (J.2.2.2 0 h.pos) (J'.2.2.2 0 h.pos')

theorem bridge_far (J : BJoin A B F e) (hT : p + q + 2 = F.1) : boundaryDart F.2 (p + 1) = some (e (.inr true)) := by
  rw [J.2.2.2 _ (by omega), iter_mid]

theorem bridge_bis (h : Bis F F' σ S S') (J : BJoin A B F e) (hT : p + q + 2 = F.1) (J' : BJoin A' B' F' e') (hT' : p' + q' + 2 = F'.1)
    (h0 : ¬ S (e (.inr false))) : p = p' ∧ q = q' ∧ σ (e (.inr true)) (e' (.inr true)) ∧
      (∀ i a a', boundaryDart A i = some a → boundaryDart A' i = some a' → σ (e (.inl (.inl a))) (e' (.inl (.inl a')))) ∧
      ∀ i a a', boundaryDart B i = some a → boundaryDart B' i = some a' → σ (e (.inl (.inr a))) (e' (.inl (.inr a'))) := by
  have h1 := h.flip _ _ (join_root h J J') h0
  rw [← J.1, ← J'.1] at h1
  change σ (e (.inr true)) (e' (.inr true)) at h1
  have hp : p + 1 = p' + 1 := bd_inj F'.2 (by have := h.per; omega) (by omega)
    ((h.slot_eq h1 (bridge_far J hT)).trans (bridge_far J' hT').symm)
  obtain rfl : p = p' := by omega
  obtain rfl : q = q' := by have := h.per; omega
  refine ⟨rfl, rfl, h1, fun i a a' ha ha' => ?_, fun i a a' ha ha' => ?_⟩
  · have hi := Nat.mod_lt i (pos_of_dart a)
    rw [← P160.boundary_mod] at ha ha'
    exact h.slots (i % p + 1) _ _ (by rw [J.2.2.2 _ (by omega), iter_left hi ha]) (by rw [J'.2.2.2 _ (by omega), iter_left hi ha'])
  · have hi := Nat.mod_lt i (pos_of_dart a)
    rw [← P160.boundary_mod] at ha ha'
    exact h.slots (p + 2 + i % q) _ _ (by rw [J.2.2.2 _ (by omega), iter_right hi ha]) (by rw [J'.2.2.2 _ (by omega), iter_right hi ha'])

variable {k l : ℕ} {C : Disk k} {E : Disk l} {w : List Bool}

/-- A bridge is not a ring. -/
theorem mixed (h : Bis F F' σ S S') (J : BJoin A B F e) (hT : p + q + 2 = F.1) {e' : FaceDart C E w.length ≃ DiskDart F'.2}
    (H : RW C E w) (J' : FJoin C E w F' e') (hT' : l + 2 = F'.1 + ct w true w.length) (h0 : ¬ S (e (.inr false))) : False := by
  have h1 := h.flip _ _ (join_root h J J') h0
  rw [← J.1, ← J'.1] at h1
  rcases face_slots H J' hT' ⟨_, h.slot_eq h1 (bridge_far J hT)⟩ with h2 | ⟨a, n, h2, -⟩ <;> cases h2

theorem mixed' (h : Bis F F' σ S S') (J' : BJoin A' B' F' e') (hT' : p' + q' + 2 = F'.1) {e : FaceDart C E w.length ≃ DiskDart F.2}
    (H : RW C E w) (J : FJoin C E w F e) (hT : l + 2 = F.1 + ct w true w.length) (h0 : ¬ S (e (.inl (.inr false)))) : False := by
  have h1 := h.flip _ _ (join_root h J J') h0
  rw [← J.1, ← J'.1] at h1
  rcases face_slots H J hT ⟨_, h.slot_eq' h1 (bridge_far J' hT')⟩ with h2 | ⟨a, n, h2, -⟩ <;> cases h2
end bridge

section face
variable {k l k' l' : ℕ} {C : Disk k} {E : Disk l} {w : List Bool} {C' : Disk k'} {E' : Disk l'} {w' : List Bool}
  {e : FaceDart C E w.length ≃ DiskDart F.2} {e' : FaceDart C' E' w'.length ≃ DiskDart F'.2}

theorem base_some (H : RW C E w) (i : Fin w.length) : ∃ y, faceBase C E w i = some (.inl y) := by
  cases hi : w[i] with
  | true =>
    rw [ring_base_true hi]
    split_ifs with h0
    · exact ⟨_, rfl⟩
    · obtain ⟨a, ha⟩ := bd_exists E (by have := H.outer; have := H.ct_pos H.pos; omega) (ct w true i.val - 1)
      exact ⟨.inl (.inr a), by rw [ha]; rfl⟩
  | false =>
    rw [ring_base_false hi]
    obtain ⟨a, ha⟩ := bd_exists C (by have := ct_lt hi; have := H.inner; omega) ((k - ct w false i.val) % k)
    exact ⟨.inl (.inl a), by rw [ha]; rfl⟩

/-- The triangles number i of the two rings correspond. -/
def Tri (σ : DiskDart F.2 → DiskDart F'.2 → Prop) (e : FaceDart C E w.length ≃ DiskDart F.2) (e' : FaceDart C' E' w'.length ≃ DiskDart F'.2)
    (i : Fin w.length) (i' : Fin w'.length) : Prop :=
  w[i] = w'[i'] ∧ (∀ b, σ (e (.inr (i, b))) (e' (.inr (i', b)))) ∧
    ∃ y y', faceBase C E w i = some (.inl y) ∧ faceBase C' E' w' i' = some (.inl y') ∧ σ (e (.inl y)) (e' (.inl y'))

theorem tri_of (h : Bis F F' σ S S') (H : RW C E w) (J : FJoin C E w F e) (H' : RW C' E' w') (J' : FJoin C' E' w' F' e')
    {i : Fin w.length} {i' : Fin w'.length} (hw : w[i] = w'[i']) (h1 : σ (e (.inr (i, w[i]))) (e' (.inr (i', w'[i'])))) : Tri σ e e' i i' := by
  have h2 := h.next _ _ h1
  rw [← J.2.1, ← J'.2.1, next_ring, next_ring, ite_eq_left rfl, ite_eq_left rfl] at h2
  have h3 := h.next _ _ h2
  obtain ⟨y, hy⟩ := base_some H i
  obtain ⟨y', hy'⟩ := base_some H' i'
  rw [← J.2.1, ← J'.2.1, next_ring, next_ring, ite_eq_right (by simp), ite_eq_right (by simp), hy, hy'] at h3
  refine ⟨hw, ?_, y, y', hy, hy', h3⟩
  rw [← hw] at h1 h2
  intro b
  cases hb : w[i] <;> rw [hb] at h1 h2 <;> cases b <;> assumption

/-- Two turns lead from the second link of a triangle to the first. -/
theorem ring_back (J : FJoin C E w F e) (i : Fin w.length) :
    diskNext F.2 (diskNext F.2 (e (.inr (i, !w[i])))) = e (.inr (i, w[i])) := by
  have h1 : ¬ Slot F.2 (e (.inr (i, !w[i]))) := fun hs => hs.uncrossed ((J.2.2.1 _).1 trivial)
  apply next_inj F.2
  rw [(triangle h1).1, ← J.2.1, next_ring, ite_eq_left rfl]

theorem tri_of_base (h : Bis F F' σ S S') (H : RW C E w) (J : FJoin C E w F e) (H' : RW C' E' w') (J' : FJoin C' E' w' F' e')
    {i : Fin w.length} {i' : Fin w'.length} (hw : w[i] = w'[i']) (h1 : σ (e (.inr (i, !w[i]))) (e' (.inr (i', !w'[i'])))) : Tri σ e e' i i' := by
  refine tri_of h H J H' J' hw ?_
  have h2 := h.next _ _ (h.next _ _ h1)
  rwa [ring_back J, ring_back J'] at h2

theorem tri_first (h : Bis F F' σ S S') (H : RW C E w) (J : FJoin C E w F e) (H' : RW C' E' w') (J' : FJoin C' E' w' F' e')
    (h1 : σ (e (.inl (.inr true))) (e' (.inl (.inr true)))) : Tri σ e e' ⟨0, H.pos⟩ ⟨0, H'.pos⟩ := by
  have z : ∀ {k l : ℕ} {C : Disk k} {E : Disk l} {w : List Bool} (H : RW C E w),
      faceNext C E w (.inl (.inr true)) = .inr (⟨0, H.pos⟩, w[(⟨0, H.pos⟩ : Fin w.length)]) := by
    intro k l C E w H
    obtain ⟨i, h1, h2, h3⟩ := H.next_flipRoot
    have h4 : i = ⟨0, H.pos⟩ := Fin.ext (by
      by_contra hn
      have := H.ct_pos (Nat.pos_of_ne_zero hn); omega)
    subst h4
    rw [h3, h1]
  have h2 := h.next _ _ h1
  rw [← J.2.1, ← J'.2.1, z H, z H'] at h2
  exact tri_of h H J H' J' (H.first.trans H'.first.symm) h2

/-- One more triangle, or both rings are closed. -/
theorem tri_step (h : Bis F F' σ S S') (H : RW C E w) (J : FJoin C E w F e) (H' : RW C' E' w') (J' : FJoin C' E' w' F' e')
    (h0 : σ (e (.inl (.inr true))) (e' (.inl (.inr true)))) (hr : ∀ y, ¬ S (e (.inr y)))
    {i : ℕ} {hi : i < w.length} {hi' : i < w'.length} (t : Tri σ e e' ⟨i, hi⟩ ⟨i, hi'⟩) :
    (i + 1 = w.length ∧ i + 1 = w'.length) ∨ ∃ (h1 : i + 1 < w.length) (h2 : i + 1 < w'.length), Tri σ e e' ⟨i + 1, h1⟩ ⟨i + 1, h2⟩ := by
  have hf := h.flip _ _ (t.2.1 true) (hr _)
  have h1 := h.next _ _ hf
  rw [← J.1, ← J'.1] at hf
  rw [← J.1, ← J'.1, ← J.2.1, ← J'.2.1] at h1
  have cn : ∀ {n i : ℕ} (hi : i < n) (h1 : i + 1 < n), cyclicNext (⟨i, hi⟩ : Fin n) = ⟨i + 1, h1⟩ := fun hi h1 => by
    rcases P160.next_cases (⟨_, hi⟩ : Fin _) with h | ⟨-, h⟩
    · exact Fin.ext h
    · dsimp only at h; omega
  change σ (e (faceNext C E w (.inr (cyclicNext _, false)))) (e' (faceNext C' E' w' (.inr (cyclicNext _, false)))) at h1
  have c1 := h.link _ _ h1
  rw [← J.2.2.1, ← J'.2.2.1] at c1
  rcases H.turn_link ⟨i, hi⟩ with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a, a3, a4⟩ <;>
    rcases H'.turn_link ⟨i, hi'⟩ with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b, b3, b4⟩
  · exact .inl ⟨a1, b1⟩
  · rw [a2, b3] at c1; exact (c1.2 trivial).elim
  · rw [a2, b4] at h1
    have := e'.injective ((h.one _ _ _ _ h0 h1).1 rfl)
    simp at this
  · rw [a3, b2] at c1; exact (c1.1 trivial).elim
  · rw [a3, b3] at h1
    have w1 : w[(⟨i + 1, a1⟩ : Fin w.length)] = false := a2
    have w2 : w'[(⟨i + 1, b1⟩ : Fin w'.length)] = false := b2
    refine .inr ⟨a1, b1, tri_of_base h H J H' J' (w1.trans w2.symm) ?_⟩
    rw [w1, w2]; exact h1
  · rw [a3, b4] at c1
    exact (Slot.uncrossed ⟨_, b3⟩ (c1.1 trivial)).elim
  · rw [a4, b2] at h1
    have := e.injective ((h.one _ _ _ _ h0 h1).2 rfl)
    simp at this
  · rw [a4, b3] at c1
    exact (Slot.uncrossed ⟨_, a3⟩ (c1.2 trivial)).elim
  · have w1 : w[(⟨i + 1, a1⟩ : Fin w.length)] = true := a2
    have w2 : w'[(⟨i + 1, b1⟩ : Fin w'.length)] = true := b2
    refine .inr ⟨a1, b1, tri_of_base h H J H' J' (w1.trans w2.symm) ?_⟩
    rw [w1, w2, ← cn hi a1, ← cn hi' b1]; exact hf

theorem tri_all (h : Bis F F' σ S S') (H : RW C E w) (J : FJoin C E w F e) (H' : RW C' E' w') (J' : FJoin C' E' w' F' e')
    (h0 : σ (e (.inl (.inr true))) (e' (.inl (.inr true)))) (hr : ∀ y, ¬ S (e (.inr y))) :
    ∀ i (hi : i < w.length), ∃ hi' : i < w'.length, Tri σ e e' ⟨i, hi⟩ ⟨i, hi'⟩ := by
  intro i
  induction i with
  | zero => exact fun hi => ⟨H'.pos, tri_first h H J H' J' h0⟩
  | succ i ih =>
    intro hi
    obtain ⟨hi', t⟩ := ih (by omega)
    rcases tri_step h H J H' J' h0 hr t with ⟨h1, -⟩ | ⟨h1, h2, t⟩
    · omega
    · exact ⟨h2, t⟩

/-- **The rings at the root agree**, if the first ring misses the exchanged part. -/
theorem face_bis (h : Bis F F' σ S S') (H : RW C E w) (J : FJoin C E w F e) (hT : l + 2 = F.1 + ct w true w.length)
    (H' : RW C' E' w') (J' : FJoin C' E' w' F' e') (hT' : l' + 2 = F'.1 + ct w' true w'.length)
    (h0 : ¬ S (e (.inl (.inr false)))) (hr : ∀ y, ¬ S (e (.inr y))) :
    w = w' ∧ k = k' ∧ l = l' ∧ σ (e (.inl (.inr true))) (e' (.inl (.inr true))) ∧
      (∀ y', ∃ y, σ (e (.inr y)) (e' (.inr y'))) ∧
      (∀ i a a', boundaryDart C i = some a → boundaryDart C' i = some a' → σ (e (.inl (.inl (.inl a)))) (e' (.inl (.inl (.inl a'))))) ∧
      ∀ i a a', boundaryDart E i = some a → boundaryDart E' i = some a' → σ (e (.inl (.inl (.inr a)))) (e' (.inl (.inl (.inr a')))) := by
  have f0 := h.flip _ _ (join_root h J J') h0
  rw [← J.1, ← J'.1] at f0
  change σ (e (.inl (.inr true))) (e' (.inl (.inr true))) at f0
  have all := tri_all h H J H' J' f0 hr
  have hl : w.length = w'.length := by
    have hp := H.pos
    obtain ⟨hi', t⟩ := all (w.length - 1) (by omega)
    rcases tri_step h H J H' J' f0 hr t with ⟨h1, h2⟩ | ⟨h1, -⟩ <;> omega
  obtain rfl : w = w' := List.ext_getElem hl fun i hi hi' => (all i hi).choose_spec.1
  have h5 := h.per
  obtain rfl : k = k' := H.inner.symm.trans H'.inner
  obtain rfl : l = l' := by omega
  refine ⟨rfl, rfl, rfl, f0, fun ⟨i, b⟩ => ⟨(i, b), (all i.1 i.2).choose_spec.2.1 b⟩, fun i a a' ha ha' => ?_, fun i a a' ha ha' => ?_⟩
  · have hi := Nat.mod_lt i (pos_of_dart a)
    rw [← P160.boundary_mod] at ha ha'
    set m := i % k
    obtain ⟨j, h1, h2⟩ := ct_surj (w := w) (b := false) (c := (k - m) % k) (by rw [H.inner]; exact Nat.mod_lt _ (by omega))
    have h3 : (k - (k - m) % k) % k = m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · simp [h0]
      · rw [Nat.mod_eq_of_lt (show k - m < k by omega), show k - (k - m) = m by omega, Nat.mod_eq_of_lt hi]
    obtain ⟨y, y', b1, b2, b3⟩ := (all j.1 j.2).choose_spec.2.2
    rw [ring_base_false h1, h2, h3, ha] at b1
    rw [ring_base_false h1, h2, h3, ha'] at b2
    cases b1; cases b2; exact b3
  · have hi := Nat.mod_lt i (pos_of_dart a)
    rw [← P160.boundary_mod] at ha ha'
    set m := i % l
    rcases Nat.lt_or_ge (m + 1) (ct w true w.length) with hm | hm
    · obtain ⟨j, h1, h2⟩ := ct_surj hm
      obtain ⟨y, y', b1, b2, b3⟩ := (all j.1 j.2).choose_spec.2.2
      rw [ring_base_true h1, h2, ite_eq_right (by omega), Nat.add_sub_cancel, ha] at b1
      rw [ring_base_true h1, h2, ite_eq_right (by omega), Nat.add_sub_cancel, ha'] at b2
      cases b1; cases b2; exact b3
    · exact h.slots _ _ _ (face_slot H J hT hi hm ha) (face_slot H' J' hT' hi hm ha')
end face
end CriticalFK.P1765

import CriticalFK.P489Disk

/-! P489: an embedded disk is determined by the places of its boundary darts and its root (method of P487Unique). -/
noncomputable section
open Function
open scoped Classical
namespace CriticalFK.P489
open S03 S48 P160

variable {E E' T : S08.Filling} {u : DiskDart E.2 → DiskDart T.2} {u' : DiskDart E'.2 → DiskDart T.2}

theorem slot_inj' {p : ℕ} {D : Disk p} (hp : 0 < p) {i j : ℕ} (h : slot D hp i = slot D hp j) : i % p = j % p :=
  slot_inj hp (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) (by rw [slot_mod, slot_mod, h])

theorem emb_map (h : Emb E T u) (h' : Emb E' T u') (hq : E.1 = E'.1)
    (hb : ∀ (p : 0 < E.1) (p' : 0 < E'.1) k, u (slot E.2 p k) = u' (slot E'.2 p' k)) (a : DiskDart E.2) :
    ∃ a', u a = u' a' := by
  have hp := darts_pos a
  have hp' : 0 < E'.1 := hq ▸ hp
  have hbd : ∀ a, Rim E.2 a → ∃ a', u a = u' a' := by
    intro a ha
    obtain ⟨k, -, rfl⟩ := (rim_iff hp).1 ha
    exact ⟨_, hb hp hp' k⟩
  refine connected (S := fun a => ∃ a', u a = u' a') hbd ?_ ?_ a
  · rintro a ⟨a', ha⟩
    by_cases h1 : Rim E.2 a
    · exact hbd _ (rim_next.2 h1)
    · refine ⟨diskNext E'.2 a', ?_⟩
      rw [← h.next a h1, ha, h'.next a' fun hk => ?_]
      obtain ⟨k, -, rfl⟩ := (rim_iff hp').1 hk
      rw [← hb hp hp' k] at ha
      exact h1 (h.inj ha ▸ rim_slot _ hp k)
  · rintro a ⟨a', ha⟩
    exact ⟨diskFlip E'.2 a', by rw [← h.flip, ha, h'.flip]⟩

theorem emb_unique (h : Emb E T u) (h' : Emb E' T u') (hq : E.1 = E'.1)
    (hb : ∀ (p : 0 < E.1) (p' : 0 < E'.1) k, u (slot E.2 p k) = u' (slot E'.2 p' k)) :
    ∃ ψ : DiskDart E.2 ≃ DiskDart E'.2, (∀ a, u a = u' (ψ a)) ∧
      (∀ a, ψ (diskFlip E.2 a) = diskFlip E'.2 (ψ a)) ∧
      (∀ a, ψ (diskNext E.2 a) = diskNext E'.2 (ψ a)) ∧
      (∀ a, diskCrossed E.2 a ↔ diskCrossed E'.2 (ψ a)) ∧
      ∀ (p : 0 < E.1) (p' : 0 < E'.1) k, ψ (slot E.2 p k) = slot E'.2 p' k := by
  choose m hm using emb_map h h' hq hb
  have mb : ∀ (p : 0 < E.1) (p' : 0 < E'.1) k, m (slot E.2 p k) = slot E'.2 p' k := fun p p' k =>
    h'.inj (by rw [← hm, hb p p' k])
  have hbij : Bijective m := by
    refine ⟨fun a b hab => h.inj (by rw [hm, hm, hab]), fun a' => ?_⟩
    obtain ⟨a, ha⟩ := emb_map h' h hq.symm (fun p p' k => (hb p' p k).symm) a'
    exact ⟨a, h'.inj (by rw [← hm, ha])⟩
  refine ⟨Equiv.ofBijective m hbij, hm, fun a => h'.inj ?_, fun a => ?_, fun a => ?_, mb⟩
  · change u' (m _) = u' (diskFlip _ (m a))
    rw [← hm, ← h'.flip, ← hm, h.flip]
  · change m _ = diskNext _ (m a)
    have hp := darts_pos a
    have hp' : 0 < E'.1 := hq ▸ hp
    by_cases h1 : Rim E.2 a
    · obtain ⟨k, -, rfl⟩ := (rim_iff hp).1 h1
      rw [next_slot, mb hp hp', mb hp hp', next_slot]
    · refine h'.inj ?_
      rw [← hm, ← h.next a h1, hm, h'.next _ fun hk => ?_]
      obtain ⟨k, -, h2⟩ := (rim_iff hp').1 hk
      rw [← mb hp hp' k] at h2
      exact h1 (hbij.1 h2 ▸ rim_slot _ hp k)
  · change _ ↔ diskCrossed _ (m a)
    rw [← h'.cross, ← hm, h.cross]

theorem auto_id {p : ℕ} (D : Disk p) (ψ : DiskDart D → DiskDart D)
    (hf : ∀ a, ψ (diskFlip D a) = diskFlip D (ψ a)) (hn : ∀ a, ψ (diskNext D a) = diskNext D (ψ a))
    (h0 : ∀ hp : 0 < p, ψ (slot D hp 0) = slot D hp 0) (a : DiskDart D) : ψ a = a := by
  have hp := darts_pos a
  refine connected (S := fun a => ψ a = a) (fun a ha => ?_) (fun a h => ?_) (fun a h => ?_) a
  · obtain ⟨k, -, rfl⟩ := (rim_iff hp).1 ha
    induction k with
    | zero => exact h0 hp
    | succ k ih => rw [← next_slot, hn, ih (rim_slot _ hp k)]
  · rw [hn, h]
  · rw [hf, h]

/-- A rooted isomorphism of disks is an equality. -/
theorem rigid {p : ℕ} {D D' : Disk p} (ψ : DiskDart D ≃ DiskDart D')
    (hf : ∀ a, ψ (diskFlip D a) = diskFlip D' (ψ a)) (hn : ∀ a, ψ (diskNext D a) = diskNext D' (ψ a))
    (hc : ∀ a, diskCrossed D a ↔ diskCrossed D' (ψ a))
    (h0 : ∀ hp : 0 < p, ψ (slot D hp 0) = slot D' hp 0) : D = D' := by
  rcases D with u | T <;> rcases D' with v | T'
  · exact congrArg Sum.inl (Subsingleton.elim u v)
  · have h1 := u.2; have h2 := T'.2.property.1; omega
  · have h1 := v.2; have h2 := T.2.property.1; omega
  · refine congrArg Sum.inr (P182.rawD_injective ⟨ψ, hn, hf, hc, ?_⟩)
    have hp := T.2.property.1
    have a := slot_of hp (show boundaryDart (.inr T : Disk p) 0 = some (ST1.root T.1) from rfl)
    have b := slot_of hp (show boundaryDart (.inr T' : Disk p) 0 = some (ST1.root T'.1) from rfl)
    have := h0 hp
    rw [a, b] at this; exact this

theorem piece_eq {D : S08.Filling} {E E' : Piece D} (hq : E.filling.1 = E'.filling.1)
    (ψ : DiskDart E.filling.2 ≃ DiskDart E'.filling.2) (hd : ∀ a, E.dart a = E'.dart (ψ a))
    (hf : ∀ a, ψ (diskFlip E.filling.2 a) = diskFlip E'.filling.2 (ψ a))
    (hn : ∀ a, ψ (diskNext E.filling.2 a) = diskNext E'.filling.2 (ψ a))
    (hc : ∀ a, diskCrossed E.filling.2 a ↔ diskCrossed E'.filling.2 (ψ a))
    (h0 : ∀ (hp : 0 < E.filling.1) (hp' : 0 < E'.filling.1), ψ (slot E.filling.2 hp 0) = slot E'.filling.2 hp' 0) :
    E = E' := by
  obtain ⟨⟨p, F⟩, d⟩ := E
  obtain ⟨⟨p', F'⟩, d'⟩ := E'
  obtain rfl : p = p' := hq
  obtain rfl : F = F' := rigid ψ hf hn hc fun hp => h0 hp hp
  have : d = d' := funext fun a => (hd a).trans (congrArg d' (auto_id F ψ hf hn (fun hp => h0 hp hp) a))
  rw [this]

/-- Two embedded pieces with the same places of the boundary slots are equal. -/
theorem piece_unique {E E' : Piece T} (h : Emb E.filling T E.dart) (h' : Emb E'.filling T E'.dart)
    (hq : E.filling.1 = E'.filling.1)
    (hb : ∀ p p' k, E.dart (slot E.filling.2 p k) = E'.dart (slot E'.filling.2 p' k)) : E = E' := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := emb_unique h h' hq hb
  exact piece_eq hq ψ h1 h2 h3 h4 fun hp hp' => h5 hp hp' 0

end CriticalFK.P489

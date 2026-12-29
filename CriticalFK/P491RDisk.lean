import CriticalFK.P182Equiv
import CriticalFK.P160Ring
import CriticalFK.S48DefsFinite

/-! P491: darts of one disk, and pieces of a disk (injective dart maps which respect flips, crossings, triangles).
The elementary facts follow the pattern of `P487Disk`. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491.R
open S03 Function S08 S48

section
variable {p : ℕ} (D : Disk p)

theorem flip_flip (a : DiskDart D) : diskFlip D (diskFlip D a) = a := P160.disk_flip_flip D a

theorem next_inj : Injective (diskNext D) := by
  cases D with
  | inl u => exact fun a => a.elim0
  | inr T => exact (P182.rawD T).f.injective

theorem flip_crossed (a : DiskDart D) : diskCrossed D (diskFlip D a) ↔ diskCrossed D a := by
  cases D with
  | inl u => exact a.elim0
  | inr T => exact (P182.rawD T).Ae a

theorem bd_next {i : ℕ} {a : DiskDart D} (h : boundaryDart D i = some a) :
    boundaryDart D (i + 1) = some (diskNext D a) := (P160.boundary_some h).2

theorem bd_exists (hp : 0 < p) (i : ℕ) : ∃ a, boundaryDart D i = some a := P160.boundary_exists hp D i

theorem bd_inj {i j : ℕ} (hi : i < p) (hj : j < p) (h : boundaryDart D i = boundaryDart D j) : i = j := by
  cases D with
  | inl u => exact absurd u.2 (by omega)
  | inr T =>
    have h1 : (P182.rawD T).f^[i] (P182.rawD T).r = (P182.rawD T).f^[j] (P182.rawD T).r := Option.some.inj h
    have h2 := (P182.rawD_isDisk T).per
    rwa [iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [h2]; exact hi) (by rw [h2]; exact hj)] at h1

theorem connected {S : DiskDart D → Prop} (h0 : ∀ a, boundaryDart D 0 = some a → S a)
    (h1 : ∀ a, S a → S (diskNext D a)) (h2 : ∀ a, S a → S (diskFlip D a)) (a : DiskDart D) : S a := by
  cases D with
  | inl u => exact a.elim0
  | inr T => exact (P182.rawD_isDisk T).conn S (h0 _ rfl) h1 h2 a

/-- `a` is one of the boundary darts. -/
def Slot (a : DiskDart D) : Prop := ∃ m, boundaryDart D m = some a

variable {D}

theorem pos_of_dart (a : DiskDart D) : 0 < p := by
  cases D with
  | inl u => exact a.elim0
  | inr T => exact T.2.property.1

theorem Slot.lt {a : DiskDart D} (h : Slot D a) : ∃ m < p, boundaryDart D m = some a := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m % p, Nat.mod_lt _ (pos_of_dart a), by rw [P160.boundary_mod, hm]⟩

theorem Slot.next {a : DiskDart D} (h : Slot D a) : Slot D (diskNext D a) :=
  let ⟨m, hm⟩ := h; ⟨m + 1, bd_next D hm⟩

theorem slot_of_next {a : DiskDart D} (h : Slot D (diskNext D a)) : Slot D a := by
  obtain ⟨m, hm⟩ := h
  have hp := pos_of_dart a
  obtain ⟨b, hb⟩ := bd_exists D hp (m + p - 1)
  have h1 := bd_next D hb
  rw [show m + p - 1 + 1 = m + p by omega, P160.boundary_period, hm] at h1
  exact ⟨_, hb.trans (congrArg some (next_inj D (Option.some.inj h1)).symm)⟩

theorem slot_cycle {T : PositiveDisk p} {a : ST1.Dart T.1} (h : (P182.rawD T).f.SameCycle (P182.rawD T).r a) :
    Slot (.inr T : Disk p) a := by
  obtain ⟨k, -, hk⟩ := (P182.sameCycle_iff_iterate _ _ _).1 h
  exact ⟨k, congrArg some hk⟩

theorem Slot.cycle {T : PositiveDisk p} {a : ST1.Dart T.1} (h : Slot (.inr T : Disk p) a) :
    (P182.rawD T).f.SameCycle (P182.rawD T).r a := by
  obtain ⟨m, hm⟩ := h
  have h1 : (P182.rawD T).f^[m] (P182.rawD T).r = a := Option.some.inj hm
  rw [← h1]; exact P182.sameCycle_iterate _ _ m

theorem Slot.uncrossed {a : DiskDart D} (h : Slot D a) : ¬ diskCrossed D a := by
  cases D with
  | inl u => exact a.elim0
  | inr T => exact (P182.rawD_isDisk T).bd a h.cycle

/-- Triangles away from the boundary: three darts, exactly one of them uncrossed. -/
theorem triangle {a : DiskDart D} (h : ¬ Slot D a) : diskNext D (diskNext D (diskNext D a)) = a ∧
    ((diskCrossed D a ∧ diskCrossed D (diskNext D a) ∧ ¬ diskCrossed D (diskNext D (diskNext D a))) ∨
     (diskCrossed D a ∧ ¬ diskCrossed D (diskNext D a) ∧ diskCrossed D (diskNext D (diskNext D a))) ∨
     (¬ diskCrossed D a ∧ diskCrossed D (diskNext D a) ∧ diskCrossed D (diskNext D (diskNext D a)))) := by
  cases D with
  | inl u => exact a.elim0
  | inr T => exact (P182.rawD_isDisk T).tri a fun h' => h (slot_cycle h')
end

/-- A piece of `T` in the sense of maps. -/
structure Sub (T : Filling) (Q : Piece T) : Prop where
  inj : Injective Q.dart
  flip : ∀ a, Q.dart (diskFlip _ a) = diskFlip _ (Q.dart a)
  cross : ∀ a, diskCrossed Q.filling.2 a ↔ diskCrossed T.2 (Q.dart a)
  next : ∀ a, ¬ Slot Q.filling.2 a → Q.dart (diskNext _ a) = diskNext _ (Q.dart a) ∧ ¬ Slot T.2 (Q.dart a)

theorem Sub.whole (T : Filling) : Sub T (wholePiece T) :=
  ⟨injective_id, fun _ => rfl, fun _ => Iff.rfl, fun _ h => ⟨rfl, h⟩⟩

theorem Sub.under {T : Filling} {Q : Piece T} {R : Piece Q.filling} (h : Sub T Q) (h' : Sub Q.filling R) :
    Sub T (Q.under R) where
  inj := h.inj.comp h'.inj
  flip a := (congrArg Q.dart (h'.flip a)).trans (h.flip _)
  cross a := (h'.cross a).trans (h.cross _)
  next a ha := ⟨(congrArg Q.dart (h'.next a ha).1).trans (h.next _ (h'.next a ha).2).1,
    (h.next _ (h'.next a ha).2).2⟩

theorem reroot_slot {E E₀ : Filling} {i : ℕ} {r : DiskDart E.2 ≃ DiskDart E₀.2} (h : IsReroot E E₀ i r)
    {a : DiskDart E.2} : Slot E₀.2 (r a) ↔ Slot E.2 a := by
  have key : ∀ b : DiskDart E.2, Slot E.2 b → Slot E₀.2 (r b) := fun b hb => by
    obtain ⟨m, hm, hb⟩ := hb.lt
    have := h.2.2.2.2 m hm
    rw [hb] at this
    exact ⟨_, this.symm⟩
  refine ⟨fun ha => ?_, key a⟩
  have hp := pos_of_dart a
  have hE : E.1 = E₀.1 := h.1
  obtain ⟨n, hn, ha⟩ := ha.lt
  let m := (n + (E₀.1 - i % E₀.1)) % E₀.1
  have h1 : (m + i) % E₀.1 = n := by
    have h2 := Nat.mod_lt i (hE ▸ hp)
    have h3 := Nat.div_add_mod i E₀.1
    simp only [m]
    rw [Nat.mod_add_mod, show n + (E₀.1 - i % E₀.1) + i = n + E₀.1 * (i / E₀.1 + 1) by
      rw [Nat.mul_add]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn]
  have h2 := h.2.2.2.2 m (hE ▸ Nat.mod_lt _ (hE ▸ hp))
  rw [h1, ha] at h2
  obtain ⟨b, hb, hb'⟩ := Option.map_eq_some_iff.1 h2
  exact ⟨m, by rw [hb, r.injective hb']⟩

theorem Sub.reroot {T E E₀ : Filling} {i : ℕ} {r : DiskDart E.2 ≃ DiskDart E₀.2} {f : DiskDart E₀.2 → DiskDart T.2}
    (h : Sub T ⟨E₀, f⟩) (hr : IsReroot E E₀ i r) : Sub T ⟨E, f ∘ r⟩ where
  inj := h.inj.comp r.injective
  flip a := (congrArg f (hr.2.1 a)).trans (h.flip _)
  cross a := (hr.2.2.2.1 a).trans (h.cross _)
  next a ha := by
    have h1 := h.next (r a) fun h => ha ((reroot_slot hr).1 h)
    exact ⟨(congrArg f (hr.2.2.1 a)).trans h1.1, h1.2⟩

/-- A function on darts which is a function of the initial vertex. -/
def Turn {β : Type*} (T : Filling) (s : DiskDart T.2 → β) : Prop := ∀ a, s (diskNext T.2 (diskFlip T.2 a)) = s a

theorem Turn.next {β : Type*} {T : Filling} {s : DiskDart T.2 → β} (h : Turn T s) (a : DiskDart T.2) :
    s (diskNext T.2 a) = s (diskFlip T.2 a) := by
  have := h (diskFlip T.2 a); rwa [flip_flip] at this

theorem Turn.reroot {β : Type*} {E E₀ : Filling} {i : ℕ} {r : DiskDart E.2 ≃ DiskDart E₀.2} {s : DiskDart E₀.2 → β}
    (h : Turn E₀ s) (hr : IsReroot E E₀ i r) : Turn E (s ∘ r) := fun a => by
  change s (r _) = s (r a)
  rw [hr.2.2.1, hr.2.1, h]

/-- The value at the slot number `m`. -/
def At {β : Type*} (T : Filling) (s : DiskDart T.2 → β) (m : ℕ) (x : β) : Prop :=
  ∃ a, boundaryDart T.2 m = some a ∧ s a = x

theorem At.unique {β : Type*} {T : Filling} {s : DiskDart T.2 → β} {m : ℕ} {x y : β} (h : At T s m x)
    (h' : At T s m y) : x = y := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  rw [ha] at hb; cases hb; rfl

theorem At.mod {β : Type*} {T : Filling} {s : DiskDart T.2 → β} {m n : ℕ} {x : β} (h : At T s m x)
    (hmn : m % T.1 = n % T.1) : At T s n x := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, by rw [← P160.boundary_mod, ← hmn, P160.boundary_mod, ha], h⟩

theorem At.reroot {β : Type*} {E E₀ : Filling} {i : ℕ} {r : DiskDart E.2 ≃ DiskDart E₀.2} {s : DiskDart E₀.2 → β}
    {m : ℕ} {x : β} (h : At E₀ s (m + i) x) (hr : IsReroot E E₀ i r) (hm : m < E.1) : At E (s ∘ r) m x := by
  obtain ⟨a, ha, h⟩ := h
  have h1 := hr.2.2.2.2 m hm
  rw [P160.boundary_mod, ha] at h1
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h1
  exact ⟨b, hb, h⟩

end CriticalFK.P491.R

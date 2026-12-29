import CriticalFK.S48DefsLevel
import CriticalFK.P160Ring
import CriticalFK.P182Dict

/-! P489: darts of one disk. A function on darts is a function on vertices (`VF`) if it does not change around a vertex;
boundary darts are uncrossed; an uncrossed dart which is not on the boundary lies in a triangle with two crossed darts;
all darts are reached from the root. -/
noncomputable section
open Set Function
open scoped Classical
namespace CriticalFK.P489
open S03 P160

variable {p : ℕ}

/-- A function of the initial vertex of a dart. -/
def VF {X : Type*} (D : Disk p) (f : DiskDart D → X) : Prop := ∀ a, f (diskNext D a) = f (diskFlip D a)

theorem flip_flip (D : Disk p) (a : DiskDart D) : diskFlip D (diskFlip D a) = a := disk_flip_flip D a

/-- `a` lies on the outer face. -/
def Rim (D : Disk p) (a : DiskDart D) : Prop := ∃ i < p, boundaryDart D i = some a

theorem darts_pos {D : Disk p} (a : DiskDart D) : 0 < p := by
  rcases D with u | T
  · exact a.elim0
  · exact T.2.property.1

/-- The boundary dart number `i`. -/
def slot (D : Disk p) (hp : 0 < p) (i : ℕ) : DiskDart D := (boundary_exists hp D i).choose

theorem slot_spec (D : Disk p) (hp : 0 < p) (i : ℕ) : boundaryDart D i = some (slot D hp i) :=
  (boundary_exists hp D i).choose_spec

theorem slot_of {D : Disk p} (hp : 0 < p) {i : ℕ} {a : DiskDart D} (h : boundaryDart D i = some a) :
    slot D hp i = a := by
  rw [slot_spec D hp i] at h; exact Option.some.inj h

theorem slot_mod (D : Disk p) (hp : 0 < p) (i : ℕ) : slot D hp (i % p) = slot D hp i :=
  slot_of hp (by rw [boundary_mod, slot_spec])

theorem next_slot (D : Disk p) (hp : 0 < p) (i : ℕ) : diskNext D (slot D hp i) = slot D hp (i + 1) := by
  exact (slot_of hp (boundary_some (slot_spec D hp i)).2).symm

theorem slot_iterate (D : Disk p) (hp : 0 < p) (i : ℕ) : (diskNext D)^[i] (slot D hp 0) = slot D hp i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', ih, next_slot]

theorem rim_slot (D : Disk p) (hp : 0 < p) (i : ℕ) : Rim D (slot D hp i) :=
  ⟨i % p, Nat.mod_lt _ hp, by rw [boundary_mod, slot_spec]⟩

theorem rim_iff {D : Disk p} (hp : 0 < p) {a : DiskDart D} : Rim D a ↔ ∃ i < p, slot D hp i = a :=
  ⟨fun ⟨i, h, e⟩ => ⟨i, h, slot_of hp e⟩, fun ⟨i, h, e⟩ => ⟨i, h, by rw [slot_spec D hp, e]⟩⟩

theorem next_bijective (D : Disk p) : Bijective (diskNext D) := by
  rcases D with u | T
  · exact ⟨fun a => a.elim0, fun a => a.elim0⟩
  · exact (ST1.faceRotation _).bijective

theorem flip_bijective (D : Disk p) : Bijective (diskFlip D) :=
  (show Involutive (diskFlip D) from flip_flip D).bijective

theorem crossed_flip {D : Disk p} (a : DiskDart D) : diskCrossed D (diskFlip D a) ↔ diskCrossed D a := by
  rcases D with u | T
  · exact a.elim0
  · exact Iff.rfl

theorem vf_flip {X : Type*} {D : Disk p} {f : DiskDart D → X} (h : VF D f) (a : DiskDart D) :
    f (diskNext D (diskFlip D a)) = f a := by rw [h, flip_flip]

theorem vf_comp {X Y : Type*} {D : Disk p} {f : DiskDart D → X} (h : VF D f) (g : X → Y) :
    VF D (g ∘ f) := fun a => congrArg g (h a)

/-- Every function of the vertices factors through the vertex. -/
theorem vf_eq {X : Type} {D : S08.Filling} {f : DiskDart D.2 → X} (h : VF D.2 f) {a b : DiskDart D.2}
    (hab : S48.dartVertex D a = S48.dartVertex D b) : f a = f b := by
  obtain ⟨p, D⟩ := D
  rcases D with u | T
  · exact a.elim0
  · have key : ∀ x, f (diskNext (Sum.inr T) (diskFlip (Sum.inr T) x)) = f x := fun x => vf_flip h x
    obtain ⟨F, hF⟩ := vertex_lift (ST1.representative T.2.val).1.val
      f (fun x => by rw [← face_flip]; exact key x)
    have h1 := (hF a).symm.trans ((congrArg F hab).trans (hF b))
    exact h1

end CriticalFK.P489

namespace CriticalFK.P489
open S03 P160
variable {p : ℕ}

theorem not_rim {D : Disk p} {a : DiskDart D} : ¬ Rim D a ↔ ∀ k, boundaryDart D k ≠ some a := by
  constructor
  · intro h k hk
    exact h ⟨k % p, Nat.mod_lt _ (darts_pos a), by rw [boundary_mod, hk]⟩
  · rintro h ⟨i, _, hi⟩; exact h i hi

theorem rim_next {D : Disk p} {a : DiskDart D} : Rim D (diskNext D a) ↔ Rim D a := by
  constructor
  · intro h
    have hp := darts_pos a
    obtain ⟨i, hi, e⟩ := (rim_iff hp).1 h
    have h1 : slot D hp i = diskNext D (slot D hp (i + p - 1)) := by
      rw [next_slot, ← slot_mod D hp i, ← slot_mod D hp (i + p - 1 + 1), show i + p - 1 + 1 = i + p by omega,
        Nat.add_mod_right]
    rw [h1] at e
    rw [← (next_bijective D).1 e]; exact rim_slot D hp _
  · intro h
    have hp := darts_pos a
    obtain ⟨i, hi, e⟩ := (rim_iff hp).1 h
    rw [← e, next_slot]; exact rim_slot D hp _

theorem rim_cycle {T : PositiveDisk p} {a : ST1.Dart T.1} :
    Rim (.inr T : Disk p) a ↔ (P182.rawD T).f.SameCycle (P182.rawD T).r a := by
  rw [P182.sameCycle_iff_iterate]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, (P182.rawD_isDisk T).per.symm ▸ hi, Option.some.inj h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨i, (P182.rawD_isDisk T).per ▸ hi, congrArg some h⟩

theorem rim_uncrossed {D : Disk p} {a : DiskDart D} (h : Rim D a) : ¬ diskCrossed D a := by
  rcases D with u | T
  · exact a.elim0
  · exact (P182.rawD_isDisk T).bd a (rim_cycle.1 h)

/-- Three sides, exactly two of them crossed. -/
theorem inner_tri {D : Disk p} {a : DiskDart D} (h : ¬ Rim D a) :
    diskNext D (diskNext D (diskNext D a)) = a ∧
      ((diskCrossed D a ∧ diskCrossed D (diskNext D a) ∧ ¬ diskCrossed D (diskNext D (diskNext D a))) ∨
        (diskCrossed D a ∧ ¬ diskCrossed D (diskNext D a) ∧ diskCrossed D (diskNext D (diskNext D a))) ∨
        (¬ diskCrossed D a ∧ diskCrossed D (diskNext D a) ∧ diskCrossed D (diskNext D (diskNext D a)))) := by
  rcases D with u | T
  · exact a.elim0
  · exact (P182.rawD_isDisk T).tri a fun h' => h (rim_cycle.2 h')

theorem slot_inj {D : Disk p} (hp : 0 < p) {i j : ℕ} (hi : i < p) (hj : j < p) (h : slot D hp i = slot D hp j) :
    i = j := by
  rcases D with u | T
  · exact absurd u.2 (by omega)
  · have h1 : (P182.rawD T).f^[i] (P182.rawD T).r = (P182.rawD T).f^[j] (P182.rawD T).r := by
      have a := slot_spec (.inr T : Disk p) hp i
      have b := slot_spec (.inr T : Disk p) hp j
      rw [← h] at b; exact Option.some.inj (a.trans b.symm)
    have h2 := (P182.rawD_isDisk T).per
    rwa [iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [h2]; exact hi) (by rw [h2]; exact hj)] at h1

theorem connected {D : Disk p} {S : DiskDart D → Prop} (h0 : ∀ a, Rim D a → S a)
    (h1 : ∀ a, S a → S (diskNext D a)) (h2 : ∀ a, S a → S (diskFlip D a)) (a : DiskDart D) : S a := by
  rcases D with u | T
  · exact a.elim0
  · exact (P182.rawD_isDisk T).conn S (h0 _ (rim_cycle.2 (Equiv.Perm.SameCycle.refl _ _))) h1 h2 a

theorem no_darts {D : Disk p} (hp : p = 0) (a : DiskDart D) : False := by
  have := darts_pos a; omega

/-- `E` sits inside of `T`: the maps agree away from the boundary of `E`. -/
structure Emb (E T : S08.Filling) (u : DiskDart E.2 → DiskDart T.2) : Prop where
  inj : Injective u
  flip : ∀ a, diskFlip T.2 (u a) = u (diskFlip E.2 a)
  next : ∀ a, ¬ Rim E.2 a → diskNext T.2 (u a) = u (diskNext E.2 a)
  cross : ∀ a, diskCrossed T.2 (u a) ↔ diskCrossed E.2 a

theorem Emb.comp {E T D : S08.Filling} {u : DiskDart E.2 → DiskDart T.2} {v : DiskDart T.2 → DiskDart D.2}
    (hv : Emb T D v) (hu : Emb E T u) : Emb E D (v ∘ u) where
  inj := hv.inj.comp hu.inj
  flip a := by simp only [comp_apply, hv.flip, hu.flip]
  next a ha := by
    have h1 : ¬ Rim T.2 (u a) := by
      intro h
      have h2 : ¬ diskCrossed E.2 a := fun h3 => rim_uncrossed h ((hu.cross a).2 h3)
      have h4 : ¬ diskCrossed E.2 (diskNext E.2 a) := fun h3 =>
        rim_uncrossed (rim_next.2 h) (by rw [hu.next a ha]; exact (hu.cross _).2 h3)
      rcases (inner_tri ha).2 with h5 | h5 | h5
      exacts [h2 h5.1, h2 h5.1, h4 h5.2.1]
    simp only [comp_apply, hv.next _ h1, hu.next a ha]
  cross a := by simp only [comp_apply, hv.cross, hu.cross]
end CriticalFK.P489

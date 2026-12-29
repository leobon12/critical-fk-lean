import CriticalFK.P182Equiv
import CriticalFK.P160Ring
import CriticalFK.P71Disks
import CriticalFK.S48DefsFinite

/-! Elementary facts on the darts of one disk, the point disk included. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P487
open S03 Function

variable {p : ℕ} (D : Disk p)

instance : Finite (DiskDart D) := by
  cases D with
  | inl u => exact inferInstanceAs (Finite (Fin 0))
  | inr T => exact inferInstanceAs (Finite (ST1.Dart T.1))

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

theorem bd_exists (hp : 0 < p) (i : ℕ) : ∃ a, boundaryDart D i = some a :=
  P160.boundary_exists hp D i

theorem bd_iter {i : ℕ} {a : DiskDart D} (h : boundaryDart D i = some a) (k : ℕ) :
    boundaryDart D (i + k) = some ((diskNext D)^[k] a) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [iterate_succ_apply']; exact bd_next D ih

theorem bd_inj {i j : ℕ} (hi : i < p) (hj : j < p) (h : boundaryDart D i = boundaryDart D j) :
    i = j := by
  cases D with
  | inl u => exact absurd u.2 (by omega)
  | inr T =>
    have h1 : (P182.rawD T).f^[i] (P182.rawD T).r = (P182.rawD T).f^[j] (P182.rawD T).r :=
      Option.some.inj h
    have h2 := (P182.rawD_isDisk T).per
    rwa [iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [h2]; exact hi)
      (by rw [h2]; exact hj)] at h1

theorem crossed_iter {a : DiskDart D} (ha : diskCrossed D a) (k i : ℕ) :
    boundaryDart D i ≠ some ((diskNext D)^[k] a) := by
  cases D with
  | inl u => exact a.elim0
  | inr T =>
    intro h
    have h1 : (P182.rawD T).f^[i] (P182.rawD T).r = (P182.rawD T).f^[k] a := Option.some.inj h
    refine (P182.rawD_isDisk T).bd a ?_ ha
    refine (P182.sameCycle_iterate (P182.rawD T).f _ i).trans ?_
    rw [h1]
    exact (P182.sameCycle_iterate (P182.rawD T).f _ k).symm

theorem connected {S : DiskDart D → Prop} (h0 : ∀ a, boundaryDart D 0 = some a → S a)
    (h1 : ∀ a, S a → S (diskNext D a)) (h2 : ∀ a, S a → S (diskFlip D a)) (a : DiskDart D) :
    S a := by
  cases D with
  | inl u => exact a.elim0
  | inr T => exact (P182.rawD_isDisk T).conn S (h0 _ rfl) h1 h2 a

theorem card_dart : Nat.card (DiskDart D) = 3 * diskVolume D + p := by
  cases D with
  | inl u =>
    have : Nat.card (DiskDart (.inl u : Disk p)) = 0 := Nat.card_fin 0
    rw [this]; have := u.2; simp only [diskVolume]; omega
  | inr T =>
    have h := P71.disk_incidence T.2.property
    have h1 : Nat.card (ST1.Dart T.1) = 2 * (T.1 : ℕ) := P182.card_dart
    change Nat.card (ST1.Dart T.1) = _
    rw [h1, h]; simp only [diskVolume]; omega

/-- The vertex at the origin of a dart, as a function on the darts. -/
theorem vertex_step (a : DiskDart D) :
    S08.diskVertex D (diskNext D (diskFlip D a)) = S08.diskVertex D a := P160.disk_vertex_step D a

/-- A function which is constant along the vertex rotation is a function of the vertex. -/
theorem vertex_factor {β : Type} (v : DiskDart D → β)
    (h : ∀ a, v (diskNext D (diskFlip D a)) = v a) {a b : DiskDart D}
    (hab : S08.diskVertex D a = S08.diskVertex D b) : v a = v b := by
  obtain ⟨g, hg, -⟩ := P160.disk_lift D v (v a) h
  rw [← hg, ← hg, hab]

theorem dartVertex_eq (T : S08.Filling) (a : DiskDart T.2) :
    S48.dartVertex T a = S08.diskVertex T.2 a := by
  obtain ⟨p, D⟩ := T
  cases D <;> rfl

theorem bd_vertex {i : ℕ} {a : DiskDart D} (h : boundaryDart D i = some a) :
    S08.diskVertex D a = P160.boundaryVertex D i := (P160.boundary_some h).1

theorem bd_equal (i j : ℕ) :
    S09.boundaryEqual D i j ↔ P160.boundaryVertex D i = P160.boundaryVertex D j := by
  cases D with
  | inl u => exact iff_of_true trivial rfl
  | inr T =>
    simp only [S09.boundaryEqual, P160.boundaryVertex, ← Equiv.Perm.coe_pow]
    exact Iff.rfl

/-- A rooted isomorphism of disks is an equality. -/
theorem rigid {D D' : Disk p} (ψ : DiskDart D ≃ DiskDart D')
    (hf : ∀ a, ψ (diskFlip D a) = diskFlip D' (ψ a)) (hn : ∀ a, ψ (diskNext D a) = diskNext D' (ψ a))
    (hc : ∀ a, diskCrossed D a ↔ diskCrossed D' (ψ a))
    (h0 : (boundaryDart D 0).map ψ = boundaryDart D' 0) : D = D' := by
  cases D with
  | inl u =>
    cases D' with
    | inl v => exact congrArg Sum.inl (Subsingleton.elim u v)
    | inr T => have h1 := u.2; have h2 := T.2.property.1; omega
  | inr T =>
    cases D' with
    | inl v => have h1 := v.2; have h2 := T.2.property.1; omega
    | inr T' =>
      exact congrArg Sum.inr (P182.rawD_injective ⟨ψ, hn, hf, hc, Option.some.inj h0⟩)

/-- The loops as classes of crossed darts. -/
def loopRel (a b : {a // diskCrossed D a}) : Prop :=
  (∃ k, (diskNext D)^[k] a.val = b.val) ∨ diskFlip D a.val = b.val

theorem card_loops : diskLoops D = Nat.card (Quot (loopRel D)) := by
  cases D with
  | inl u =>
    have : IsEmpty (Quot (loopRel (.inl u : Disk p))) := ⟨fun q => by obtain ⟨a, -⟩ := q.exists_rep; exact a.1.elim0⟩
    rw [Nat.card_of_isEmpty]; rfl
  | inr T =>
    rw [← P182.rawD_loops]
    refine Nat.card_congr (Quot.congr (Equiv.refl _) fun a b => ?_)
    change ((P182.rawD T).f.SameCycle a.val b.val ∨ _) ↔ (∃ k, (P182.rawD T).f^[k] a.val = b.val) ∨ _
    rw [P182.sameCycle_iff_iterate]
    refine or_congr ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ?_⟩ Iff.rfl
    exact (P182.sameCycle_iff_iterate _ _ _).1 (h ▸ P182.sameCycle_iterate _ _ k)

end CriticalFK.P487

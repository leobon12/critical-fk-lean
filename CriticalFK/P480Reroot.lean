import CriticalFK.S48DefsFinite
import CriticalFK.P73Proofs
import CriticalFK.P84Unique
import CriticalFK.P84Laws

/-! P480: rerooting a finite disk at another boundary slot. -/
noncomputable section
open scoped Classical ENNReal
namespace CriticalFK.P480
open Equiv ST1 S03 P84 S48

/-- `E` is `E₀` rooted at the slot `i`. -/
def Rer (i : ℕ) (E E₀ : S08.Filling) : Prop := ∃ r, IsReroot E E₀ i r

def fWeight (D : S08.Filling) : ℝ≥0∞ := diskWeight X D.2

/-- The face rotation of a positive disk on its darts. -/
abbrev nu {k : ℕ} (T : PositiveDisk k) : Perm (Dart T.1) := faceRotation (representative T.2.val).1.val

theorem bd_inr {k : ℕ} (T : PositiveDisk k) (i : ℕ) :
    boundaryDart (.inr T) i = some ((nu T)^[i] (root T.1)) := rfl

theorem bd_period {k : ℕ} (T : PositiveDisk k) (i : ℕ) :
    boundaryDart (.inr T) (i % k) = boundaryDart (.inr T) i := by
  obtain ⟨c, h⟩ := disk_abs T
  have h1 := Function.iterate_mod_minimalPeriod_eq (f := nu T) (x := root T.1) (n := i)
  rw [h.per] at h1
  exact congrArg some h1

/-- An isomorphism of decorated disks preserves the weight, wherever the roots are. -/
theorem iso_weight {k : ℕ} (D E : Disk k) (e : DiskDart D ≃ DiskDart E)
    (h : Iso (dA D) (dP D) (diskCrossed D) (dA E) (dP E) (diskCrossed E) e) (x : ℝ) :
    diskWeight x D = diskWeight x E := by
  rcases D with u | D <;> rcases E with v | E
  · exact congrArg _ (congrArg Sum.inl (Subsingleton.elim u v))
  · exact (Nat.ne_of_gt E.2.property.1 u.2).elim
  · exact (Nat.ne_of_gt D.2.property.1 v.2).elim
  · have hc : 2 * (D.1 : ℕ) = 2 * (E.1 : ℕ) := by
      have := Fintype.card_congr (show Dart D.1 ≃ Dart E.1 from e)
      simpa [Dart, Nat.mul_comm] using this
    have hv := P73.disk_volume_perimeter (.inr D : Disk k)
    have hv' := P73.disk_volume_perimeter (.inr E : Disk k)
    have he : P73.diskEdges (.inr D : Disk k) = D.1 := rfl
    have he' : P73.diskEdges (.inr E : Disk k) = E.1 := rfl
    have h1 : diskVolume (.inr D : Disk k) = diskVolume (.inr E : Disk k) := by omega
    let e1 : P72.Enc (representative D.2.val) (dA (.inr E)) (dP (.inr E)) (diskCrossed (.inr E)) (e (root D.1)) :=
      ⟨e, h.flip, h.face, h.cross, rfl⟩
    let e2 : P72.Enc (representative E.2.val) (dA (.inr E)) (dP (.inr E)) (diskCrossed (.inr E)) (root E.1) :=
      ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, rfl⟩
    have h2 : diskLoops (.inr D : Disk k) = diskLoops (.inr E : Disk k) :=
      (P73.enc_loopCount e1).trans (P73.enc_loopCount e2).symm
    rw [diskWeight, diskWeight, h1, h2]

theorem rer_iso {i : ℕ} {E E₀ : S08.Filling} {r} (h : IsReroot E E₀ i r) :
    Iso (dA E.2) (dP E.2) (diskCrossed E.2) (dA E₀.2) (dP E₀.2) (diskCrossed E₀.2) r := by
  refine ⟨fun x => ?_, fun x => ?_, h.2.2.2.1⟩
  · rw [dA_apply, dA_apply]; exact h.2.1 x
  · rw [dP_apply, dP_apply]; exact h.2.2.1 x

theorem Rer.per {i : ℕ} {E E₀ : S08.Filling} (h : Rer i E E₀) : E.1 = E₀.1 := h.choose_spec.1

theorem Rer.weight {i : ℕ} {E E₀ : S08.Filling} (h : Rer i E E₀) : fWeight E = fWeight E₀ := by
  obtain ⟨r, hr⟩ := h
  have hi := rer_iso hr
  obtain ⟨k, E⟩ := E
  obtain ⟨k', E₀⟩ := E₀
  obtain rfl : k = k' := hr.1
  exact iso_weight E E₀ r hi X

/-- The reroot from a rooted isomorphism. -/
theorem rer_of {k i : ℕ} (D E : PositiveDisk k) (f : Dart D.1 ≃ Dart E.1)
    (h : Iso (edgeFlip D.1) (faceRotation (representative D.2.val).1.val) (dcr (representative D.2.val))
      (edgeFlip E.1) (faceRotation (representative E.2.val).1.val) (dcr (representative E.2.val)) f)
    (hr : f (root D.1) = (faceRotation (representative E.2.val).1.val)^[i] (root E.1)) :
    Rer i ⟨k, .inr D⟩ ⟨k, .inr E⟩ := by
  refine ⟨f, rfl, h.flip, h.face, h.cross, fun m _ => ?_⟩
  change (boundaryDart (.inr D) m).map f = boundaryDart (.inr E) ((m + i) % k)
  rw [bd_period, bd_inr, bd_inr]
  have hs : Function.Semiconj f (nu D) (nu E) := h.face
  refine congrArg some (((hs.iterate_right m).eq _).trans ?_)
  rw [Function.iterate_add_apply, hr]

theorem shift_abs {k : ℕ} {Y : Type} [Finite Y] {a p : Perm Y} {cr : Y → Prop} {r : Y} {c : Y → Bool}
    (h : ADisk k a p cr r c) (i : ℕ) : ADisk k a p cr (p^[i] r) c := by
  have hs : p.SameCycle r (p^[i] r) := ⟨i, by rw [zpow_natCast, Perm.coe_pow]⟩
  refine ⟨h.pos, h.invol, h.ne, h.conn, h.euler, h.col, ?_, fun x hx => h.bdc x (hs.trans hx),
    fun x hx => h.bdx x (hs.trans hx), fun x hx => h.tri x (fun hh => hx (hs.symm.trans hh))⟩
  rw [← P73.cycleSize_eq_period, ← P73.cycleSize_sameCycle p hs, P73.cycleSize_eq_period]
  exact h.per

theorem rer_exists (i : ℕ) (E₀ : S08.Filling) : ∃ E, Rer i E E₀ := by
  obtain ⟨k, u | T⟩ := E₀
  · exact ⟨⟨k, .inl u⟩, Equiv.refl _, rfl, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
      fun m hm => by have := u.2; change m < k at hm; omega⟩
  · obtain ⟨c, h⟩ := disk_abs T
    obtain ⟨D, f, hf, hr⟩ := realize_disk (shift_abs h i)
    exact ⟨⟨k, .inr D⟩, rer_of D T f hf hr⟩

theorem rer_source (i : ℕ) (E : S08.Filling) : ∃ E₀, Rer i E E₀ := by
  obtain ⟨k, u | T⟩ := E
  · exact ⟨⟨k, .inl u⟩, Equiv.refl _, rfl, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
      fun m hm => by have := u.2; change m < k at hm; omega⟩
  · obtain ⟨c, h⟩ := disk_abs T
    have hk := h.pos
    obtain ⟨D, f, hf, hr⟩ := realize_disk (shift_abs h (k - i % k))
    refine ⟨⟨k, .inr D⟩, rer_of T D f.symm hf.symm ?_⟩
    have hs : Function.Semiconj f (faceRotation (representative D.2.val).1.val)
      (faceRotation (representative T.2.val).1.val) := hf.face
    rw [Equiv.symm_apply_eq, (hs.iterate_right i).eq, hr, ← Function.iterate_add_apply]
    have hm : (i + (k - i % k)) % k = 0 := by
      have h1 := Nat.mod_lt i hk
      have h2 := Nat.div_add_mod i k
      rw [show i + (k - i % k) = k * (i / k + 1) by rw [Nat.mul_add]; omega]
      exact Nat.mul_mod_right _ _
    have h3 := bd_period T (i + (k - i % k))
    rw [hm, bd_inr, bd_inr] at h3
    exact Option.some.inj h3

theorem Rer.right_unique {i : ℕ} {E E₀ E₁ : S08.Filling} (h : Rer i E E₀) (h' : Rer i E E₁) : E₀ = E₁ := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := h'
  have h1 := rer_iso hr
  have h2 := rer_iso hs
  obtain ⟨k, E⟩ := E
  obtain ⟨k₀, E₀⟩ := E₀
  obtain ⟨k₁, E₁⟩ := E₁
  obtain rfl : k = k₀ := hr.1
  obtain rfl : k = k₁ := hs.1
  refine congrArg (Sigma.mk k) (disk_unique E₀ E₁ (r.symm.trans s) (h1.symm.trans h2) fun hk => ?_)
  have h3 := hr.2.2.2.2 0 hk
  have h4 := hs.2.2.2.2 0 hk
  rcases disk_cases E with ⟨h0, -⟩ | ⟨a, c, -, hb⟩
  · omega
  · rw [hb 0] at h3 h4
    refine ⟨_, r a, s a, h3.symm, h4.symm, ?_⟩
    simp

theorem Rer.left_unique {i : ℕ} {E E' E₀ : S08.Filling} (h : Rer i E E₀) (h' : Rer i E' E₀) : E = E' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := h'
  have h1 := rer_iso hr
  have h2 := rer_iso hs
  obtain ⟨k, E⟩ := E
  obtain ⟨k₀, E₀⟩ := E₀
  obtain ⟨k₁, E'⟩ := E'
  obtain rfl : k = k₀ := hr.1
  obtain rfl : k₁ = k := hs.1
  refine congrArg (Sigma.mk _) (disk_unique E E' (r.trans s.symm) (h1.trans h2.symm) fun hk => ?_)
  have h3 := hr.2.2.2.2 0 hk
  have h4 := hs.2.2.2.2 0 hk
  rcases disk_cases E with ⟨h0, -⟩ | ⟨a, c, -, hb⟩
  · omega
  · rcases disk_cases E' with ⟨h0, -⟩ | ⟨a', c', -, hb'⟩
    · omega
    · rw [hb 0] at h3
      rw [hb' 0] at h4
      refine ⟨0, a, a', hb 0, hb' 0, ?_⟩
      have h5 : r a = s a' := Option.some.inj (h3.trans h4.symm)
      simp [h5]

end CriticalFK.P480

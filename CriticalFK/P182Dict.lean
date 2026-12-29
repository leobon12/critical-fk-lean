import CriticalFK.P182Label
import CriticalFK.P72Quot

/-! The disks of S03 with positive perimeter are the isomorphism classes of rooted disks. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P182
open ST1 S03 P73 Equiv Function

section
variable {n : ℕ+} (T : Decorated n)

theorem filter_three (A : Dart n → Prop) (x y z : Dart n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (({x, y, z} : Finset (Dart n)).filter A).card = 2 ↔
      ((A x ∧ A y ∧ ¬ A z) ∨ (A x ∧ ¬ A y ∧ A z) ∨ (¬ A x ∧ A y ∧ A z)) := by
  rw [Finset.card_filter, Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton]
  by_cases h1 : A x <;> by_cases h2 : A y <;> by_cases h3 : A z <;> simp [h1, h2, h3]

theorem face_three (a : Dart n) (h : faceDegree T.1 (faceOf T.1 a) = 3) :
    faceDarts T.1 (faceOf T.1 a) =
      {a, faceRotation T.1.val a, faceRotation T.1.val (faceRotation T.1.val a)} ∧
    a ≠ faceRotation T.1.val a ∧ a ≠ faceRotation T.1.val (faceRotation T.1.val a) ∧
    faceRotation T.1.val a ≠ faceRotation T.1.val (faceRotation T.1.val a) := by
  have hp := (faceDegree_eq_period T.1 a).symm.trans h
  have hn : ∀ i j, i < 3 → j < 3 → i ≠ j →
      (faceRotation T.1.val)^[i] a ≠ (faceRotation T.1.val)^[j] a :=
    fun i j hi hj => iterate_ne_at_period _ a (hp ▸ hi) (hp ▸ hj)
  refine ⟨?_, hn 0 1 (by omega) (by omega) (by omega), hn 0 2 (by omega) (by omega) (by omega),
    hn 1 2 (by omega) (by omega) (by omega)⟩
  ext b
  rw [P71.mem_faceDarts, eq_comm, face_eq_iff_sameCycle, sameCycle_iff_iterate, hp]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩

theorem tri_iff (a : Dart n) :
    (faceDegree T.1 (faceOf T.1 a) = 3 ∧ crossedDegree T (faceOf T.1 a) = 2) ↔
      Tri (rawOf T).f (rawOf T).A a := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4, h5, h6⟩ := face_three T a h1
    refine ⟨?_, ?_⟩
    · have := face_iterate_degree T.1 a
      rw [h1] at this; exact this
    · unfold crossedDegree at h2
      rw [h3] at h2
      exact (filter_three (fun a => a.1 ∈ T.2) _ _ _ h4 h5 h6).mp (by convert h2)
  · rintro ⟨h1, h2⟩
    have h3 : faceDegree T.1 (faceOf T.1 a) = 3 := by
      rw [faceDegree_eq_period]
      have hp : IsPeriodicPt (faceRotation T.1.val) 3 a := h1
      rcases (Nat.dvd_prime Nat.prime_three).mp hp.minimalPeriod_dvd with h | h
      · exfalso
        have h4 : (rawOf T).f a = a := minimalPeriod_eq_one_iff_isFixedPt.mp h
        rw [h4, h4] at h2
        tauto
      · exact h
    refine ⟨h3, ?_⟩
    obtain ⟨h4, h5, h6, h7⟩ := face_three T a h3
    unfold crossedDegree
    rw [h4]
    have := (filter_three (fun a => a.1 ∈ T.2) _ _ _ h5 h6 h7).mpr h2
    convert this

theorem isDisk_iff (p : ℕ) : S03.IsDisk p T ↔ (rawOf T).IsDisk p := by
  have hface : ∀ a, faceOf T.1 a = faceOf T.1 (root n) ↔ (rawOf T).f.SameCycle (rawOf T).r a :=
    fun a => eq_comm.trans (face_eq_iff_sameCycle T.1 _ _)
  have hcross : crossedDegree T (faceOf T.1 (root n)) = 0 ↔
      ∀ a, (rawOf T).f.SameCycle (rawOf T).r a → ¬ (rawOf T).A a := by
    unfold crossedDegree
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    refine forall_congr' fun a => ?_
    rw [P71.mem_faceDarts, hface]; rfl
  have hrot : ∀ c : Dart n → Bool, (∀ a, c ((rawOf T).v a) = c a) ↔ ∀ a, c (T.1.val a) = c a := by
    intro c
    rw [rawOf_v]
    constructor
    · intro h a
      have : c (T.1.val.symm (T.1.val a)) = _ := h (T.1.val a)
      rw [Equiv.symm_apply_apply] at this; exact this.symm
    · intro h a
      have := h (T.1.val.symm a)
      rw [Equiv.apply_symm_apply] at this; exact this.symm
  constructor
  · rintro ⟨h0, h1, h2, h3, c, ⟨hc1, hc2⟩, hc3⟩
    refine ⟨(conn_iff _ T.1.val rfl rfl).mpr T.1.property.1, ?_, ?_, hcross.mp h2, ?_,
      c, (hrot c).mpr hc1, hc2, hc3 _ ((P71.mem_faceDarts _ _ _).mpr rfl)⟩
    · have := T.1.property.2
      rw [rawOf_v, cycleCount_inv, card_dart]
      change 2 * (cycleCount (faceRotation T.1.val) + _) = _
      rw [cycleCount_vertexCount, cycleCount_vertexCount]; omega
    · exact (faceDegree_eq_period T.1 _).symm.trans h1
    · intro a ha
      exact (tri_iff T a).mp (h3 _ fun h => ha ((hface a).mp h))
  · intro h
    obtain ⟨c, hc⟩ := h.col
    refine ⟨h.per ▸ period_pos _ _, (faceDegree_eq_period T.1 _).trans h.per, hcross.mpr h.bd, ?_,
      c, ⟨(hrot c).mp hc.1, hc.2.1⟩, ?_⟩
    · intro f hf
      induction f using Quot.ind with
      | mk a => exact (tri_iff T a).mpr (h.tri a fun h => hf ((hface a).mpr h))
    · intro a ha
      obtain ⟨k, -, rfl⟩ := (sameCycle_iff_iterate _ _ _).mp ((hface a).mp ((P71.mem_faceDarts _ _ _).mp ha))
      exact Raw.color_boundary _ h hc k

theorem rawOf_vol : (rawOf T).vol = Fintype.card (Face T.1.val) - 1 := by
  unfold Raw.vol
  change cycleCount (faceRotation T.1.val) - 1 = _
  rw [cycleCount_vertexCount]; rfl

theorem rawOf_loops : (rawOf T).loops = loopCount T := by
  unfold Raw.loops loopCount
  rw [← Nat.card_eq_fintype_card]
  let r : {a : Dart n // a.1 ∈ T.2} → {a : Dart n // a.1 ∈ T.2} → Prop := fun a b =>
    faceOf T.1 a.val = faceOf T.1 b.val ∨ edgeFlip n a.val = b.val
  refine ((Nat.card_congr (P72.compEquiv r)).trans
    (Nat.card_congr (Quot.congr (Equiv.refl _) fun a b => ?_))).symm
  exact or_congr (face_eq_iff_sameCycle T.1 _ _) Iff.rfl

theorem iso_isom {T U : Decorated n} (i : (rawOf T).Iso (rawOf U)) : Isom T U := by
  refine ⟨i.ψ, i.r, i.e, fun a => ?_, i.A⟩
  have := i.v (T.1.val a)
  rw [rawOf_v, rawOf_v] at this
  change i.ψ (T.1.val.symm (T.1.val a)) = U.1.val.symm (i.ψ (T.1.val a)) at this
  rw [Equiv.symm_apply_apply] at this
  rw [this, Equiv.apply_symm_apply]

theorem isom_iso {T U : Decorated n} (h : Isom T U) : Nonempty ((rawOf T).Iso (rawOf U)) := by
  obtain ⟨p, hr, he, hv, ha⟩ := h
  exact ⟨⟨p, fun a => P71.face_comm p he hv a, he, ha, hr⟩⟩
end

/-- The rooted map of a disk with positive perimeter. -/
def rawD {p : ℕ} (D : PositiveDisk p) : Raw (Dart D.1) := rawOf (representative D.2.val)

theorem rawD_isDisk {p : ℕ} (D : PositiveDisk p) : (rawD D).IsDisk p :=
  (isDisk_iff _ p).mp D.2.property
theorem rawD_vol {p : ℕ} (D : PositiveDisk p) : (rawD D).vol = diskVolume (.inr D : Disk p) :=
  rawOf_vol _
theorem rawD_loops {p : ℕ} (D : PositiveDisk p) : (rawD D).loops = diskLoops (.inr D : Disk p) :=
  rawOf_loops _

theorem rawD_beq {p : ℕ} (D : PositiveDisk p) (s t : ℕ) :
    (rawD D).beq s t ↔ S09.boundaryEqual (.inr D : Disk p) s t := by
  unfold Raw.beq
  rw [rawD, rawOf_v, Perm.sameCycle_inv, ← permGraph_reachable_iff, ← SimpleGraph.ConnectedComponent.eq]
  simp only [← Perm.coe_pow]
  rfl

theorem rawD_injective {p : ℕ} {D E : PositiveDisk p} (i : (rawD D).Iso (rawD E)) : D = E := by
  obtain ⟨n, T, hT⟩ := D
  obtain ⟨m, U, hU⟩ := E
  have h := Nat.card_congr i.ψ
  rw [card_dart, card_dart] at h
  obtain rfl : n = m := PNat.eq (by change 2 * (n : ℕ) = 2 * (m : ℕ) at h; omega)
  have h1 : Isom (representative T) (representative U) := iso_isom i
  obtain rfl : T = U := (Quotient.out_eq T).symm.trans ((Quotient.sound h1).trans (Quotient.out_eq U))
  rfl

theorem rawD_surjective {p : ℕ} {X : Type} [Finite X] (M : Raw X) (h : M.IsDisk p) :
    ∃ D : PositiveDisk p, Nonempty (M.Iso (rawD D)) := by
  let T : ST1.F (size M) := Quotient.mk (mapSetoid _) (labDec M h)
  have h1 : Isom (labDec M h) (representative T) :=
    isom_symm (Quotient.exact (Quotient.out_eq T))
  obtain ⟨i⟩ := isom_iso h1
  have i' := (labDecIso M h).symm.trans i
  exact ⟨⟨size M, T, (isDisk_iff _ p).mpr (i'.isDisk h)⟩, ⟨i'⟩⟩
end CriticalFK.P182

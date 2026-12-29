import CriticalFK.P72Glue
import CriticalFK.P72Leaf
import CriticalFK.P70Permutations
import CriticalFK.S03WitnessIncidence
import CriticalFK.S03StatementsCombinatorics

/-! The bijection between nontrivial disks of perimeter two and rooted maps with
an occupied root. -/
noncomputable section
open scoped Classical
open Finset
namespace CriticalFK.P72
open ST1 S03

/-- The side of the root triangle to be slit is monochromatic. -/
def Unc (S : ColoredSphere) : Prop :=
  (base (representative S.2.val)).1 ∉ (representative S.2.val).2

def SRel (D : Disk 2) (S : ColoredSphere) : Prop :=
  ∃ (m : ℕ+) (T : {T : ST1.F m // IsDisk 2 (representative T)}),
    D = .inr ⟨m, T⟩ ∧ Nonempty (SlitEnc (representative T.val) (representative S.2.val))

theorem rep_injective {n : ℕ+} {M N : ST1.F n} (h : Isom (representative M) (representative N)) :
    M = N := by
  rw [← Quotient.out_eq M, ← Quotient.out_eq N]; exact Quotient.sound h

theorem srel_slit (S : ColoredSphere) (hb : Unc S) : ∃ D, SRel D S := by
  obtain ⟨T, ⟨E⟩⟩ := exists_slit (m := up S.1) (representative S.2.val) hb rfl
  obtain ⟨E'⟩ := enc_representative E
  exact ⟨.inr ⟨up S.1, Quotient.mk _ T, disk_of_sphere E' S.2.property hb⟩, _, _, rfl, ⟨E'⟩⟩

theorem srel_glue (D : Disk 2) (hv : 0 < diskVolume D) : ∃ S, Unc S ∧ SRel D S := by
  rcases D with ⟨_, h⟩ | ⟨m, T⟩
  · exact absurd h (by norm_num)
  · change 0 < Fintype.card (Face (representative T.val).1.val) - 1 at hv
    obtain ⟨l, S, ⟨E⟩⟩ := exists_glue T.property (by omega)
    obtain ⟨h1, h2⟩ := sphere_of_disk E T.property
    exact ⟨⟨l, S, h1⟩, h2, m, T, rfl, ⟨E⟩⟩

theorem srel_disk_unique {D D' : Disk 2} {S : ColoredSphere} (h : SRel D S) (h' : SRel D' S) :
    D = D' := by
  obtain ⟨m, T, rfl, ⟨E⟩⟩ := h
  obtain ⟨m', T', rfl, ⟨E'⟩⟩ := h'
  obtain rfl : m = m' := PNat.eq ((slit_size E).trans (slit_size E').symm)
  have : T = T' := Subtype.ext (rep_injective (E.isom E'))
  rw [this]

theorem srel_sphere_unique {D : Disk 2} {S S' : ColoredSphere} (h : SRel D S) (h' : SRel D S') :
    S = S' := by
  obtain ⟨m, T, rfl, ⟨E⟩⟩ := h
  obtain ⟨m', T', hD, ⟨E'⟩⟩ := h'
  have hs := Sum.inr.inj hD
  obtain rfl : m = m' := congrArg Sigma.fst hs
  obtain rfl : T = T' := eq_of_heq (Sigma.mk.inj hs).2
  obtain ⟨l, S⟩ := S
  obtain ⟨l', S'⟩ := S'
  obtain rfl : l = l' := PNat.eq (by
    have h1 := slit_size E; have h2 := slit_size E'
    change (m : ℕ) = (l : ℕ) + 1 at h1; change (m : ℕ) = (l' : ℕ) + 1 at h2; omega)
  have : S = S' := Subtype.ext (rep_injective (glue_unique E E'))
  rw [this]

theorem srel_volume {D : Disk 2} {S : ColoredSphere} (h : SRel D S) :
    diskVolume D = sphereVolume S := by
  obtain ⟨m, T, rfl, ⟨E⟩⟩ := h
  change Fintype.card (Face (representative T.val).1.val) - 1 = _
  rw [slit_volume E]; rfl

theorem srel_loops {D : Disk 2} {S : ColoredSphere} (h : SRel D S) (hb : Unc S) :
    diskLoops D = sphereLoops S := by
  obtain ⟨m, T, rfl, ⟨E⟩⟩ := h
  exact slit_loops E hb

/-- Triangles: three darts in every face, so the number of faces is even. -/
theorem sphere_volume_even (S : ColoredSphere) : ∃ n : ℕ+, sphereVolume S = 2 * (n : ℕ) := by
  obtain ⟨l, S, hS⟩ := S
  change ∃ n : ℕ+, Fintype.card (Face (representative S).1.val) = 2 * (n : ℕ)
  have h1 := Finset.card_eq_sum_card_fiberwise (f := faceOf (representative S).1)
    (s := (univ : Finset (Dart l))) (t := univ) (fun _ _ => mem_univ _)
  have h2 : ∀ f : Face (representative S).1.val,
      (univ.filter (fun a => faceOf (representative S).1 a = f)).card = 3 := fun f => (hS.1 f).1
  simp only [h2, sum_const, card_univ, smul_eq_mul] at h1
  have h3 : Fintype.card (Dart l) = 2 * (l : ℕ) := by simp [Dart, mul_comm]
  rw [h3] at h1
  have hl := l.pos
  exact ⟨⟨Fintype.card (Face (representative S).1.val) / 2, by omega⟩, by
    change _ = 2 * (Fintype.card (Face (representative S).1.val) / 2); omega⟩

/-- Under Tutte's correspondence the side before the root is blue and
monochromatic exactly when the root edge is occupied. -/
theorem occupied_iff {n : ℕ+} {M : Decorated n} {S : ColoredSphere} (h : TutteRelation M S) :
    (root n).1 ∈ M.2 ↔ Unc S := by
  obtain ⟨e, -, hn, hc, hr⟩ := h
  have hb := hn (base (representative S.2.val))
  have h1 : faceRotation (representative S.2.val).1.val (base (representative S.2.val)) =
      root S.1 := base_next _
  rw [h1, hr] at hb
  unfold Unc
  rw [hc]
  have key : P70.firstFlag M (root n, false) ↔ (root n).1 ∈ M.2 := by simp [P70.firstFlag]
  rw [← key]
  cases hx : e (base (representative S.2.val)) with
  | inl t =>
    refine iff_of_false ?_ (fun h => h ⟨t, rfl⟩)
    rw [hx] at hb
    by_cases ht : P70.firstFlag M t
    · rw [P70.tutteNext_first M t ht] at hb
      rw [Sum.inl.inj hb, P70.firstFlag_seam]; exact fun h => h ht
    · rw [P70.tutteNext_second M t ht] at hb; cases hb
  | inr q =>
    refine iff_of_true ?_ (by rintro ⟨t, ht⟩; cases ht)
    rw [hx] at hb
    rw [show (root n, false) = triangleFlag M q from Sum.inl.inj hb]
    exact P70.triangleFlag_first M q

/-- First clause of E3.2. -/
theorem exists_bijection (ht : CriticalFK.S03.U3_tutte) :
    ∃ e : {D : Disk 2 // 0 < diskVolume D} ≃
      (Σ n : ℕ+, {M : ST1.F n // (ST1.root n).1 ∈ (ST1.representative M).2}),
    ∀ D, diskVolume D.val = 2*((e D).1 : ℕ) ∧
      diskLoops D.val = ST1.ell (ST1.representative (e D).2.val).1.val
        (ST1.representative (e D).2.val).2 := by
  choose t htr using ht.1
  choose sl hsl using fun S : {S : ColoredSphere // Unc S} => srel_slit S.1 S.2
  have hvol : ∀ S, 0 < diskVolume (sl S) := fun S => by
    obtain ⟨n, hn⟩ := sphere_volume_even S.1
    rw [srel_volume (hsl S), hn]; have := n.pos; omega
  let a : {S : ColoredSphere // Unc S} → {D : Disk 2 // 0 < diskVolume D} :=
    fun S => ⟨sl S, hvol S⟩
  have ha : Function.Bijective a := by
    constructor
    · intro S S' h
      have h1 : sl S = sl S' := congrArg Subtype.val h
      exact Subtype.ext (srel_sphere_unique (hsl S) (h1 ▸ hsl S'))
    · rintro ⟨D, hD⟩
      obtain ⟨S, hS, hDS⟩ := srel_glue D hD
      exact ⟨⟨S, hS⟩, Subtype.ext (srel_disk_unique (hsl ⟨S, hS⟩) hDS)⟩
  let b : (Σ n : ℕ+, {M : ST1.F n // (ST1.root n).1 ∈ (ST1.representative M).2}) →
      {S : ColoredSphere // Unc S} :=
    fun M => ⟨(t M.1 M.2.1).val, (occupied_iff (htr M.1 M.2.1).1).1 M.2.2⟩
  have hb : Function.Bijective b := by
    constructor
    · rintro ⟨n, M, hM⟩ ⟨n', M', hM'⟩ h
      have h1 : (t n M).val = (t n' M').val := congrArg Subtype.val h
      obtain rfl : n = n' := PNat.eq (by
        have h2 := (t n M).property; have h3 := (t n' M').property
        rw [h1, h3] at h2; omega)
      obtain rfl : M = M' := (t n).injective (Subtype.ext h1)
      rfl
    · rintro ⟨S, hS⟩
      obtain ⟨n, hn⟩ := sphere_volume_even S
      obtain ⟨M, hM⟩ := (t n).surjective ⟨S, hn⟩
      have h1 : (t n M).val = S := congrArg Subtype.val hM
      exact ⟨⟨n, M, (occupied_iff (htr n M).1).2 (h1 ▸ hS)⟩, Subtype.ext h1⟩
  let E := (Equiv.ofBijective b hb).trans (Equiv.ofBijective a ha)
  refine ⟨E.symm, fun D => ?_⟩
  obtain ⟨M, rfl⟩ := E.surjective D
  rw [Equiv.symm_apply_apply]
  have h1 : SRel (E M).val (t M.1 M.2.1).val := hsl (b M)
  exact ⟨(srel_volume h1).trans (t M.1 M.2.1).property,
    (srel_loops h1 (b M).2).trans (htr M.1 M.2.1).2⟩

/-! The bridge-only disk. -/
theorem dart_one (a : Dart 1) : a = root 1 ∨ a = edgeFlip 1 (root 1) := by
  revert a; decide

theorem isom_one {x y : Decorated 1} (h : Isom x y) : x = y := by
  obtain ⟨p, hr, hf, hv, ha⟩ := h
  have hp : ∀ a, p a = a := by
    intro a
    rcases dart_one a with rfl | rfl
    · exact hr
    · rw [hf, hr]
  refine Prod.ext (Subtype.ext (Equiv.ext fun a => ?_)) (Finset.ext fun i => ?_)
  · have := hv a; rwa [hp, hp] at this
  · have := ha (i, false); rwa [hp] at this

theorem bridge_rep : representative (Quotient.mk (mapSetoid 1) bridgeEmpty) = bridgeEmpty :=
  isom_one (Quotient.exact (Quotient.out_eq (Quotient.mk (mapSetoid 1) bridgeEmpty)))

def bridgeDisk : Disk 2 :=
  .inr ⟨1, Quotient.mk _ bridgeEmpty, by rw [bridge_rep]; exact zero_triangle_bridge⟩

/-- A disk of perimeter two whose only face is the root face. -/
theorem disk_volume_zero {m : ℕ+} {T : Decorated m} (hT : IsDisk 2 T)
    (hv : Fintype.card (Face T.1.val) ≤ 1) : m = 1 ∧ T.2 = ∅ ∧
      faceRotation T.1.val (root m) = edgeFlip m (root m) := by
  obtain ⟨hab, -, h3, hac, hbc⟩ := disk_root_face hT
  have hs := Fintype.card_le_one_iff_subsingleton.1 hv
  have hall : ∀ x, x = root m ∨ x = faceRotation T.1.val (root m) := fun x =>
    (h3 x).1 (Subsingleton.elim _ _)
  have hfl : faceRotation T.1.val (root m) = edgeFlip m (root m) :=
    ((hall (edgeFlip m (root m))).resolve_left (flip_ne _)).symm
  refine ⟨?_, ?_, hfl⟩
  · have h4 : (univ : Finset (Dart m)) ⊆ {root m, faceRotation T.1.val (root m)} := fun x _ => by
      rw [mem_insert, mem_singleton]; exact hall x
    have h5 := card_le_card h4
    rw [card_pair hab.symm] at h5
    have h6 : (univ : Finset (Dart m)).card = 2 * (m : ℕ) := by simp [Dart, mul_comm]
    have := m.pos
    exact PNat.eq (by change (m : ℕ) = 1; omega)
  · refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
    rcases hall (i, false) with h | h
    · exact hac (by rw [← h]; exact hi)
    · exact hbc (by rw [← h]; exact hi)

theorem bridgeDisk_faces : Fintype.card (Face bridgeEmpty.1.val) = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨faceOf bridgeEmpty.1 (root 1), fun f => ?_⟩
  by_contra h
  have h1 := zero_triangle_bridge.2.2.2.1 f h
  have h2 : crossedDegree bridgeEmpty f = 0 := by simp [crossedDegree, bridgeEmpty]
  omega

theorem bridgeDisk_volume : diskVolume bridgeDisk = 0 := by
  change Fintype.card (Face (representative (Quotient.mk (mapSetoid 1) bridgeEmpty)).1.val) - 1 = 0
  rw [bridge_rep, bridgeDisk_faces]

theorem loops_empty {m : ℕ+} {T : Decorated m} (h : T.2 = ∅) : loopCount T = 0 := by
  unfold loopCount TriangleLoop
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun c => ?_⟩
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v => exact Finset.notMem_empty _ (h ▸ v.2 : v.1.1 ∈ (∅ : Finset (Edge m)))

theorem volume_zero_unique {D : Disk 2} (h : diskVolume D = 0) :
    D = bridgeDisk ∧ diskLoops D = 0 := by
  rcases D with ⟨_, h2⟩ | ⟨m, T⟩
  · exact absurd h2 (by norm_num)
  · change Fintype.card (Face (representative T.val).1.val) - 1 = 0 at h
    obtain ⟨rfl, h2, h3⟩ := disk_volume_zero T.property (by omega)
    have hB := disk_volume_zero zero_triangle_bridge bridgeDisk_faces.le
    refine ⟨?_, loops_empty h2⟩
    have hT : representative T.val = bridgeEmpty := by
      refine Prod.ext (Subtype.ext (Equiv.ext fun a => ?_)) (h2.trans hB.2.1.symm)
      have hrot : ∀ (U : Decorated 1), faceRotation U.1.val (root 1) = edgeFlip 1 (root 1) →
          faceRotation U.1.val (edgeFlip 1 (root 1)) = root 1 := by
        intro U hU
        rcases dart_one (faceRotation U.1.val (edgeFlip 1 (root 1))) with h | h
        · exact h
        · exact absurd ((faceRotation U.1.val).injective (h.trans hU.symm)) (flip_ne _)
      have hval : ∀ (U : Decorated 1), faceRotation U.1.val (root 1) = edgeFlip 1 (root 1) →
          ∀ a, U.1.val a = a := by
        intro U hU a
        rcases dart_one a with rfl | rfl
        · have := rot_face U.1.val (edgeFlip 1 (root 1))
          rwa [hrot U hU, flip_flip] at this
        · have := rot_face U.1.val (root 1)
          rwa [hU] at this
      rw [hval _ h3, hval _ hB.2.2]
    have : T = ⟨Quotient.mk _ bridgeEmpty, by rw [bridge_rep]; exact zero_triangle_bridge⟩ := by
      apply Subtype.ext
      change T.val = Quotient.mk _ bridgeEmpty
      rw [← hT]; exact (Quotient.out_eq _).symm
    rw [this]; rfl
end CriticalFK.P72

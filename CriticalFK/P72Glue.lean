import CriticalFK.P72Transfer

/-! Existence and uniqueness for slitting a sphere and for gluing a nontrivial
disk of perimeter two. -/
noncomputable section
open scoped Classical
open Finset
namespace CriticalFK.P72
open ST1 S03

section
variable {m l : ℕ+}

theorem exists_slit (S : Decorated l) (hb : (base S).1 ∉ S.2) (hm : (m : ℕ) = l + 1) :
    ∃ T : Decorated m, Nonempty (SlitEnc T S) := by
  have hp := flip_proper l
  refine realize _ _ _ _ (slitFlip_proper hp).inv (slitFlip_proper hp).ne ?_ ?_ ?_
  · rintro (x | b)
    · rcases slit_cases (g := base S) hp x with rfl | rfl | h1
      · rw [slitFlip_self hp]; exact iff_of_false id hb
      · rw [slitFlip_other hp]
        refine iff_of_false id ?_
        change (edgeFlip l (base S)).1 ∉ S.2; rw [flip_apply]; exact hb
      · rw [h1]; change (edgeFlip l x).1 ∈ S.2 ↔ x.1 ∈ S.2; rw [flip_apply]
    · cases b
      · rw [slitFlip_false hp]; exact iff_of_false hb id
      · rw [slitFlip_true]
        refine iff_of_false ?_ id
        change (edgeFlip l (base S)).1 ∉ S.2; rw [flip_apply]; exact hb
  · simp [Dart, hm]; ring
  · rw [hm]
    exact (slit_planar _ hp _).2 ((planar_transfer S.1.val (edgeFlip l) (faceRotation S.1.val)
      (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)).1 S.1.property)

/-- Abstract slit data can be replaced by a labelled map which encodes it. -/
theorem slitEnc_of {D : Type} {T : Decorated m} {S : Decorated l} {φ ν : Equiv.Perm D} {g : D}
    {P : D → Prop} (hφ : Proper φ)
    (E : Enc T (slitFlip φ g) (slitNext ν) (Sum.elim P (fun _ => False)) (.inr false))
    (F : Enc S φ ν P (ν g)) : Nonempty (SlitEnc T S) := by
  have hp := flip_proper l
  have hg : F.e (base S) = g := by
    apply ν.injective; rw [← F.face, base_next, F.root]
  let M : Dart l ⊕ Bool ≃ D ⊕ Bool := Equiv.sumCongr F.e (Equiv.refl Bool)
  have M1 : ∀ x, M (.inl x) = .inl (F.e x) := fun _ => rfl
  have M2 : ∀ b, M (.inr b) = .inr b := fun _ => rfl
  have hF : ∀ y, M (SF S y) = slitFlip φ g (M y) := by
    rintro (x | b)
    · by_cases h1 : x = base S
      · subst h1; rw [slitFlip_self hp, M1, M2, hg, slitFlip_self hφ]
      · by_cases h2 : x = edgeFlip l (base S)
        · subst h2; rw [slitFlip_other hp, M1, M2, F.flip, hg, slitFlip_other hφ]
        · rw [slitFlip_ne flip_flip h1 h2, M1, M1, F.flip, slitFlip_ne hφ.inv]
          · exact fun h => h1 (F.e.injective (h.trans hg.symm))
          · exact fun h => h2 (F.e.injective (h.trans
              ((congrArg φ hg.symm).trans (F.flip _).symm)))
    · cases b
      · rw [slitFlip_false hp, M1, M2, hg, slitFlip_false hφ]
      · rw [slitFlip_true, M1, M2, F.flip, hg, slitFlip_true]
  have hN : ∀ y, M (SN S y) = slitNext ν (M y) := by
    rintro (x | b)
    · rw [slitNext_inl, M1, M1, slitNext_inl, F.face]
    · cases b
      · rw [slitNext_false, M2, M2, slitNext_false]
      · rw [slitNext_true, M2, M2, slitNext_true]
  have hP : ∀ y, SP S y ↔ Sum.elim P (fun _ => False) (M y) := by
    rintro (x | b)
    · exact F.crossed x
    · exact Iff.rfl
  refine ⟨⟨E.e.trans M.symm, fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩⟩
  · apply M.injective
    rw [hF]; simp only [Equiv.trans_apply, Equiv.apply_symm_apply]; exact E.flip x
  · apply M.injective
    rw [hN]; simp only [Equiv.trans_apply, Equiv.apply_symm_apply]; exact E.face x
  · rw [E.crossed, hP]; simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  · apply M.injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]; exact E.root

/-- The two occurrences of the slit edge on the root face. -/
theorem disk_root_face {T : Decorated m} (hT : IsDisk 2 T) :
    faceRotation T.1.val (root m) ≠ root m ∧
    faceRotation T.1.val (faceRotation T.1.val (root m)) = root m ∧
    (∀ x, faceOf T.1 x = faceOf T.1 (root m) ↔
      x = root m ∨ x = faceRotation T.1.val (root m)) ∧
    (root m).1 ∉ T.2 ∧ (faceRotation T.1.val (root m)).1 ∉ T.2 := by
  have hd : (faceDarts T.1 (faceOf T.1 (root m))).card = 2 := hT.2.1
  have h1 : faceRotation T.1.val (root m) ≠ root m := by
    intro h
    have hs : faceDarts T.1 (faceOf T.1 (root m)) ⊆ {root m} := fun x hx => by
      rw [mem_singleton]; exact face_fixed T.1 h ((mem_faceDarts _ _ _).1 hx)
    have := card_le_card hs
    rw [hd, card_singleton] at this; omega
  have hs : ({root m, faceRotation T.1.val (root m)} : Finset (Dart m)) =
      faceDarts T.1 (faceOf T.1 (root m)) := by
    refine eq_of_subset_of_card_le ?_ (by rw [hd, card_pair h1.symm])
    intro x hx
    rw [mem_faceDarts]
    rcases mem_insert.1 hx with rfl | hx
    · rfl
    · rw [mem_singleton.1 hx, face_step]
  have h3 : ∀ x, faceOf T.1 x = faceOf T.1 (root m) ↔
      x = root m ∨ x = faceRotation T.1.val (root m) := by
    intro x; rw [← mem_faceDarts, ← hs, mem_insert, mem_singleton]
  have h0 : ∀ x, faceOf T.1 x = faceOf T.1 (root m) → x.1 ∉ T.2 := by
    intro x hx hc
    have h4 := card_eq_zero.1 hT.2.2.1
    exact Finset.notMem_empty x (h4 ▸ mem_filter.2 ⟨(mem_faceDarts _ _ _).2 hx, hc⟩)
  refine ⟨h1, ?_, h3, h0 _ rfl, h0 _ (face_step _ _)⟩
  rcases (h3 _).1 ((face_step T.1 _).trans (face_step T.1 _)) with h | h
  · exact h
  · exact absurd ((faceRotation T.1.val).injective h) h1

/-- If both sides of the root edge are the root face, there is no triangle. -/
theorem disk_nontrivial {T : Decorated m} (hT : IsDisk 2 T)
    (hv : 1 < Fintype.card (Face T.1.val)) :
    edgeFlip m (root m) ≠ faceRotation T.1.val (root m) := by
  intro h
  obtain ⟨-, h2, h3, -, -⟩ := disk_root_face hT
  have hall : ∀ x, x = root m ∨ x = edgeFlip m (root m) := by
    intro x
    have hx := reachable_eqvGen _ (T.1.property.1 x (root m))
    have key : ∀ a b, Relation.EqvGen (crel T.1.val univ) a b →
        ((a = root m ∨ a = edgeFlip m (root m)) ↔ (b = root m ∨ b = edgeFlip m (root m))) := by
      have s1 : T.1.val (root m) = root m := by
        have := rot_face T.1.val (edgeFlip m (root m))
        rwa [flip_flip, h, h2] at this
      have s2 : T.1.val (edgeFlip m (root m)) = edgeFlip m (root m) := by
        have := rot_face T.1.val (root m)
        rwa [← h] at this
      intro a b hab
      induction hab with
      | rel a b hr =>
        rcases hr with rfl | ⟨_, rfl⟩
        · constructor
          · rintro (rfl | rfl)
            · exact Or.inl s1
            · exact Or.inr s2
          · rintro (h | h)
            · exact Or.inl (T.1.val.injective (h.trans s1.symm))
            · exact Or.inr (T.1.val.injective (h.trans s2.symm))
        · constructor
          · rintro (rfl | rfl)
            · exact Or.inr rfl
            · exact Or.inl (flip_flip _)
          · rintro (h | h)
            · exact Or.inr (by rw [← h, flip_flip])
            · exact Or.inl ((edgeFlip m).injective h)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (key x _ hx).2 (Or.inl rfl)
  have : Subsingleton (Face T.1.val) := by
    have hf : ∀ f : Face T.1.val, f = faceOf T.1 (root m) := by
      intro f
      induction f using SimpleGraph.ConnectedComponent.ind with
      | h v => exact (h3 v).2 (by rw [← h]; exact hall v)
    exact ⟨fun a b => (hf a).trans (hf b).symm⟩
  have := Fintype.card_le_one_iff_subsingleton.2 this
  omega

theorem exists_glue {T : Decorated m} (hT : IsDisk 2 T)
    (hv : 1 < Fintype.card (Face T.1.val)) :
    ∃ (l : ℕ+) (S : ST1.F l), Nonempty (SlitEnc T (representative S)) := by
  obtain ⟨hab, hba, -, hac, hbc⟩ := disk_root_face hT
  have hfl := disk_nontrivial hT hv
  set a := root m with ha
  set b := faceRotation T.1.val a with hb
  have hfl' : edgeFlip m b ≠ a := fun h => hfl (by rw [← h, flip_flip])
  let D := {x : Dart m // x ≠ a ∧ x ≠ b}
  let ν : Equiv.Perm D := (faceRotation T.1.val).subtypePerm (p := fun x => x ≠ a ∧ x ≠ b) (by
    intro x
    have e1 : faceRotation T.1.val x = b ↔ x = a := (faceRotation T.1.val).injective.eq_iff
    have e2 : faceRotation T.1.val x = a ↔ x = b := by
      rw [← (faceRotation T.1.val).injective.eq_iff (a := x), hba]
    simp only [ne_eq, e1, e2]; exact and_comm)
  let ga : D := ⟨edgeFlip m a, flip_ne a, hfl⟩
  let gb : D := ⟨edgeFlip m b, hfl', flip_ne b⟩
  have hgab : ga ≠ gb := fun h => hab ((edgeFlip m).injective (congrArg Subtype.val h)).symm
  let φf : D → D := fun x => if h1 : x = ga then gb else if h2 : x = gb then ga else
    ⟨edgeFlip m x.1, fun h => h1 (Subtype.ext (by
      exact (flip_flip x.1).symm.trans (congrArg (edgeFlip m) h))), fun h => h2 (Subtype.ext (by
      exact (flip_flip x.1).symm.trans (congrArg (edgeFlip m) h)))⟩
  have f1 : φf ga = gb := dite_eq_left rfl
  have f2 : φf gb = ga := by simp only [φf, hgab.symm, dite_false, dite_true]
  have f3 : ∀ x, x ≠ ga → x ≠ gb → (φf x).1 = edgeFlip m x.1 := by
    intro x h1 h2; simp only [φf, h1, h2, dite_false]
  have f4 : ∀ x, x ≠ ga → x ≠ gb → φf x ≠ ga ∧ φf x ≠ gb := by
    intro x h1 h2
    constructor
    · intro h; apply x.2.1
      have := congrArg Subtype.val h
      rw [f3 x h1 h2] at this; exact (edgeFlip m).injective this
    · intro h; apply x.2.2
      have := congrArg Subtype.val h
      rw [f3 x h1 h2] at this; exact (edgeFlip m).injective this
  have finv : Function.Involutive φf := by
    intro x
    by_cases h1 : x = ga
    · rw [h1, f1, f2]
    · by_cases h2 : x = gb
      · rw [h2, f2, f1]
      · obtain ⟨h3, h4⟩ := f4 x h1 h2
        apply Subtype.ext; rw [f3 _ h3 h4, f3 x h1 h2, flip_flip]
  let φ : Equiv.Perm D := finv.toPerm
  have g1 : φ ga = gb := f1
  have hφ : Proper φ := ⟨finv, fun x => by
    change φf x ≠ x
    by_cases h1 : x = ga
    · rw [h1, f1]; exact hgab.symm
    · by_cases h2 : x = gb
      · rw [h2, f2]; exact hgab
      · intro h; exact flip_ne x.1 (by rw [← f3 x h1 h2, h])⟩
  let P : D → Prop := fun x => x.1.1 ∈ T.2
  have Pga : ¬ P ga := by change (edgeFlip m a).1 ∉ T.2; rw [flip_apply]; exact hac
  have Pgb : ¬ P gb := by change (edgeFlip m b).1 ∉ T.2; rw [flip_apply]; exact hbc
  have hP : ∀ x, P (φ x) ↔ P x := by
    intro x
    change P (φf x) ↔ P x
    by_cases h1 : x = ga
    · rw [h1, f1]; exact iff_of_false Pgb Pga
    · by_cases h2 : x = gb
      · rw [h2, f2]; exact iff_of_false Pga Pgb
      · change (φf x).1.1 ∈ T.2 ↔ _; rw [f3 x h1 h2, flip_apply]
  let e : D ⊕ Bool ≃ Dart m :=
    { toFun := fun y => match y with | .inl x => x.1 | .inr false => a | .inr true => b
      invFun := fun x => if h : x ≠ a ∧ x ≠ b then .inl ⟨x, h⟩ else .inr (decide (x = b))
      left_inv := by
        rintro (x | c)
        · exact dite_eq_left x.2
        · cases c
          · simp [hab.symm]
          · simp
      right_inv := by
        intro x
        by_cases h : x ≠ a ∧ x ≠ b
        · simp only [dite_eq_left h]
        · simp only [dite_eq_right h]
          by_cases h2 : x = b
          · simp [h2]
          · have : x = a := by by_contra h3; exact h ⟨h3, h2⟩
            simp [this, hab.symm] }
  have e1 : ∀ x, e (.inl x) = x.1 := fun _ => rfl
  have e2 : e (.inr false) = a := rfl
  have e3 : e (.inr true) = b := rfl
  have hF : ∀ y, edgeFlip m (e y) = e (slitFlip φ ga y) := by
    rintro (x | c)
    · by_cases h1 : x = ga
      · rw [h1, slitFlip_self hφ, e1, e2]; exact flip_flip a
      · by_cases h2 : x = gb
        · rw [h2, ← g1, slitFlip_other hφ, e3, e1, g1]; exact flip_flip b
        · rw [slitFlip_ne hφ.inv h1 (by rw [g1]; exact h2), e1, e1]; exact (f3 x h1 h2).symm
    · cases c
      · rw [slitFlip_false hφ]; rfl
      · rw [slitFlip_true, g1]; rfl
  have hN : ∀ y, faceRotation T.1.val (e y) = e (slitNext ν y) := by
    rintro (x | c)
    · rfl
    · cases c
      · rw [slitNext_false]; rfl
      · rw [slitNext_true]; exact hba
  let E : Enc T (slitFlip φ ga) (slitNext ν) (Sum.elim P (fun _ => False)) (.inr false) :=
    { e := e.symm
      flip := fun x => by rw [Equiv.symm_apply_eq, ← hF, Equiv.apply_symm_apply]
      face := fun x => by rw [Equiv.symm_apply_eq, ← hN, Equiv.apply_symm_apply]
      crossed := fun x => by
        obtain ⟨y, rfl⟩ := e.surjective x
        rw [Equiv.symm_apply_apply]
        rcases y with x | c
        · exact Iff.rfl
        · cases c
          · exact iff_of_false hac id
          · exact iff_of_false hbc id
      root := (Equiv.symm_apply_eq e).2 rfl }
  have hcard : Fintype.card D + 2 = 2 * (m : ℕ) := by
    have := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_bool] at this
    rw [this]; simp [Dart]; ring
  have hD : 0 < Fintype.card D := Fintype.card_pos_iff.2 ⟨ga⟩
  let l : ℕ+ := ⟨(m : ℕ) - 1, by omega⟩
  have hl : (m : ℕ) = (l : ℕ) + 1 := by change (m : ℕ) = (m : ℕ) - 1 + 1; omega
  have hpl : APlanar φ ν l := (slit_planar ν hφ (g := ga) _).1 (hl ▸ E.planar)
  obtain ⟨S, ⟨F⟩⟩ := realize (m := l) φ ν P (ν ga) hφ.inv hφ.ne hP (by omega) hpl
  obtain ⟨F'⟩ := enc_representative F
  exact ⟨l, Quotient.mk _ S, slitEnc_of hφ E F'⟩

/-- The glued sphere is unique up to rooted isomorphism. -/
theorem glue_unique {T : Decorated m} {S S' : Decorated l} (E : SlitEnc T S) (E' : SlitEnc T S') :
    Isom S S' := by
  have hp := flip_proper l
  let q : Dart l ⊕ Bool ≃ Dart l ⊕ Bool := E.e.symm.trans E'.e
  have qF : ∀ y, q (SF S y) = SF S' (q y) := by
    intro y; obtain ⟨a, rfl⟩ := E.e.surjective y
    simp only [q, Equiv.trans_apply, ← E.flip, Equiv.symm_apply_apply, E'.flip]
  have qN : ∀ y, q (SN S y) = SN S' (q y) := by
    intro y; obtain ⟨a, rfl⟩ := E.e.surjective y
    simp only [q, Equiv.trans_apply, ← E.face, Equiv.symm_apply_apply, E'.face]
  have qP : ∀ y, SP S y ↔ SP S' (q y) := by
    intro y; obtain ⟨a, rfl⟩ := E.e.surjective y
    simp only [q, Equiv.trans_apply, ← E.crossed, Equiv.symm_apply_apply, ← E'.crossed]
  have q0 : q (.inr false) = .inr false := by
    have h : E.e.symm (.inr false) = root m := (Equiv.symm_apply_eq _).2 E.root.symm
    exact (congrArg E'.e h).trans E'.root
  have q1 : q (.inr true) = .inr true := by
    have := qN (.inr false); rwa [q0, slitNext_false, slitNext_false] at this
  have hq : ∀ x, ∃ y, q (.inl x) = .inl y := by
    intro x
    cases h : q (.inl x) with
    | inl y => exact ⟨y, rfl⟩
    | inr b =>
      cases b
      · cases q.injective (h.trans q0.symm)
      · cases q.injective (h.trans q1.symm)
  choose pf hpf using hq
  have hinj : Function.Injective pf := fun x y h =>
    Sum.inl.inj (q.injective ((hpf x).trans ((congrArg Sum.inl h).trans (hpf y).symm)))
  let p : Equiv.Perm (Dart l) := Equiv.ofBijective pf (Finite.injective_iff_bijective.1 hinj)
  have hpq : ∀ x, q (.inl x) = .inl (p x) := hpf
  have hbase : p (base S) = base S' := by
    have := qF (.inr false)
    rw [q0, slitFlip_false hp, slitFlip_false hp, hpq] at this; exact Sum.inl.inj this
  have hbase' : p (edgeFlip l (base S)) = edgeFlip l (base S') := by
    have := qF (.inr true)
    rw [q1, slitFlip_true, slitFlip_true, hpq] at this; exact Sum.inl.inj this
  have hn : ∀ x, p (faceRotation S.1.val x) = faceRotation S'.1.val (p x) := by
    intro x
    have := qN (.inl x)
    rw [slitNext_inl, hpq, hpq, slitNext_inl] at this; exact Sum.inl.inj this
  refine isom_of_equiv p ?_ ?_ hn ?_
  · have h := hn (base S)
    rwa [base_next, hbase, base_next] at h
  · intro x
    by_cases h1 : x = base S
    · rw [h1, hbase', hbase]
    · by_cases h2 : x = edgeFlip l (base S)
      · rw [h2, hbase', flip_flip, flip_flip, hbase]
      · have := qF (.inl x)
        rw [slitFlip_ne flip_flip h1 h2, hpq, hpq, slitFlip_ne flip_flip] at this
        · exact Sum.inl.inj this
        · rw [← hbase, p.injective.ne_iff]; exact h1
        · rw [← hbase', p.injective.ne_iff]; exact h2
  · intro x
    have := qP (.inl x); rw [hpq] at this; exact this
end
end CriticalFK.P72

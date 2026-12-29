import CriticalFK.P84Realize

/-! Triangles, boundary faces and colorings: the ST1 predicates in terms of the
occurrence permutations, and the abstract disks and spheres. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv ST1 S03 RingData

theorem mem_faceDarts {e : ℕ+} (M : PlanarMap e) (a b : Dart e) :
    b ∈ faceDarts M (faceOf M a) ↔ (faceRotation M.val).SameCycle a b := by
  simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [eq_comm]
  exact P73.face_eq_iff_sameCycle M a b

theorem tri_darts {e : ℕ+} (M : PlanarMap e) (a : Dart e)
    (h : faceRotation M.val (faceRotation M.val (faceRotation M.val a)) = a) :
    faceDarts M (faceOf M a) =
      {a, faceRotation M.val a, faceRotation M.val (faceRotation M.val a)} := by
  ext b
  rw [mem_faceDarts]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hs
    have := sameCycle_inv (faceRotation M.val) (fun b => b = a ∨ b = faceRotation M.val a ∨
      b = faceRotation M.val (faceRotation M.val a)) (fun x => by
        apply propext
        constructor
        · rintro (h' | h' | h')
          · right; right; apply (faceRotation M.val).injective; rw [h', h]
          · left; exact (faceRotation M.val).injective h'
          · right; left; exact (faceRotation M.val).injective h'
        · rintro (rfl | rfl | rfl)
          · right; left; rfl
          · right; right; rfl
          · left; exact h) hs
    exact this.mp (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact .rfl
    · exact Perm.SameCycle.apply_right .rfl
    · exact Perm.SameCycle.apply_right (Perm.SameCycle.apply_right .rfl)

theorem two_of (P Q S : Prop) [Decidable P] [Decidable Q] [Decidable S] :
    ((if P then 1 else 0) + ((if Q then 1 else 0) + (if S then 1 else 0)) = 2) ↔
      ((¬ P ∧ Q ∧ S) ∨ (P ∧ ¬ Q ∧ S) ∨ (P ∧ Q ∧ ¬ S)) := by
  by_cases h1 : P <;> by_cases h2 : Q <;> by_cases h3 : S <;> simp [h1, h2, h3]

theorem tri_iff {e : ℕ+} (T : Decorated e) (a : Dart e) :
    (faceDegree T.1 (faceOf T.1 a) = 3 ∧ crossedDegree T (faceOf T.1 a) = 2) ↔
      Tri (faceRotation T.1.val) (dcr T) a := by
  set p := faceRotation T.1.val with hp
  have hcard : p (p (p a)) = a → p a ≠ a →
      faceDegree T.1 (faceOf T.1 a) = 3 ∧ (crossedDegree T (faceOf T.1 a) =
        (if dcr T a then 1 else 0) + ((if dcr T (p a) then 1 else 0) +
          (if dcr T (p (p a)) then 1 else 0))) := by
    intro h1 h2
    have h3 : p (p a) ≠ p a := fun h => h2 (p.injective h)
    have h4 : p (p a) ≠ a := fun h => h2 (by rw [h] at h1; exact h1)
    have hd := tri_darts T.1 a h1
    constructor
    · unfold faceDegree
      rw [hd]
      simp [← hp, h2.symm, h3.symm, h4.symm]
    · unfold crossedDegree
      rw [hd, Finset.card_filter, Finset.sum_insert (by simp [← hp, h2.symm, h4.symm]),
        Finset.sum_insert (by simp [← hp, h3.symm]), Finset.sum_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : Function.minimalPeriod p a = 3 := by rw [← h1, P73.faceDegree_eq_period]
    have h4 : p (p (p a)) = a := by
      have := Function.iterate_minimalPeriod (f := p) (x := a)
      rw [h3] at this; exact this
    have h5 : p a ≠ a := by
      intro h
      have := Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (show Function.IsFixedPt p a from h)
      omega
    refine ⟨h4, h5, ?_⟩
    exact (two_of _ _ _).mp ((hcard h4 h5).2.symm.trans h2)
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := hcard h1 h2
    exact ⟨h4, h5.trans ((two_of _ _ _).mpr h3)⟩

/-- Colorings in terms of the face rotation. -/
def Col {X : Type} (a p : X → X) (cr : X → Prop) (c : X → Bool) : Prop :=
  (∀ x, c (a x) = c (p x)) ∧ ∀ x, cr x ↔ c x ≠ c (a x)

theorem coloring_iff {e : ℕ+} (T : Decorated e) (c : Dart e → Bool) :
    IsColoring T c ↔ Col (edgeFlip e) (faceRotation T.1.val) (dcr T) c := by
  have h : ∀ y, T.1.val (faceRotation T.1.val y) = edgeFlip e y :=
    fun y => T.1.val.apply_symm_apply _
  refine and_congr ⟨fun hc x => ?_, fun hc x => ?_⟩ Iff.rfl
  · rw [← h, hc]
  · obtain ⟨y, rfl⟩ := (faceRotation T.1.val).surjective x
    rw [h, hc]

theorem Col.cross_flip {X : Type} {a p : X → X} {cr : X → Prop} {c : X → Bool}
    (h : Col a p cr c) (hi : ∀ x, a (a x) = x) (x : X) : cr (a x) ↔ cr x := by
  rw [h.2, h.2, hi, ne_comm]

/-- An abstract disk with `k` boundary occurrences; color true on the boundary. -/
structure ADisk (k : ℕ) {X : Type} [Finite X] (a p : Perm X) (cr : X → Prop) (r : X) (c : X → Bool) : Prop where
  pos : 0 < k
  invol : ∀ x, a (a x) = x
  ne : ∀ x, a x ≠ x
  conn : Conn a p
  euler : 2 * (cyc p + cyc (rot a p)) = Nat.card X + 4
  col : Col a p cr c
  per : Function.minimalPeriod p r = k
  bdc : ∀ x, p.SameCycle r x → c x = true
  bdx : ∀ x, p.SameCycle r x → ¬ cr x
  tri : ∀ x, ¬ p.SameCycle r x → Tri p cr x

theorem isDisk_iff {e : ℕ+} (k : ℕ) (T : Decorated e) : IsDisk k T ↔
    ∃ c, ADisk k (edgeFlip e) (faceRotation T.1.val) (dcr T) (root e) c := by
  have hinv : ∀ x, edgeFlip e (edgeFlip e x) = x := by intro x; simp [P70.edgeFlip_apply]
  have hne : ∀ x, edgeFlip e x ≠ x := by
    intro x h
    have := congrArg Prod.snd h
    rw [P70.edgeFlip_apply] at this
    exact Bool.not_ne_self _ this
  have hface : ∀ x, faceOf T.1 x ≠ faceOf T.1 (root e) ↔
      ¬ (faceRotation T.1.val).SameCycle (root e) x := by
    intro x
    rw [ne_comm, ne_eq, P73.face_eq_iff_sameCycle]
  have hzero : crossedDegree T (faceOf T.1 (root e)) = 0 ↔
      ∀ x, (faceRotation T.1.val).SameCycle (root e) x → ¬ dcr T x := by
    unfold crossedDegree
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact forall_congr' fun x => by rw [mem_faceDarts]
  constructor
  · rintro ⟨h0, h1, h2, h3, c, hc, hb⟩
    refine ⟨c, h0, hinv, hne, planar_conn T.1, planar_euler T.1, (coloring_iff T c).mp hc,
      by rw [← P73.faceDegree_eq_period, h1], fun x hx => hb x ((mem_faceDarts _ _ _).mpr hx),
      hzero.mp h2, fun x hx => (tri_iff T x).mp (h3 _ ((hface x).mpr hx))⟩
  · rintro ⟨c, h⟩
    refine ⟨h.pos, by rw [P73.faceDegree_eq_period]; exact h.per, hzero.mpr h.bdx, ?_, c,
      (coloring_iff T c).mpr h.col, fun x hx => h.bdc x ((mem_faceDarts _ _ _).mp hx)⟩
    intro f hf
    obtain ⟨x, rfl⟩ := Quot.exists_rep f
    exact (tri_iff T x).mpr (h.tri x ((hface x).mp hf))

theorem sameCycle_iso {X Z : Type} [Finite X] [Finite Z] {p : Perm X} {p' : Perm Z} (f : X ≃ Z)
    (h : ∀ x, f (p x) = p' (f x)) (x y : X) : p.SameCycle x y ↔ p'.SameCycle (f x) (f y) := by
  have h' : ∀ z, f.symm (p' z) = p (f.symm z) := by
    intro z; apply f.injective; rw [h]; simp
  constructor
  · intro hs
    exact (P73.cycleClass_eq_iff _ _ _).mp (sameCycle_inv p (fun x => P73.cycleClass p' (f x))
      (fun x => by simp only [h, P73.cycleClass_step]) hs)
  · intro hs
    have := (P73.cycleClass_eq_iff _ _ _).mp (sameCycle_inv p' (fun x => P73.cycleClass p (f.symm x))
      (fun x => by simp only [h', P73.cycleClass_step]) hs)
    simpa using this

theorem period_iso {X Z : Type} {p : X → X} {p' : Z → Z} (f : X ≃ Z)
    (h : ∀ x, f (p x) = p' (f x)) (x : X) :
    Function.minimalPeriod p' (f x) = Function.minimalPeriod p x := by
  have hs : Function.Semiconj f p p' := h
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  change p'^[n] (f x) = f x ↔ p^[n] x = x
  rw [← (hs.iterate_right n).eq x, f.injective.eq_iff]

theorem ADisk.iso {k : ℕ} {X Z : Type} [Finite X] [Finite Z] {a p : Perm X} {cr : X → Prop} {r : X}
    {c : X → Bool} {a' p' : Perm Z} {cr' : Z → Prop} (h : ADisk k a p cr r c) (f : X ≃ Z)
    (hf : Iso a p cr a' p' cr' f) : ADisk k a' p' cr' (f r) (fun z => c (f.symm z)) := by
  have hs := hf.symm
  have hsc : ∀ z, p'.SameCycle (f r) z ↔ p.SameCycle r (f.symm z) := by
    intro z
    rw [sameCycle_iso f hf.face r (f.symm z), Equiv.apply_symm_apply]
  refine ⟨h.pos, fun z => ?_, fun z hz => ?_, orbS_congr f hf.flip hf.face h.conn, ?_, ⟨?_, ?_⟩,
    (period_iso f hf.face r).trans h.per, fun z hz => h.bdc _ ((hsc z).mp hz),
    fun z hz hc => h.bdx _ ((hsc z).mp hz) ((hs.cross z).mp hc),
    fun z hz => ?_⟩
  · apply f.symm.injective; rw [hs.flip, hs.flip, h.invol]
  · exact h.ne (f.symm z) (by rw [← hs.flip, hz])
  · rw [← cyc_conj p p' f hf.face, ← cyc_conj (rot a p) (rot a' p') f (rot_conj f hf.flip hf.face),
      ← Nat.card_congr f]
    exact h.euler
  · intro z; dsimp only; rw [hs.flip, hs.face, h.col.1]
  · intro z; dsimp only; rw [hs.cross, h.col.2, hs.flip]
  · have := h.tri _ (fun hh => hz ((hsc z).mpr hh))
    rw [Tri.map f f.injective hf.face hf.cross, Equiv.apply_symm_apply] at this
    exact this

/-- Occurrence data of a positive disk. -/
theorem disk_abs {k : ℕ} (D : PositiveDisk k) : ∃ c, ADisk k (edgeFlip D.1)
    (faceRotation (representative D.2.val).1.val) (dcr (representative D.2.val)) (root D.1) c :=
  (isDisk_iff k _).mp D.2.property

theorem realize_disk {k : ℕ} {X : Type} [Finite X] {a p : Perm X} {cr : X → Prop} {r : X}
    {c : X → Bool} (h : ADisk k a p cr r c) : ∃ (D : PositiveDisk k) (f : Dart D.1 ≃ X),
      Iso (edgeFlip D.1) (faceRotation (representative D.2.val).1.val) (dcr (representative D.2.val))
        a p cr f ∧ f (root D.1) = r := by
  obtain ⟨e, T, f, hf, hr⟩ := realize a p cr r h.invol h.ne h.conn h.euler
    (h.col.cross_flip h.invol)
  have hd := h.iso f.symm hf.symm
  have hr' : f.symm r = root e := by rw [← hr]; simp
  rw [hr'] at hd
  exact ⟨⟨e, T, (isDisk_iff k _).mpr ⟨_, hd⟩⟩, f, hf, hr⟩

theorem disk_ext {k : ℕ} (D D' : PositiveDisk k) (f : Dart D.1 ≃ Dart D'.1)
    (h : Iso (edgeFlip D.1) (faceRotation (representative D.2.val).1.val)
      (dcr (representative D.2.val)) (edgeFlip D'.1)
      (faceRotation (representative D'.2.val).1.val) (dcr (representative D'.2.val)) f)
    (hr : f (root D.1) = root D'.1) : D = D' := by
  obtain ⟨e, T, hT⟩ := D
  obtain ⟨e', T', hT'⟩ := D'
  have := class_ext T T' f h hr
  cases this
  rfl

/-- An abstract colored sphere, rooted at a crossed side from true to false. -/
structure ASphere {X : Type} [Finite X] (a p : Perm X) (cr : X → Prop) (r : X) (c : X → Bool) :
    Prop where
  invol : ∀ x, a (a x) = x
  ne : ∀ x, a x ≠ x
  conn : Conn a p
  euler : 2 * (cyc p + cyc (rot a p)) = Nat.card X + 4
  col : Col a p cr c
  tri : ∀ x, Tri p cr x
  root_true : c r = true
  root_false : c (a r) = false

theorem sphere_abs (T : ColoredSphere) : ∃ c, ASphere (edgeFlip T.1)
    (faceRotation (representative T.2.val).1.val) (dcr (representative T.2.val)) (root T.1) c := by
  obtain ⟨h3, c, hc, h1, h2⟩ := T.2.property
  refine ⟨c, fun x => by simp [P70.edgeFlip_apply], fun x h => ?_, planar_conn _, planar_euler _,
    (coloring_iff _ c).mp hc, fun x => (tri_iff _ x).mp (h3 _), h1, h2⟩
  have := congrArg Prod.snd h
  rw [P70.edgeFlip_apply] at this
  exact Bool.not_ne_self _ this

theorem realize_sphere {X : Type} [Finite X] {a p : Perm X} {cr : X → Prop} {r : X}
    {c : X → Bool} (h : ASphere a p cr r c) : ∃ (T : ColoredSphere) (f : Dart T.1 ≃ X),
      Iso (edgeFlip T.1) (faceRotation (representative T.2.val).1.val)
        (dcr (representative T.2.val)) a p cr f ∧ f (root T.1) = r := by
  obtain ⟨e, T, f, hf, hr⟩ := realize a p cr r h.invol h.ne h.conn h.euler
    (h.col.cross_flip h.invol)
  have hT : IsColoredSphere (representative T) := by
    refine ⟨fun g => ?_, fun d => c (f d), (coloring_iff _ _).mpr ⟨fun d => ?_, fun d => ?_⟩, ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := Quot.exists_rep g
      refine (tri_iff _ x).mpr ?_
      rw [Tri.map f f.injective hf.face hf.cross]
      exact h.tri _
    · dsimp only; rw [hf.flip, hf.face, h.col.1]
    · dsimp only; rw [hf.cross, h.col.2, hf.flip]
    · dsimp only; rw [hr, h.root_true]
    · dsimp only; rw [hf.flip, hr, h.root_false]
  exact ⟨⟨e, T, hT⟩, f, hf, hr⟩

theorem sphere_ext (T T' : ColoredSphere) (f : Dart T.1 ≃ Dart T'.1)
    (h : Iso (edgeFlip T.1) (faceRotation (representative T.2.val).1.val)
      (dcr (representative T.2.val)) (edgeFlip T'.1)
      (faceRotation (representative T'.2.val).1.val) (dcr (representative T'.2.val)) f)
    (hr : f (root T.1) = root T'.1) : T = T' := by
  obtain ⟨e, T, hT⟩ := T
  obtain ⟨e', T', hT'⟩ := T'
  have := class_ext T T' f h hr
  cases this
  rfl

#print axioms realize_disk
#print axioms realize_sphere
end CriticalFK.P84

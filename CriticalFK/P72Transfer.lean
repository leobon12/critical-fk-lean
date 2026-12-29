import CriticalFK.P72Slit
import CriticalFK.S03DefsDisks

/-! Face degrees, colors, volumes and loops under the slit. -/
noncomputable section
open scoped Classical
open Finset
namespace CriticalFK.P72
open ST1 S03

theorem flip_proper (n : ℕ+) : Proper (edgeFlip n) := ⟨flip_flip, flip_ne⟩

theorem faceOf_eq {n : ℕ+} (M : PlanarMap n) (x y : Dart n) : faceOf M x = faceOf M y ↔
    Quot.mk (step (faceRotation M.val)) x = Quot.mk (step (faceRotation M.val)) y := by
  unfold faceOf
  rw [SimpleGraph.ConnectedComponent.eq]
  exact reachable_iff_quot _ x y

theorem face_step {n : ℕ+} (M : PlanarMap n) (x : Dart n) :
    faceOf M (faceRotation M.val x) = faceOf M x :=
  (faceOf_eq M _ _).2 (Quot.sound (r := step (faceRotation M.val)) rfl).symm

theorem face_fixed {n : ℕ+} (M : PlanarMap n) {a : Dart n} (h : faceRotation M.val a = a)
    {x : Dart n} (hx : faceOf M x = faceOf M a) : x = a := by
  have h1 := (faceOf_eq M _ _).1 hx
  let q : Quot (step (faceRotation M.val)) → Prop := Quot.lift (fun x => x = a) (by
    rintro x y rfl
    refine propext ⟨fun e => by rw [e, h], fun e => ?_⟩
    exact (faceRotation M.val).injective (e.trans h.symm))
  exact (iff_of_eq (congrArg q h1)).2 rfl

theorem mem_faceDarts {n : ℕ+} (M : PlanarMap n) (f : Face M.val) (a : Dart n) :
    a ∈ faceDarts M f ↔ faceOf M a = f := by simp [faceDarts]

theorem coloring_iff {n : ℕ+} (T : Decorated n) (c : Dart n → Bool) : IsColoring T c ↔
    (∀ a, c (faceRotation T.1.val a) = c (edgeFlip n a)) ∧
      ∀ a, (a.1 ∈ T.2 ↔ c a ≠ c (edgeFlip n a)) := by
  refine and_congr_left fun _ => ?_
  constructor
  · intro h a; rw [← rot_face T.1.val, h]
  · intro h a
    obtain ⟨b, rfl⟩ := (faceRotation T.1.val).surjective a
    rw [rot_face, h]

section
variable {m l : ℕ+}

/-- The root of the sphere follows the slit monochromatic edge in its triangle. -/
def base (S : Decorated l) : Dart l := (faceRotation S.1.val).symm (root l)
theorem base_next (S : Decorated l) : faceRotation S.1.val (base S) = root l :=
  Equiv.apply_symm_apply _ _

abbrev SF (S : Decorated l) := slitFlip (edgeFlip l) (base S)
abbrev SN (S : Decorated l) := slitNext (faceRotation S.1.val)
def SP (S : Decorated l) : Dart l ⊕ Bool → Prop := Sum.elim (fun x => x.1 ∈ S.2) (fun _ => False)
abbrev SlitEnc (T : Decorated m) (S : Decorated l) := Enc T (SF S) (SN S) (SP S) (.inr false)

variable {T : Decorated m} {S : Decorated l} (E : SlitEnc T S)
include E

theorem slit_size : (m : ℕ) = l + 1 := by
  have h := Fintype.card_congr E.e
  simp [Dart] at h; omega

theorem slit_faceOf (x y : Dart m) : faceOf T.1 x = faceOf T.1 y ↔
    Quot.mk (step (SN S)) (E.e x) = Quot.mk (step (SN S)) (E.e y) := by
  rw [faceOf_eq]
  let Q : Quot (step (faceRotation T.1.val)) ≃ Quot (step (SN S)) :=
    quotCongr E.e fun a b => by simp only [step, ← E.face, E.e.injective.eq_iff]
  exact (Q.injective.eq_iff (a := Quot.mk _ x) (b := Quot.mk _ y)).symm

theorem slit_faceOf_old (x y : Dart l) :
    faceOf T.1 (E.e.symm (.inl x)) = faceOf T.1 (E.e.symm (.inl y)) ↔
      faceOf S.1 x = faceOf S.1 y := by
  rw [slit_faceOf E, Equiv.apply_symm_apply, Equiv.apply_symm_apply, slit_face_inl, faceOf_eq]

theorem slit_faceOf_root (a : Dart m) :
    faceOf T.1 a = faceOf T.1 (root m) ↔ ∃ b, E.e a = .inr b := by
  rw [slit_faceOf E, E.root]
  rcases E.e a with x | b
  · constructor
    · intro h; exact absurd h.symm (slit_face_inr _ _ _)
    · rintro ⟨b, h⟩; cases h
  · exact ⟨fun _ => ⟨b, rfl⟩, fun _ => slit_face_root _ _ _⟩

theorem slit_volume : Fintype.card (Face T.1.val) = Fintype.card (Face S.1.val) + 1 := by
  have h1 := vertexCount_eq (faceRotation T.1.val)
  have h2 := vertexCount_eq (faceRotation S.1.val)
  change Fintype.card (Face T.1.val) = _ at h1
  change Fintype.card (Face S.1.val) = _ at h2
  rw [h1, h2, ← slit_face_count (faceRotation S.1.val)]
  exact Nat.card_congr (quotCongr E.e fun a b => by
    simp only [vrel, step, ← E.face, E.e.injective.eq_iff])

def oldEmb : Dart l ↪ Dart m := ⟨fun x => E.e.symm (.inl x), fun _ _ h =>
  Sum.inl.inj (E.e.symm.injective h)⟩
def newEmb : Bool ↪ Dart m := ⟨fun b => E.e.symm (.inr b), fun _ _ h =>
  Sum.inr.inj (E.e.symm.injective h)⟩

theorem slit_crossed_old (x : Dart l) : (E.e.symm (.inl x)).1 ∈ T.2 ↔ x.1 ∈ S.2 := by
  rw [E.crossed, Equiv.apply_symm_apply]; rfl
theorem slit_crossed_new (b : Bool) : (E.e.symm (.inr b)).1 ∉ T.2 := by
  rw [E.crossed, Equiv.apply_symm_apply]; exact id

theorem slit_darts_old (x : Dart l) : faceDarts T.1 (faceOf T.1 (E.e.symm (.inl x))) =
    (faceDarts S.1 (faceOf S.1 x)).map (oldEmb E) := by
  ext a
  rw [mem_faceDarts, Finset.mem_map]
  constructor
  · intro h
    have h1 := (slit_faceOf E _ _).1 h
    rw [Equiv.apply_symm_apply] at h1
    cases ha : E.e a with
    | inl y =>
      have hy : a = E.e.symm (.inl y) := by rw [← ha, Equiv.symm_apply_apply]
      refine ⟨y, (mem_faceDarts _ _ _).2 ((slit_faceOf_old E _ _).1 (hy ▸ h)), hy.symm⟩
    | inr b => rw [ha] at h1; exact absurd h1 (slit_face_inr _ _ _)
  · rintro ⟨y, hy, rfl⟩
    exact (slit_faceOf_old E _ _).2 ((mem_faceDarts _ _ _).1 hy)

theorem slit_darts_root : faceDarts T.1 (faceOf T.1 (root m)) = univ.map (newEmb E) := by
  ext a
  rw [mem_faceDarts, slit_faceOf_root E, Finset.mem_map]
  constructor
  · rintro ⟨b, h⟩; exact ⟨b, mem_univ _, by
      change E.e.symm (.inr b) = a; rw [← h, Equiv.symm_apply_apply]⟩
  · rintro ⟨b, _, rfl⟩; exact ⟨b, E.e.apply_symm_apply _⟩

theorem slit_degree_old (x : Dart l) :
    faceDegree T.1 (faceOf T.1 (E.e.symm (.inl x))) = faceDegree S.1 (faceOf S.1 x) ∧
    crossedDegree T (faceOf T.1 (E.e.symm (.inl x))) = crossedDegree S (faceOf S.1 x) := by
  constructor
  · unfold faceDegree; rw [slit_darts_old E, card_map]
  · unfold crossedDegree
    rw [slit_darts_old E, Finset.filter_map, card_map]
    congr 1
    refine Finset.filter_congr fun y _ => ?_
    exact slit_crossed_old E y

theorem slit_degree_root : faceDegree T.1 (faceOf T.1 (root m)) = 2 ∧
    crossedDegree T (faceOf T.1 (root m)) = 0 := by
  constructor
  · unfold faceDegree; rw [slit_darts_root E, card_map]; rfl
  · unfold crossedDegree
    rw [slit_darts_root E, Finset.filter_map, card_map, card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _; exact slit_crossed_new E b

/-- Loops only see the crossed darts, which are not changed. -/
theorem slit_loops (hb : (base S).1 ∉ S.2) : loopCount T = loopCount S := by
  unfold loopCount TriangleLoop loopGraph
  rw [card_comp, card_comp]
  symm
  let ψ : {a : Dart l // a.1 ∈ S.2} ≃ {a : Dart m // a.1 ∈ T.2} :=
    { toFun := fun x => ⟨E.e.symm (.inl x.1), (slit_crossed_old E _).2 x.2⟩
      invFun := fun a => ⟨(E.e a.1).elim id (fun _ => root l), by
        have h := (E.crossed a.1).1 a.2
        cases ha : E.e a.1 with
        | inl y => rw [ha] at h; exact h
        | inr b => rw [ha] at h; exact h.elim⟩
      left_inv := fun x => by apply Subtype.ext; simp
      right_inv := fun a => by
        apply Subtype.ext
        have h := (E.crossed a.1).1 a.2
        cases ha : E.e a.1 with
        | inl y => simp only [ha, Sum.elim_inl, id]; rw [← ha, Equiv.symm_apply_apply]
        | inr b => rw [ha] at h; exact h.elim }
  refine Nat.card_congr (quotCongr ψ fun a b => or_congr ?_ ?_)
  · exact (slit_faceOf_old E _ _).symm
  · change _ ↔ edgeFlip m (E.e.symm (.inl a.1)) = E.e.symm (.inl b.1)
    rw [← E.e.injective.eq_iff, E.flip, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have h1 : a.1 ≠ base S := fun h => hb (h ▸ a.2)
    have h2 : a.1 ≠ edgeFlip l (base S) := fun h => hb (by
      have := a.2; rw [h, flip_apply] at this; exact this)
    rw [slitFlip_ne flip_flip h1 h2]
    exact Sum.inl.inj_iff.symm

/-! Colors. -/
theorem disk_of_sphere (hS : IsColoredSphere S) (hb : (base S).1 ∉ S.2) : IsDisk 2 T := by
  have hp := flip_proper l
  obtain ⟨hdeg, c, hc, hr, -⟩ := hS
  rw [coloring_iff] at hc
  refine ⟨by norm_num, (slit_degree_root E).1, (slit_degree_root E).2, ?_, ?_⟩
  · intro f hf
    obtain ⟨a, rfl⟩ : ∃ a, faceOf T.1 a = f := by
      induction f using SimpleGraph.ConnectedComponent.ind with | h v => exact ⟨v, rfl⟩
    cases ha : E.e a with
    | inl y =>
      have hy : a = E.e.symm (.inl y) := by rw [← ha, Equiv.symm_apply_apply]
      rw [hy, (slit_degree_old E y).1, (slit_degree_old E y).2]; exact hdeg _
    | inr b => exact absurd ((slit_faceOf_root E a).2 ⟨b, ha⟩) hf
  · have hf : c (edgeFlip l (base S)) = true := by rw [← hc.1, base_next, hr]
    have hg : c (base S) = true := by
      by_contra h; exact hb ((hc.2 _).2 (by rw [hf]; exact h))
    let C : Dart l ⊕ Bool → Bool := Sum.elim c (fun _ => true)
    refine ⟨fun a => C (E.e a), (coloring_iff T _).2 ⟨fun a => ?_, fun a => ?_⟩, fun a ha => ?_⟩
    · change C (E.e _) = C (E.e _)
      rw [E.face, E.flip]
      rcases E.e a with x | b
      · rcases slit_cases (g := base S) hp x with rfl | rfl | h1
        · rw [slitFlip_self hp, slitNext_inl, base_next]; exact hr
        · rw [slitFlip_other hp, slitNext_inl]
          change c _ = true; rw [hc.1, flip_flip, hg]
        · rw [h1, slitNext_inl]; exact hc.1 x
      · cases b
        · rw [slitFlip_false hp, slitNext_false]; exact hg.symm
        · rw [slitFlip_true, slitNext_true]; exact hf.symm
    · change _ ↔ C (E.e a) ≠ C (E.e _)
      rw [E.crossed, E.flip]
      rcases E.e a with x | b
      · rcases slit_cases (g := base S) hp x with rfl | rfl | h1
        · rw [slitFlip_self hp]
          exact iff_of_false hb (fun h => h hg)
        · rw [slitFlip_other hp]
          refine iff_of_false ?_ (fun h => h hf)
          change (edgeFlip l (base S)).1 ∉ S.2; rw [flip_apply]; exact hb
        · rw [h1]; exact hc.2 x
      · cases b
        · rw [slitFlip_false hp]; exact iff_of_false id (fun h => h hg.symm)
        · rw [slitFlip_true]; exact iff_of_false id (fun h => h hf.symm)
    · obtain ⟨b, hb⟩ := (slit_faceOf_root E a).1 ((mem_faceDarts _ _ _).1 ha)
      change C (E.e a) = true; rw [hb]; rfl

theorem sphere_of_disk (hT : IsDisk 2 T) : IsColoredSphere S ∧ (base S).1 ∉ S.2 := by
  have hp := flip_proper l
  obtain ⟨-, -, -, hdeg, c, hc, hbd⟩ := hT
  rw [coloring_iff] at hc
  let C : Dart l ⊕ Bool → Bool := fun y => c (E.e.symm y)
  have c1 : ∀ y, C (SN S y) = C (SF S y) := by
    intro y
    obtain ⟨a, rfl⟩ := E.e.surjective y
    change c (E.e.symm _) = c (E.e.symm _)
    rw [← E.face, ← E.flip, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hc.1 a
  have c2 : ∀ y, SP S y ↔ C y ≠ C (SF S y) := by
    intro y
    obtain ⟨a, rfl⟩ := E.e.surjective y
    change _ ↔ c (E.e.symm _) ≠ c (E.e.symm _)
    rw [← E.crossed, ← E.flip, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact hc.2 a
  have c3 : ∀ b, C (.inr b) = true := fun b =>
    hbd _ ((mem_faceDarts _ _ _).2 ((slit_faceOf_root E _).2 ⟨b, E.e.apply_symm_apply _⟩))
  have hg : C (.inl (base S)) = true := by
    have h := (not_congr (c2 (.inr false))).1 id
    rw [not_not, slitFlip_false hp, c3] at h; exact h.symm
  have hf : C (.inl (edgeFlip l (base S))) = true := by
    have h := (not_congr (c2 (.inr true))).1 id
    rw [not_not, slitFlip_true, c3] at h; exact h.symm
  have hb : (base S).1 ∉ S.2 := by
    intro h
    have := (c2 (.inl (base S))).1 h
    rw [slitFlip_self hp, hg, c3] at this; exact this rfl
  have hdegS : ∀ x, faceDegree S.1 (faceOf S.1 x) = 3 ∧ crossedDegree S (faceOf S.1 x) = 2 := by
    intro x
    rw [← (slit_degree_old E x).1, ← (slit_degree_old E x).2]
    refine hdeg _ fun h => ?_
    obtain ⟨b, h1⟩ := (slit_faceOf_root E _).1 h
    rw [Equiv.apply_symm_apply] at h1; cases h1
  have hcS : IsColoring S (fun x => C (.inl x)) := by
    refine (coloring_iff S _).2 ⟨fun x => ?_, fun x => ?_⟩
    · have h1 := c1 (.inl x)
      rw [slitNext_inl] at h1
      change C (.inl _) = C (.inl _)
      rw [h1]
      rcases slit_cases (g := base S) hp x with rfl | rfl | h2
      · rw [slitFlip_self hp, c3, hf]
      · rw [slitFlip_other hp, c3, flip_flip, hg]
      · rw [h2]
    · rcases slit_cases (g := base S) hp x with rfl | rfl | h2
      · refine iff_of_false hb (fun h => h ?_); exact hg.trans hf.symm
      · refine iff_of_false (by rw [flip_apply]; exact hb) (fun h => h ?_)
        change C (.inl _) = C (.inl _); rw [flip_flip, hf, hg]
      · have := c2 (.inl x); rw [h2] at this; exact this
  refine ⟨⟨fun f => ?_, fun x => C (.inl x), hcS, ?_, ?_⟩, hb⟩
  · obtain ⟨a, rfl⟩ : ∃ a, faceOf S.1 a = f := by
      induction f using SimpleGraph.ConnectedComponent.ind with | h v => exact ⟨v, rfl⟩
    exact hdegS a
  · have := ((coloring_iff S _).1 hcS).1 (base S)
    rw [base_next] at this; exact this.trans hf
  · -- the root is the next dart after the monochromatic side, so it is crossed
    have hne : root l ≠ base S := by
      intro h
      have h1 : faceDarts S.1 (faceOf S.1 (base S)) ⊆ {base S} := fun x hx => by
        rw [mem_singleton]
        exact face_fixed S.1 ((base_next S).trans h) ((mem_faceDarts _ _ _).1 hx)
      have h2 := card_le_card h1
      have h3 := (hdegS (base S)).1
      unfold faceDegree at h3; rw [h3, card_singleton] at h2; omega
    have hroot : (root l).1 ∈ S.2 := by
      have hsub : (faceDarts S.1 (faceOf S.1 (base S))).filter (fun a => a.1 ∈ S.2) ⊆
          (faceDarts S.1 (faceOf S.1 (base S))).erase (base S) := fun x hx =>
        mem_erase.2 ⟨fun h => hb (h ▸ (mem_filter.1 hx).2), (mem_filter.1 hx).1⟩
      have hb' : base S ∈ faceDarts S.1 (faceOf S.1 (base S)) := (mem_faceDarts _ _ _).2 rfl
      have heq := eq_of_subset_of_card_le hsub (by
        rw [card_erase_of_mem hb']
        have h3 := (hdegS (base S)).1
        have h4 := (hdegS (base S)).2
        unfold faceDegree at h3; unfold crossedDegree at h4
        rw [h3, h4])
      have hr : root l ∈ (faceDarts S.1 (faceOf S.1 (base S))).erase (base S) :=
        mem_erase.2 ⟨hne, (mem_faceDarts _ _ _).2 (by
          have := face_step S.1 (base S); rwa [base_next] at this)⟩
      rw [← heq] at hr; exact (mem_filter.1 hr).2
    have h1 := (hcS.2 (root l)).1 hroot
    have h2 : C (.inl (root l)) = true := by
      have := ((coloring_iff S _).1 hcS).1 (base S)
      rw [base_next] at this; exact this.trans hf
    change C (.inl (root l)) ≠ C (.inl (edgeFlip l (root l))) at h1
    rw [h2] at h1
    exact Bool.eq_false_of_not_eq_true (Ne.symm h1)
end
end CriticalFK.P72

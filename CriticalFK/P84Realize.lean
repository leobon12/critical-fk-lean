import CriticalFK.P84Glue
import CriticalFK.S03DefsGluing
import CriticalFK.P70Realization

/-! Abstract planar permutation maps are realized by labelled ST1 maps, and
rooted classes are determined by their occurrence permutations. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv ST1 S03 RingData

/-- One triangle: a three-cycle with exactly two crossed sides. -/
def Tri {X : Type} (p : X → X) (cr : X → Prop) (x : X) : Prop :=
  p (p (p x)) = x ∧ p x ≠ x ∧
    ((¬ cr x ∧ cr (p x) ∧ cr (p (p x))) ∨ (cr x ∧ ¬ cr (p x) ∧ cr (p (p x))) ∨
      (cr x ∧ cr (p x) ∧ ¬ cr (p (p x))))

theorem Tri.map {X Z : Type} {p : X → X} {q : Z → Z} {cr : X → Prop} {cs : Z → Prop} (f : X → Z)
    (hf : Function.Injective f) (hp : ∀ x, f (p x) = q (f x)) (hc : ∀ x, cr x ↔ cs (f x)) {x : X} :
    Tri p cr x ↔ Tri q cs (f x) := by
  unfold Tri
  simp only [← hp, ← hc, hf.eq_iff, ne_eq]

theorem Tri.next {X : Type} {p : X → X} {cr : X → Prop} {x : X} (h : Tri p cr x) :
    Tri p cr (p x) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [h1], fun he => h2 ?_, ?_⟩
  · rw [he, he] at h1; exact h1
  · rw [h1]
    tauto

theorem cyc_eq_vertexCount {e : ℕ+} (σ : Rotation e) : vertexCount σ = cyc σ := by
  exact (Nat.card_eq_fintype_card (α := (vertexGraph σ).ConnectedComponent)).symm

theorem reach_iff_orbS {X : Type} (f g : X → X) (G : SimpleGraph X)
    (h : ∀ x y, G.Adj x y ↔ x ≠ y ∧ ((f x = y ∨ g x = y) ∨ (f y = x ∨ g y = x))) (x y : X) :
    G.Reachable x y ↔ (orbS f g).r x y := by
  constructor
  · intro hr
    have := P70.reachable_invariant G (Quotient.mk (orbS f g)) (fun u v huv => by
      apply Quotient.sound
      rcases ((h u v).mp huv).2 with (h | h) | (h | h)
      · exact h ▸ (orbS f g).symm (orbS_left f g u)
      · exact h ▸ (orbS f g).symm (orbS_right f g u)
      · exact h ▸ (orbS_left f g v)
      · exact h ▸ (orbS_right f g v)) hr
    exact Quotient.exact this
  · intro hr
    have hs : ∀ u v, (f u = v ∨ g u = v) → G.Reachable u v := by
      intro u v huv
      by_cases he : u = v
      · rw [he]
      · exact SimpleGraph.Adj.reachable ((h u v).mpr ⟨he, Or.inl huv⟩)
    refine (hr (fun z => G.Reachable x z) (fun z => ⟨⟨fun hz => ?_, fun hz => ?_⟩,
      ⟨fun hz => ?_, fun hz => ?_⟩⟩)).mp (SimpleGraph.Reachable.refl x)
    · exact hz.trans (hs z _ (Or.inl rfl)).symm
    · exact hz.trans (hs z _ (Or.inl rfl))
    · exact hz.trans (hs z _ (Or.inr rfl)).symm
    · exact hz.trans (hs z _ (Or.inr rfl))

theorem orbS_congr {X Z : Type} {f g : X → X} {f' g' : Z → Z} (e : X ≃ Z)
    (hf : ∀ x, e (f x) = f' (e x)) (hg : ∀ x, e (g x) = g' (e x)) (h : Conn f g) : Conn f' g' := by
  intro x y P hP
  have := h (e.symm x) (e.symm y) (fun z => P (e z)) (fun z => by
    change (P (e (f z)) ↔ _) ∧ (P (e (g z)) ↔ _)
    rw [hf, hg]; exact hP _)
  simpa using this

/-- Conversion between vertex and face rotations for transitivity. -/
theorem conn_vertex_face {e : ℕ+} (σ : Rotation e) :
    Conn (edgeFlip e) (faceRotation σ) ↔ ∀ x y, (clusterGraph σ Finset.univ).Reachable x y := by
  have h1 : ∀ x y, (clusterGraph σ Finset.univ).Reachable x y ↔ (orbS σ (edgeFlip e)).r x y :=
    reach_iff_orbS _ _ _ (fun x y => by simp [clusterGraph, relationGraph])
  simp_rw [h1]
  have h2 : ∀ P, Inv2 σ (edgeFlip e) P ↔ Inv2 (edgeFlip e) (faceRotation σ) P := by
    intro P
    have hr : ∀ x, σ (faceRotation σ x) = edgeFlip e x := fun x => σ.apply_symm_apply _
    constructor
    · intro h x
      refine ⟨(h x).2, ?_⟩
      rw [← (h (faceRotation σ x)).1, hr]
      exact (h x).2
    · intro h x
      refine ⟨?_, (h x).1⟩
      obtain ⟨y, rfl⟩ := (faceRotation σ).surjective x
      rw [hr]
      exact (h y).1.trans (h y).2.symm
  constructor
  · intro h x y P hP; exact h x y P ((h2 P).mp hP)
  · intro h x y P hP; exact h x y P ((h2 P).mpr hP)

theorem planar_conn {e : ℕ+} (M : PlanarMap e) : Conn (edgeFlip e) (faceRotation M.val) :=
  (conn_vertex_face M.val).mpr M.property.1

theorem rot_face {e : ℕ+} (σ : Rotation e) : rot (edgeFlip e) (faceRotation σ) = σ := by
  apply Equiv.ext
  intro x
  change edgeFlip e ((faceRotation σ)⁻¹ x) = σ x
  have h : ∀ y, σ (faceRotation σ y) = edgeFlip e y := fun y => σ.apply_symm_apply _
  rw [← h, show faceRotation σ ((faceRotation σ)⁻¹ x) = x from (faceRotation σ).apply_symm_apply x]

theorem planar_euler {e : ℕ+} (M : PlanarMap e) :
    2 * (cyc (faceRotation M.val) + cyc (rot (edgeFlip e) (faceRotation M.val))) =
      Nat.card (Dart e) + 4 := by
  have h := M.property.2
  rw [cyc_eq_vertexCount, cyc_eq_vertexCount] at h
  rw [rot_face, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

theorem rot_conj {X Z : Type} {a p : Perm X} {a' p' : Perm Z} (e : X ≃ Z)
    (ha : ∀ x, e (a x) = a' (e x)) (hp : ∀ x, e (p x) = p' (e x)) (x : X) :
    e (rot a p x) = rot a' p' (e x) := by
  obtain ⟨y, rfl⟩ := p.surjective x
  have h1 : rot a p (p y) = a y := congrArg a (p.symm_apply_apply y)
  have h2 : rot a' p' (p' (e y)) = a' (e y) := congrArg a' (p'.symm_apply_apply (e y))
  rw [h1, ha, hp, h2]

/-- Equivalences which carry flips, face rotations, crossings and roots. -/
structure Iso {X Z : Type} (a p : X → X) (cr : X → Prop) (a' p' : Z → Z) (cr' : Z → Prop)
    (f : X ≃ Z) : Prop where
  flip : ∀ x, f (a x) = a' (f x)
  face : ∀ x, f (p x) = p' (f x)
  cross : ∀ x, cr x ↔ cr' (f x)

theorem Iso.symm {X Z : Type} {a p : X → X} {cr : X → Prop} {a' p' : Z → Z} {cr' : Z → Prop}
    {f : X ≃ Z} (h : Iso a p cr a' p' cr' f) : Iso a' p' cr' a p cr f.symm := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · apply f.injective; rw [h.flip]; simp
  · apply f.injective; rw [h.face]; simp
  · rw [h.cross]; simp

theorem Iso.trans {X Z W : Type} {a p : X → X} {cr : X → Prop} {a' p' : Z → Z} {cr' : Z → Prop}
    {a'' p'' : W → W} {cr'' : W → Prop} {f : X ≃ Z} {g : Z ≃ W}
    (h : Iso a p cr a' p' cr' f) (h' : Iso a' p' cr' a'' p'' cr'' g) :
    Iso a p cr a'' p'' cr'' (f.trans g) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · change g (f (a x)) = _; rw [h.flip, h'.flip]; rfl
  · change g (f (p x)) = _; rw [h.face, h'.face]; rfl
  · exact (h.cross x).trans (h'.cross _)

theorem Iso.inj {X Z : Type} {a p : X → X} {cr : X → Prop} {a' p' : Z → Z} {cr' : Z → Prop}
    {f : X ≃ Z} (h : Iso a p cr a' p' cr' f) (ha : Function.Injective a)
    (hp : Function.Injective p) : Function.Injective a' ∧ Function.Injective p' := by
  constructor
  · intro u v huv
    obtain ⟨x, rfl⟩ := f.surjective u
    obtain ⟨y, rfl⟩ := f.surjective v
    rw [← h.flip, ← h.flip] at huv
    rw [ha (f.injective huv)]
  · intro u v huv
    obtain ⟨x, rfl⟩ := f.surjective u
    obtain ⟨y, rfl⟩ := f.surjective v
    rw [← h.face, ← h.face] at huv
    rw [hp (f.injective huv)]

/-- Two isomorphisms from a connected map which agree at one point are equal. -/
theorem Iso.rigid {X Z : Type} {a p : X → X} {cr : X → Prop} {a' p' : Z → Z} {cr' : Z → Prop}
    {f g : X ≃ Z} (hc : Conn a p) (ha : Function.Injective a) (hp : Function.Injective p)
    (h : Iso a p cr a' p' cr' f) (h' : Iso a p cr a' p' cr' g) {x : X} (hx : f x = g x) :
    f = g := by
  obtain ⟨ha', hp'⟩ := h.inj ha hp
  refine Equiv.ext fun y => (hc x y (fun z => f z = g z) (fun z => ⟨?_, ?_⟩)).mp hx
  · change f (a z) = g (a z) ↔ _
    rw [h.flip, h'.flip, ha'.eq_iff]
  · change f (p z) = g (p z) ↔ _
    rw [h.face, h'.face, hp'.eq_iff]

abbrev dcr {e : ℕ+} (T : Decorated e) : Dart e → Prop := fun a => a.1 ∈ T.2

theorem isom_iso {e : ℕ+} {T U : Decorated e} (h : Isom T U) :
    ∃ f : Dart e ≃ Dart e, Iso (edgeFlip e) (faceRotation T.1.val) (dcr T)
      (edgeFlip e) (faceRotation U.1.val) (dcr U) f ∧ f (root e) = root e := by
  obtain ⟨q, hr, hf, hv, hc⟩ := h
  exact ⟨q, ⟨hf, P70.isom_face T U q hf hv, hc⟩, hr⟩

theorem iso_isom {e : ℕ+} {T U : Decorated e} {f : Dart e ≃ Dart e}
    (h : Iso (edgeFlip e) (faceRotation T.1.val) (dcr T)
      (edgeFlip e) (faceRotation U.1.val) (dcr U) f) (hr : f (root e) = root e) : Isom T U := by
  refine ⟨f, hr, h.flip, fun d => ?_, h.cross⟩
  have := rot_conj (a := edgeFlip e) (a' := edgeFlip e) f h.flip h.face d
  rwa [rot_face, rot_face] at this

/-- A planar permutation map is the representative of a labelled class. -/
theorem realize {X : Type} [Finite X] (a p : Perm X) (cr : X → Prop) (r : X)
    (hi : ∀ x, a (a x) = x) (hne : ∀ x, a x ≠ x) (hc : Conn a p)
    (he : 2 * (cyc p + cyc (rot a p)) = Nat.card X + 4) (hcr : ∀ x, cr (a x) ↔ cr x) :
    ∃ (e : ℕ+) (T : ST1.F e) (f : Dart e ≃ X),
      Iso (edgeFlip e) (faceRotation (representative T).1.val) (dcr (representative T)) a p cr f ∧
        f (root e) = r := by
  let := Fintype.ofFinite X
  have h2 := Nat.card_congr (P70.pairProductEquiv a hi hne r)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h2
  have hpos : 0 < Nat.card X := Nat.card_pos_iff.mpr ⟨⟨r⟩, inferInstance⟩
  let e : ℕ+ := ⟨Nat.card (P70.PairOrbit a hi), by omega⟩
  have hcard : Fintype.card X = 2 * (e : ℕ) := by
    rw [← Nat.card_eq_fintype_card, ← h2, mul_comm]; rfl
  let f : Dart e ≃ X := P70.involutionDartEquiv a hi hne r e hcard
  have hf : ∀ d, f (edgeFlip e d) = a (f d) := P70.involutionDartEquiv_flip a hi hne r e hcard
  have hr : f (root e) = r := P70.involutionDartEquiv_root a hi hne r e hcard
  let σ : Rotation e := (f.trans (rot a p)).trans f.symm
  have hσ : ∀ d, f (σ d) = rot a p (f d) := fun d => f.apply_symm_apply _
  have hφ : ∀ d, f (faceRotation σ d) = p (f d) := by
    intro d
    apply (rot a p).injective
    rw [← hσ, show σ (faceRotation σ d) = edgeFlip e d from σ.apply_symm_apply _, hf]
    exact (congrArg a (p.symm_apply_apply (f d))).symm
  have hpl : Planar σ := by
    refine ⟨(conn_vertex_face σ).mp (orbS_congr f.symm ?_ ?_ hc), ?_⟩
    · intro x; apply f.injective; rw [hf]; simp
    · intro x; apply f.injective; rw [hφ]; simp
    · rw [cyc_eq_vertexCount, cyc_eq_vertexCount, cyc_conj σ (rot a p) f hσ,
        cyc_conj (faceRotation σ) p f hφ]
      rw [Nat.card_eq_fintype_card, hcard] at he
      omega
  let A : Finset (Edge e) := Finset.univ.filter (fun i => cr (f (i, false)))
  have hA : ∀ d : Dart e, d.1 ∈ A ↔ cr (f d) := by
    rintro ⟨i, _ | _⟩
    · simp [A]
    · have : ((i, true) : Dart e) = edgeFlip e (i, false) := by
        rw [P70.edgeFlip_apply]; rfl
      rw [this, hf, hcr]
      simp [A, P70.edgeFlip_apply]
  let U : Decorated e := (⟨σ, hpl⟩, A)
  obtain ⟨q, hq, hqr⟩ := isom_iso (Quotient.exact (Quotient.out_eq (Quotient.mk (mapSetoid e) U)))
  refine ⟨e, Quotient.mk _ U, q.trans f, hq.trans ⟨hf, hφ, hA⟩, ?_⟩
  change f (q (root e)) = r
  rw [hqr, hr]

/-- Rooted classes with isomorphic occurrence permutations are equal. -/
theorem class_ext {e e' : ℕ+} (T : ST1.F e) (T' : ST1.F e') (f : Dart e ≃ Dart e')
    (h : Iso (edgeFlip e) (faceRotation (representative T).1.val) (dcr (representative T))
      (edgeFlip e') (faceRotation (representative T').1.val) (dcr (representative T')) f)
    (hr : f (root e) = root e') : (⟨e, T⟩ : Σ e : ℕ+, ST1.F e) = ⟨e', T'⟩ := by
  have hc := Fintype.card_congr f
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
  have he : e = e' := PNat.coe_injective (by omega)
  subst he
  have := iso_isom h hr
  have h3 : T = T' := by
    rw [← Quotient.out_eq T, ← Quotient.out_eq T']
    exact Quotient.sound this
  rw [h3]

#print axioms realize
#print axioms class_ext
end CriticalFK.P84

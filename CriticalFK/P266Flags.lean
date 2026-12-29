import CriticalFK.P266Fold
import CriticalFK.F01Fibers
import CriticalFK.P70

/-! P266: the flag surface of a planar map is a surface made of triangles in the sense of F01; it is
connected and has V + E + F corners; so it is a sphere. -/
noncomputable section
open Set Topology Relation
open scoped Classical
namespace CriticalFK.P266
open ST1
open F01 (SidePairing edge corner reverseParam)

variable {n : ℕ+} (σ : Rotation n)

/-! Coordinates: a flag with second bit `true` is reflected. -/

def flipT (p : F01.Triangle) : F01.Triangle := ⟨(p.val.2, p.val.1), p.2.2.1, p.2.1, by
  have := p.2.2.2; change p.val.2 + p.val.1 ≤ 1; linarith⟩

theorem flipT_flipT (p : F01.Triangle) : flipT (flipT p) = p := rfl

theorem flipT_continuous : Continuous flipT := by
  unfold flipT; fun_prop

def toF (b : Bool) (p : ST1.Triangle) : F01.Triangle := if b then flipT ⟨p.val, p.2⟩ else ⟨p.val, p.2⟩
def ofF (b : Bool) (p : F01.Triangle) : ST1.Triangle := if b then ⟨(flipT p).val, (flipT p).2⟩ else ⟨p.val, p.2⟩

theorem ofF_toF (b : Bool) (p : ST1.Triangle) : ofF b (toF b p) = p := by cases b <;> rfl
theorem toF_ofF (b : Bool) (p : F01.Triangle) : toF b (ofF b p) = p := by cases b <;> rfl
theorem toF_not (b : Bool) (p : ST1.Triangle) : toF (!b) p = flipT (toF b p) := by cases b <;> rfl

theorem toF_continuous (b : Bool) : Continuous (toF b) := by
  cases b
  · exact continuous_subtype_val.subtype_mk _
  · exact flipT_continuous.comp (continuous_subtype_val.subtype_mk _)

theorem ofF_continuous (b : Bool) : Continuous (ofF b) := by
  cases b
  · exact continuous_subtype_val.subtype_mk _
  · exact (continuous_subtype_val.comp flipT_continuous).subtype_mk _

/-- The side of ST1 (opposite to a corner) which is the edge `j` of F01. -/
def stSide (b : Bool) (j : Fin 3) : Fin 3 := if b then ![1, 0, 2] j else ![2, 0, 1] j

theorem stSide_rev (b : Bool) (j : Fin 3) : stSide (!b) (Fin.rev j) = stSide b j := by
  revert b j; decide

theorem stSide_surj (b : Bool) (i : Fin 3) : ∃ j, stSide b j = i := by revert b i; decide

theorem flipT_edge (j : Fin 3) (t : F01.Interval) : flipT (edge j t) = edge (Fin.rev j) (reverseParam t) := by
  fin_cases j <;> apply Subtype.ext <;> simp [flipT, edge, reverseParam, Fin.rev]

theorem side_iff (b : Bool) (j : Fin 3) (p : ST1.Triangle) :
    barycentric p (stSide b j) = 0 ↔ ∃ t, toF b p = edge j t := by
  obtain ⟨⟨x, y⟩, h1, h2, h3⟩ := p
  simp only at h1 h2 h3
  constructor
  · intro h
    cases b <;> fin_cases j <;> simp [stSide, barycentric] at h
    · exact ⟨⟨x, h1, by linarith⟩, Subtype.ext (Prod.ext rfl h)⟩
    · exact ⟨⟨y, h2, by linarith⟩, Subtype.ext (Prod.ext (by change x = 1 - y; linarith) rfl)⟩
    · exact ⟨⟨1 - y, by constructor <;> linarith⟩, Subtype.ext (Prod.ext h (by change y = 1 - (1 - y); ring))⟩
    · exact ⟨⟨y, h2, by linarith⟩, Subtype.ext (Prod.ext rfl h)⟩
    · exact ⟨⟨x, h1, by linarith⟩, Subtype.ext (Prod.ext (by change y = 1 - x; linarith) rfl)⟩
    · exact ⟨⟨1 - x, by constructor <;> linarith⟩, Subtype.ext (Prod.ext h (by change x = 1 - (1 - x); ring))⟩
  · rintro ⟨t, ht⟩
    have e1 := congrArg (fun q : F01.Triangle => q.val.1) ht
    have e2 := congrArg (fun q : F01.Triangle => q.val.2) ht
    cases b <;> fin_cases j <;> simp [toF, flipT, edge] at e1 e2 <;> simp [stSide, barycentric] <;> linarith

/-! The pairing. -/

def cnt (n : ℕ+) : ℕ := Fintype.card (ST1.Flag n)
def idx : ST1.Flag n ≃ Fin (cnt n) := Fintype.equivFin _

theorem cnt_eq (n : ℕ+) : cnt n = 4 * (n : ℕ) := by
  unfold cnt; rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

def flagPair (s : Fin (cnt n) × Fin 3) : Fin (cnt n) × Fin 3 :=
  (idx (across σ (stSide (idx.symm s.1).2 s.2) (idx.symm s.1)), Fin.rev s.2)

theorem flagPair_idx (t : ST1.Flag n) (j : Fin 3) :
    flagPair σ (idx t, j) = (idx (across σ (stSide t.2 j) t), Fin.rev j) := by
  unfold flagPair; simp only [Equiv.symm_apply_apply]

def pairing : SidePairing (cnt n) where
  pair := flagPair σ
  involutive := by
    rintro ⟨i, j⟩
    obtain ⟨t, rfl⟩ := idx.surjective i
    rw [flagPair_idx, flagPair_idx, P70.across_bit, stSide_rev, P70.across_involutive, Fin.rev_rev]
  no_fixed := by
    rintro ⟨i, j⟩ h
    obtain ⟨t, rfl⟩ := idx.surjective i
    rw [flagPair_idx] at h
    exact P70.across_ne σ _ t (idx.injective (Prod.mk.inj h).1)

def fwd (x : ST1.Flag n × ST1.Triangle) : Fin (cnt n) × F01.Triangle := (idx x.1, toF x.1.2 x.2)
def bwd (x : Fin (cnt n) × F01.Triangle) : ST1.Flag n × ST1.Triangle := (idx.symm x.1, ofF (idx.symm x.1).2 x.2)

theorem bwd_fwd (x : ST1.Flag n × ST1.Triangle) : bwd (fwd x) = x := by
  unfold bwd fwd; simp only [Equiv.symm_apply_apply, ofF_toF]
theorem fwd_bwd (x : Fin (cnt n) × F01.Triangle) : fwd (bwd x) = x := by
  unfold bwd fwd; simp only [Equiv.apply_symm_apply, toF_ofF]

theorem fwd_rel {x y : ST1.Flag n × ST1.Triangle} (h : FlagGluing σ x y) : (pairing σ).Rel (fwd x) (fwd y) := by
  obtain ⟨i, hi, rfl⟩ := h
  obtain ⟨j, rfl⟩ := stSide_surj x.1.2 i
  obtain ⟨t, ht⟩ := (side_iff _ _ _).mp hi
  refine ⟨(idx x.1, j), t, Prod.ext rfl ht, ?_⟩
  change (idx (across σ (stSide x.1.2 j) x.1), toF (across σ (stSide x.1.2 j) x.1).2 x.2) = _
  change _ = ((flagPair σ (idx x.1, j)).1, edge (flagPair σ (idx x.1, j)).2 (reverseParam t))
  rw [flagPair_idx, P70.across_bit, toF_not, ht, flipT_edge]

theorem bwd_rel {x y : Fin (cnt n) × F01.Triangle} (h : (pairing σ).Rel x y) : FlagGluing σ (bwd x) (bwd y) := by
  obtain ⟨⟨i, j⟩, t, rfl, rfl⟩ := h
  obtain ⟨u, rfl⟩ := idx.surjective i
  have h1 : (bwd (idx u, edge j t) : ST1.Flag n × ST1.Triangle) = (u, ofF u.2 (edge j t)) := by
    unfold bwd; simp only [Equiv.symm_apply_apply]
  refine ⟨stSide u.2 j, ?_, ?_⟩
  · simp only; rw [h1]; exact (side_iff _ _ _).mpr ⟨t, toF_ofF _ _⟩
  · simp only; rw [h1]
    change bwd ((flagPair σ (idx u, j)).1, edge (flagPair σ (idx u, j)).2 (reverseParam t)) = _
    rw [flagPair_idx, ← flipT_edge]
    unfold bwd
    simp only [Equiv.symm_apply_apply, P70.across_bit]
    refine Prod.ext rfl ?_
    simp only
    generalize edge j t = q
    cases u.2 <;> rfl

theorem eqv_map {X Y : Type*} {R : X → X → Prop} {R' : Y → Y → Prop} {f : X → Y}
    (h : ∀ x y, R x y → R' (f x) (f y)) {x y : X} (hxy : EqvGen R x y) : EqvGen R' (f x) (f y) := by
  induction hxy with
  | rel x y hr => exact .rel _ _ (h x y hr)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem fwd_continuous : Continuous (fwd : ST1.Flag n × ST1.Triangle → _) :=
  continuous_prod_of_discrete_left.mpr fun t =>
    show Continuous fun p => (idx t, toF t.2 p) from continuous_const.prodMk (toF_continuous t.2)
theorem bwd_continuous : Continuous (bwd : Fin (cnt n) × F01.Triangle → ST1.Flag n × ST1.Triangle) :=
  continuous_prod_of_discrete_left.mpr fun i =>
    show Continuous fun p => (idx.symm i, ofF (idx.symm i).2 p) from continuous_const.prodMk (ofF_continuous _)

/-- The flag surface is the surface of the pairing. -/
def flagIso : FlagSphere σ ≃ₜ (pairing σ).Space where
  toFun := Quotient.map fwd fun _ _ h => eqv_map (R := FlagGluing σ) (R' := (pairing σ).Rel) (fun _ _ h' => fwd_rel σ h') h
  invFun := Quotient.map bwd fun _ _ h => eqv_map (R := (pairing σ).Rel) (R' := FlagGluing σ) (fun _ _ h' => bwd_rel σ h') h
  left_inv x := by
    induction x using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (bwd_fwd x)
  right_inv x := by
    induction x using Quotient.inductionOn with
    | h x => exact congrArg (Quotient.mk _) (fwd_bwd x)
  continuous_toFun := fwd_continuous.quotient_map' _
  continuous_invFun := bwd_continuous.quotient_map' _

theorem flagIso_apply (t : ST1.Flag n) (p : ST1.Triangle) :
    flagIso σ (flagInclusion σ t p) = (pairing σ).face (idx t) (toF t.2 p) := rfl

/-! The corners. -/

def label (x : ST1.Flag n × Fin 3) : Vertex σ ⊕ Edge n ⊕ Face σ :=
  if x.2 = 0 then .inl ((vertexGraph σ).connectedComponentMk x.1.1)
  else if x.2 = 1 then .inr (.inl x.1.1.1)
  else .inr (.inr ((vertexGraph (faceRotation σ)).connectedComponentMk
    (if x.1.2 then edgeFlip n x.1.1 else x.1.1)))

theorem face_step (d : Dart n) : (vertexGraph (faceRotation σ)).connectedComponentMk (edgeFlip n (σ d)) =
    (vertexGraph (faceRotation σ)).connectedComponentMk d := by
  have h := P70.vertex_step (faceRotation σ) (edgeFlip n (σ d))
  have h1 : faceRotation σ (edgeFlip n (σ d)) = d := by
    simp [faceRotation, P70.edgeFlip_apply]
  rw [h1] at h
  first | exact h | exact h.symm

theorem vert_step (d : Dart n) : (vertexGraph σ).connectedComponentMk (σ d) =
    (vertexGraph σ).connectedComponentMk d := by
  have h := P70.vertex_step σ d
  first | exact h | exact h.symm

theorem flip2 (d : Dart n) : edgeFlip n (edgeFlip n d) = d := by
  simp [P70.edgeFlip_apply]

theorem label_across (t : ST1.Flag n) (i k : Fin 3) (h : barycentric (triangleCorner i) k = 0) :
    label σ (across σ k t, i) = label σ (t, i) := by
  have hik : i ≠ k := by
    rintro rfl; fin_cases i <;> simp [barycentric, triangleCorner] at h
  obtain ⟨d, b⟩ := t
  fin_cases i <;> fin_cases k <;> first | exact (hik rfl).elim | skip
  · cases b
    · change label σ (across σ 1 (d, false), 0) = label σ ((d, false), 0)
      rw [P70.across_one]; simp [label, vert_step, -SimpleGraph.ConnectedComponent.eq]
    · change label σ (across σ 1 (d, true), 0) = label σ ((d, true), 0)
      rw [P70.across_one]
      have := vert_step σ (σ.symm d)
      rw [Equiv.apply_symm_apply] at this
      simp [label, this, -SimpleGraph.ConnectedComponent.eq]
  · simp [label, P70.across_two]
  · simp [label, P70.across_zero, P70.edgeFlip_apply]
  · simp [label, P70.across_two]
  · cases b <;> simp [label, P70.across_zero, flip2]
  · cases b
    · change label σ (across σ 1 (d, false), 2) = label σ ((d, false), 2)
      rw [P70.across_one]; simp [label, face_step, -SimpleGraph.ConnectedComponent.eq]
    · change label σ (across σ 1 (d, true), 2) = label σ ((d, true), 2)
      rw [P70.across_one]
      have := face_step σ (σ.symm d)
      rw [Equiv.apply_symm_apply] at this
      simp [label, this, -SimpleGraph.ConnectedComponent.eq]

theorem label_eqv {x y : ST1.Flag n × ST1.Triangle} (h : EqvGen (FlagGluing σ) x y) :
    x.2 = y.2 ∧ ∀ i, x.2 = triangleCorner i → label σ (x.1, i) = label σ (y.1, i) := by
  induction h with
  | rel x y h =>
    obtain ⟨k, hk, rfl⟩ := h
    exact ⟨rfl, fun i hi => (label_across σ x.1 i k (hi ▸ hk)).symm⟩
  | refl x => exact ⟨rfl, fun _ _ => rfl⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun i hi => (ih.2 i (ih.1.trans hi)).symm⟩
  | trans x y z _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun i hi => (ih.2 i hi).trans (ih'.2 i (ih.1.symm.trans hi))⟩

theorem corner_inj : Function.Injective triangleCorner := by
  intro i j h
  have h1 := congrArg (fun p : ST1.Triangle => p.val.1) h
  have h2 := congrArg (fun p : ST1.Triangle => p.val.2) h
  fin_cases i <;> fin_cases j <;> simp [triangleCorner] at h1 h2 ⊢

theorem glue_step (t : ST1.Flag n) (i k : Fin 3) (h : i ≠ k) :
    flagInclusion σ (across σ k t) (triangleCorner i) = flagInclusion σ t (triangleCorner i) := by
  refine (Quotient.sound (EqvGen.rel _ _ ⟨k, ?_, rfl⟩)).symm
  fin_cases i <;> fin_cases k <;> simp [barycentric, triangleCorner] at h ⊢

theorem corner_eq_iff (x y : ST1.Flag n × Fin 3) :
    flagInclusion σ x.1 (triangleCorner x.2) = flagInclusion σ y.1 (triangleCorner y.2) ↔
      label σ x = label σ y := by
  obtain ⟨⟨d, b⟩, i⟩ := x
  obtain ⟨⟨d', b'⟩, j⟩ := y
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := label_eqv σ (Quotient.exact h)
    have hij : i = j := corner_inj h1
    subst hij
    exact h2 i rfl
  · intro h
    have bits : ∀ (d : Dart n) (b : Bool) (i : Fin 3), i ≠ 2 → flagInclusion σ (d, b) (triangleCorner i) =
        flagInclusion σ (d, false) (triangleCorner i) := by
      intro d b i hi
      cases b
      · rfl
      · have := glue_step σ (d, false) i 2 hi
        rwa [P70.across_two] at this
    have hij : i = j := by
      fin_cases i <;> fin_cases j <;> simp [label] at h ⊢
    subst hij
    fin_cases i
    · have h1 : (vertexGraph σ).Reachable d d' := by simpa [label] using h
      change flagInclusion σ (d, b) (triangleCorner 0) = flagInclusion σ (d', b') (triangleCorner 0)
      rw [bits d b 0 (by decide), bits d' b' 0 (by decide)]
      refine P70.reachable_invariant (vertexGraph σ) (fun d => flagInclusion σ (d, false) (triangleCorner 0)) ?_ h1
      have st : ∀ a, flagInclusion σ (σ a, false) (triangleCorner 0) = flagInclusion σ (a, false) (triangleCorner 0) := by
        intro a
        have := glue_step σ (a, false) 0 1 (by decide)
        rw [P70.across_one] at this
        simp only [Bool.false_eq_true, ite_false] at this
        rw [← bits (σ a) true 0 (by decide)]; exact this
      rintro a a' ⟨-, rfl | rfl⟩
      · exact (st a).symm
      · exact st a'
    · have h1 : d.1 = d'.1 := by simpa [label] using h
      change flagInclusion σ (d, b) (triangleCorner 1) = flagInclusion σ (d', b') (triangleCorner 1)
      rw [bits d b 1 (by decide), bits d' b' 1 (by decide)]
      by_cases h2 : d.2 = d'.2
      · rw [Prod.ext h1 h2]
      · have h3 : d' = edgeFlip n d := by
          rw [P70.edgeFlip_apply]
          exact Prod.ext h1.symm (by revert h2; cases d.2 <;> cases d'.2 <;> simp)
        have := glue_step σ (d, false) 1 0 (by decide)
        rw [P70.across_zero] at this
        rw [h3, ← bits (edgeFlip n d) true 1 (by decide)]; exact this.symm
    · let c : Dart n → Bool → Dart n := fun d b => if b then edgeFlip n d else d
      have h1 : (vertexGraph (faceRotation σ)).Reachable (c d b) (c d' b') := by simpa [label, c] using h
      have red : ∀ (d : Dart n) (b : Bool), flagInclusion σ (d, b) (triangleCorner 2) =
          flagInclusion σ (c d b, false) (triangleCorner 2) := by
        intro d b
        cases b
        · rfl
        · have := glue_step σ (d, true) 2 0 (by decide)
          rw [P70.across_zero] at this
          exact this.symm
      change flagInclusion σ (d, b) (triangleCorner 2) = flagInclusion σ (d', b') (triangleCorner 2)
      rw [red d b, red d' b']
      refine P70.reachable_invariant _ (fun d => flagInclusion σ (d, false) (triangleCorner 2)) ?_ h1
      have st : ∀ a, flagInclusion σ (faceRotation σ a, false) (triangleCorner 2) =
          flagInclusion σ (a, false) (triangleCorner 2) := by
        intro a
        have := glue_step σ (faceRotation σ a, false) 2 1 (by decide)
        rw [P70.across_one] at this
        simp only [Bool.false_eq_true, ite_false] at this
        have h2 : σ (faceRotation σ a) = edgeFlip n a := by simp [faceRotation]
        rw [h2, red (edgeFlip n a) true] at this
        simp only [c, ite_true, flip2] at this
        exact this.symm
      rintro a a' ⟨-, rfl | rfl⟩
      · exact (st a).symm
      · exact st a'

theorem label_surjective : Function.Surjective (label σ) := by
  rintro (v | e | f)
  · induction v using SimpleGraph.ConnectedComponent.ind with
    | _ d => exact ⟨((d, false), 0), by simp [label]⟩
  · exact ⟨(((e, false), false), 1), by simp [label]⟩
  · induction f using SimpleGraph.ConnectedComponent.ind with
    | _ d => exact ⟨((d, false), 2), by simp [label]⟩

theorem conePoints_ncard : (conePoints σ).ncard =
    vertexCount σ + ((n : ℕ) + vertexCount (faceRotation σ)) := by
  let g : ST1.Flag n × Fin 3 → FlagSphere σ := fun x => flagInclusion σ x.1 (triangleCorner x.2)
  have h1 : conePoints σ = range g := by
    ext x; constructor
    · rintro ⟨t, i, rfl⟩; exact ⟨(t, i), rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
  let e : (Vertex σ ⊕ Edge n ⊕ Face σ) → FlagSphere σ := fun w => g (Function.surjInv (label_surjective σ) w)
  have he : Function.Injective e := by
    intro w w' h
    have := (corner_eq_iff σ _ _).mp h
    exact (Function.surjInv_eq (label_surjective σ) w).symm.trans
      (this.trans (Function.surjInv_eq (label_surjective σ) w'))
  have hr : range g = range e := by
    ext x; constructor
    · rintro ⟨y, rfl⟩
      exact ⟨label σ y, (corner_eq_iff σ _ _).mpr (Function.surjInv_eq (label_surjective σ) _)⟩
    · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
  rw [h1, hr, ← image_univ, ncard_image_of_injective _ he, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
  rfl

theorem corner_to (b : Bool) (i : Fin 3) : ∃ j, toF b (triangleCorner i) = corner j := by
  cases b
  · exact ⟨i, by fin_cases i <;> rfl⟩
  · fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩

theorem corner_of (b : Bool) (j : Fin 3) : ∃ i, toF b (triangleCorner i) = corner j := by
  cases b
  · exact ⟨j, by fin_cases j <;> rfl⟩
  · fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩

theorem vertices_eq : (pairing σ).vertices = flagIso σ '' conePoints σ := by
  ext x; constructor
  · rintro ⟨⟨i, j⟩, rfl⟩
    obtain ⟨t, rfl⟩ := idx.surjective i
    obtain ⟨i, hi⟩ := corner_of t.2 j
    exact ⟨_, ⟨t, i, rfl⟩, by rw [flagIso_apply, hi]⟩
  · rintro ⟨_, ⟨t, i, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := corner_to t.2 i
    exact ⟨(idx t, j), by rw [flagIso_apply, hj]⟩

/-! Connectedness. -/

theorem pairing_linked (hσ : ∀ x y, (clusterGraph σ Finset.univ).Reachable x y) :
    ∀ A : Finset (Fin (cnt n)), A.Nonempty → A ≠ Finset.univ →
      ∃ s : Fin (cnt n) × Fin 3, s.1 ∈ A ∧ ((pairing σ).pair s).1 ∉ A := by
  intro A hA hA'
  by_contra hn
  push Not at hn
  apply hA'
  let S : ST1.Flag n → Prop := fun t => idx t ∈ A
  have step : ∀ t i, S t → S (across σ i t) := by
    intro t i ht
    obtain ⟨j, rfl⟩ := stSide_surj t.2 i
    have := hn (idx t, j) ht
    change (flagPair σ (idx t, j)).1 ∈ A at this
    rwa [flagPair_idx] at this
  let D : Dart n → Prop := fun d => ∀ b, S (d, b)
  have both : ∀ d b, S (d, b) → D d := by
    intro d b h b'
    by_cases hb : b' = b
    · rwa [hb]
    · have h1 := step _ 2 h
      rw [P70.across_two] at h1
      have : b' = !b := by revert hb; cases b <;> cases b' <;> simp
      rwa [this]
  have Ds : ∀ d, D (σ d) = D d := by
    intro d; apply propext; constructor
    · intro h
      have h1 := step _ 1 (h true)
      rw [P70.across_one] at h1
      simp only [ite_true, Equiv.symm_apply_apply] at h1
      exact both _ _ h1
    · intro h
      have h1 := step _ 1 (h false)
      rw [P70.across_one] at h1
      simp only [Bool.false_eq_true, ite_false] at h1
      exact both _ _ h1
  have De : ∀ d, D d → D (edgeFlip n d) := by
    intro d h
    have h1 := step _ 0 (h false)
    rw [P70.across_zero] at h1
    exact both _ _ h1
  have De' : ∀ d, D (edgeFlip n d) = D d := fun d =>
    propext ⟨fun h => by have := De _ h; rwa [flip2] at this, De d⟩
  have all : ∀ d d', D d = D d' := by
    intro d d'
    refine P70.reachable_invariant (clusterGraph σ Finset.univ) D ?_ (hσ d d')
    rintro a a' ⟨-, (rfl | ⟨-, rfl⟩) | (rfl | ⟨-, rfl⟩)⟩
    · exact (Ds a).symm
    · exact (De' a).symm
    · exact Ds a'
    · exact De' a'
  obtain ⟨i, hi⟩ := hA
  obtain ⟨⟨d, b⟩, rfl⟩ := idx.surjective i
  have hd : D d := both d b hi
  refine Finset.eq_univ_iff_forall.mpr fun i => ?_
  obtain ⟨⟨d', b'⟩, rfl⟩ := idx.surjective i
  exact (all d d').mp hd b'

end CriticalFK.P266

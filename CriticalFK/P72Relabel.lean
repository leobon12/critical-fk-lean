import CriticalFK.P72Quot
import CriticalFK.ST1FiniteModel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin

/-! Relabellings act freely on labelled maps, so sums over rooted classes are
sums over labelled maps divided by the number of relabellings. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P72
open ST1

theorem p_inv {α : Type} (p : Equiv.Perm α) (a : α) : p (p⁻¹ a) = a := p.apply_symm_apply a
theorem inv_p {α : Type} (p : Equiv.Perm α) (a : α) : p⁻¹ (p a) = a := p.symm_apply_apply a

section
variable {n : ℕ+}

/-- Relabellings: they respect edges and fix the root dart. -/
def G (n : ℕ+) : Subgroup (Equiv.Perm (Dart n)) where
  carrier := {p | p (root n) = root n ∧ ∀ d, p (edgeFlip n d) = edgeFlip n (p d)}
  one_mem' := ⟨rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro p q ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [Equiv.Perm.mul_apply, h3, h1], fun d => by
      rw [Equiv.Perm.mul_apply, h4, h2]; rfl⟩
  inv_mem' := by
    rintro p ⟨h1, h2⟩
    refine ⟨by rw [Equiv.Perm.inv_eq_iff_eq, h1], fun d => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, h2, p_inv]

theorem G_edge (p : G n) (a b : Dart n) (h : a.1 = b.1) : (p.1 a).1 = (p.1 b).1 := by
  by_cases hb : a.2 = b.2
  · rw [Prod.ext h hb]
  · have : a = edgeFlip n b := by
      rw [flip_apply]; refine Prod.ext h ?_
      cases ha2 : a.2 <;> cases hb2 : b.2 <;> simp_all
    rw [this, p.2.2, flip_apply]

def moveEdges (p : G n) (A : Finset (Edge n)) : Finset (Edge n) :=
  Finset.univ.filter (fun i => ((p⁻¹).1 (i, false)).1 ∈ A)

theorem mem_moveEdges (p : G n) (A : Finset (Edge n)) (a : Dart n) :
    (p.1 a).1 ∈ moveEdges p A ↔ a.1 ∈ A := by
  simp only [moveEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [G_edge p⁻¹ ((p.1 a).1, false) (p.1 a) rfl]
  change (p.1⁻¹ (p.1 a)).1 ∈ A ↔ _
  rw [inv_p]

def conj (p : G n) (σ : Rotation n) : Rotation n := p.1 * σ * p.1⁻¹

theorem conj_apply (p : G n) (σ : Rotation n) (a : Dart n) : conj p σ (p.1 a) = p.1 (σ a) := by
  simp [conj]

theorem k_iso (p : G n) (σ τ : Rotation n) (A B : Finset (Edge n))
    (h : ∀ a, p.1 (σ a) = τ (p.1 a)) (hA : ∀ a : Dart n, a.1 ∈ A ↔ (p.1 a).1 ∈ B) :
    k σ A = k τ B := by
  rw [k_eq, k_eq]
  refine Nat.card_congr (quotCongr p.1 (fun a b => ?_))
  simp only [crel, ← h, ← p.2.2, p.1.injective.eq_iff, ← hA]

theorem face_iso (p : G n) (σ τ : Rotation n) (h : ∀ a, p.1 (σ a) = τ (p.1 a)) (a : Dart n) :
    p.1 (faceRotation σ a) = faceRotation τ (p.1 a) := by
  apply τ.injective; rw [← h, rot_face, rot_face, p.2.2]

theorem ell_iso (p : G n) (σ τ : Rotation n) (A B : Finset (Edge n))
    (h : ∀ a, p.1 (σ a) = τ (p.1 a)) (hA : ∀ a : Dart n, a.1 ∈ A ↔ (p.1 a).1 ∈ B) :
    ell σ A = ell τ B := by
  unfold ell dualEdges
  rw [k_iso p σ τ A B h hA, k_iso p _ _ Aᶜ Bᶜ (face_iso p σ τ h) (fun a => by
    rw [Finset.mem_compl, Finset.mem_compl, hA])]

theorem vertexCount_k (σ : Rotation n) : vertexCount σ = k σ ∅ := by
  rw [vertexCount_eq, k_eq]; congr 2; funext x y; simp [vrel, crel]

theorem planar_iso (p : G n) (σ τ : Rotation n) (h : ∀ a, p.1 (σ a) = τ (p.1 a))
    (hσ : Planar σ) : Planar τ := by
  constructor
  · rw [connected_iff]
    intro x y
    have h1 := (connected_iff σ).1 hσ.1 (p.1⁻¹ x) (p.1⁻¹ y)
    have h2 := congrArg (quotCongr p.1 (r := crel σ Finset.univ) (s := crel τ Finset.univ)
      (fun a b => by simp only [crel, ← h, ← p.2.2, p.1.injective.eq_iff, Finset.mem_univ])) h1
    change Quot.mk _ (p.1 (p.1⁻¹ x)) = Quot.mk _ (p.1 (p.1⁻¹ y)) at h2
    rwa [p_inv, p_inv] at h2
  · rw [← hσ.2]; simp only [vertexCount_k]
    rw [k_iso p σ τ ∅ ∅ h (by simp), k_iso p _ _ ∅ ∅ (face_iso p σ τ h) (by simp)]

def act (p : G n) (x : Decorated n) : Decorated n :=
  (⟨conj p x.1.val, planar_iso p _ _ (fun a => (conj_apply p _ a).symm) x.1.property⟩,
    moveEdges p x.2)

theorem act_rot (p : G n) (x : Decorated n) (a : Dart n) :
    (act p x).1.val (p.1 a) = p.1 (x.1.val a) := conj_apply p _ a
theorem act_mem (p : G n) (x : Decorated n) (a : Dart n) :
    (p.1 a).1 ∈ (act p x).2 ↔ a.1 ∈ x.2 := mem_moveEdges p _ a

theorem isom_act (p : G n) (x : Decorated n) : Isom x (act p x) :=
  ⟨p.1, p.2.1, p.2.2, fun a => (act_rot p x a).symm, fun a => (act_mem p x a).symm⟩

theorem act_ext (p : G n) (x y : Decorated n) (h : ∀ a, p.1 (x.1.val a) = y.1.val (p.1 a))
    (h' : ∀ a : Dart n, a.1 ∈ x.2 ↔ (p.1 a).1 ∈ y.2) : act p x = y := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · ext1 a
    obtain ⟨b, rfl⟩ := p.1.surjective a
    rw [act_rot, h]
  · ext i
    obtain ⟨b, hb⟩ := p.1.surjective (i, false)
    have h1 := act_mem p x b
    rw [hb] at h1; rw [h1, h', hb]

theorem isom_iff_act (x y : Decorated n) : Isom x y ↔ ∃ p : G n, act p x = y := by
  constructor
  · rintro ⟨p, hr, hf, hv, ha⟩
    exact ⟨⟨p, hr, hf⟩, act_ext _ _ _ hv ha⟩
  · rintro ⟨p, rfl⟩; exact isom_act p x

theorem ell_act (p : G n) (x : Decorated n) :
    ell (act p x).1.val (act p x).2 = ell x.1.val x.2 :=
  (ell_iso p _ _ _ _ (fun a => (act_rot p x a).symm) (fun a => (act_mem p x a).symm)).symm

theorem act_injective (p : G n) : Function.Injective (act p) := by
  intro x y h
  refine Prod.ext (Subtype.ext ?_) ?_
  · ext1 a
    apply p.1.injective; rw [← act_rot, ← act_rot, h]
  · ext i; rw [← act_mem p x (i, false), ← act_mem p y (i, false), h]

/-- Rooted connected maps have no nontrivial automorphism. -/
theorem rigid (x : Decorated n) (p q : G n) (h : act p x = act q x) : p = q := by
  have hs : ∀ a, Relation.EqvGen (crel x.1.val Finset.univ) a (root n) → p.1 a = q.1 a := by
    have key : ∀ a b, Relation.EqvGen (crel x.1.val Finset.univ) a b →
        (p.1 a = q.1 a ↔ p.1 b = q.1 b) := by
      intro a b hab
      induction hab with
      | rel a b hr =>
        rcases hr with rfl | ⟨_, rfl⟩
        · rw [← act_rot, ← act_rot, h]
          constructor
          · intro ha; rw [ha]
          · intro ha; exact (act q x).1.val.injective ha
        · rw [p.2.2, q.2.2, (edgeFlip n).injective.eq_iff]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    intro a ha
    exact (key a _ ha).2 (p.2.1.trans q.2.1.symm)
  apply Subtype.ext; ext1 a
  exact hs a (reachable_eqvGen _ (x.1.property.1 a (root n)))

theorem act_representative_bijective :
    Function.Bijective (fun z : F n × G n => act z.2 (representative z.1)) := by
  constructor
  · rintro ⟨M, p⟩ ⟨N, q⟩ h
    change act p (representative M) = act q (representative N) at h
    have hMN : M = N := by
      rw [← Quotient.out_eq M, ← Quotient.out_eq N]
      exact Quotient.sound (isom_trans (h ▸ isom_act p (representative M))
        (isom_symm (isom_act q (representative N))))
    subst hMN
    rw [rigid _ p q h]
  · intro x
    have h : Isom (representative (Quotient.mk (mapSetoid n) x)) x :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (mapSetoid n) x))
    obtain ⟨p, hp⟩ := (isom_iff_act _ _).1 h
    exact ⟨(Quotient.mk _ x, p), hp⟩

theorem sum_labelled {R : Type*} [CommSemiring R] (f : Decorated n → R)
    (hf : ∀ p x, f (act p x) = f x) :
    ∑ x, f x = (Fintype.card (G n) : R) * ∑ M : F n, f (representative M) := by
  rw [← Function.Bijective.sum_comp act_representative_bijective, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! The number of relabellings. -/
def sgn (b : Bool) : Equiv.Perm Bool := if b then Equiv.swap false true else Equiv.refl _
theorem sgn_apply (b c : Bool) : sgn b c = xor c b := by cases b <;> cases c <;> simp [sgn]

abbrev LabData (n : ℕ+) :=
  {q : Equiv.Perm (Edge n) × (Edge n → Bool) // q.1 (root n).1 = (root n).1 ∧ q.2 (root n).1 = false}

def lab (π : Equiv.Perm (Edge n)) (ε : Edge n → Bool) : Equiv.Perm (Dart n) :=
  Equiv.prodShear π (fun i => sgn (ε i))
theorem lab_apply (π : Equiv.Perm (Edge n)) (ε : Edge n → Bool) (a : Dart n) :
    lab π ε a = (π a.1, xor a.2 (ε a.1)) := by
  rw [← sgn_apply]; rfl

theorem lab_mem (π : Equiv.Perm (Edge n)) (ε : Edge n → Bool) (h : π (root n).1 = (root n).1)
    (h' : ε (root n).1 = false) : lab π ε ∈ G n := by
  refine ⟨?_, fun d => ?_⟩
  · rw [lab_apply, h, h']; simp
  · simp only [lab_apply, flip_apply, Bool.not_xor]

theorem lab_bijective : Function.Bijective
    (fun q : LabData n => (⟨lab q.1.1 q.1.2, lab_mem _ _ q.2.1 q.2.2⟩ : G n)) := by
  constructor
  · rintro ⟨⟨π, ε⟩, h⟩ ⟨⟨π', ε'⟩, h'⟩ hh
    have h1 : ∀ i, lab π ε (i, false) = lab π' ε' (i, false) := fun i =>
      Equiv.congr_fun (congrArg Subtype.val hh) _
    simp only [lab_apply, Prod.mk.injEq, Bool.false_xor] at h1
    apply Subtype.ext; exact Prod.ext (Equiv.ext fun i => (h1 i).1) (funext fun i => (h1 i).2)
  · intro p
    have hinv : ∀ (q : G n) (i : Edge n) (b : Bool),
        q.1 (i, b) = ((q.1 (i, false)).1, xor b (q.1 (i, false)).2) := by
      intro q i b
      cases b
      · simp
      · have h := q.2.2 (i, false)
        rw [flip_apply, flip_apply] at h
        simpa using h
    let π : Equiv.Perm (Edge n) :=
      { toFun := fun i => (p.1 (i, false)).1
        invFun := fun i => ((p⁻¹).1 (i, false)).1
        left_inv := fun i => by
          change ((p⁻¹).1 ((p.1 (i, false)).1, false)).1 = i
          rw [G_edge p⁻¹ ((p.1 (i, false)).1, false) (p.1 (i, false)) rfl]
          change (p.1⁻¹ (p.1 _)).1 = i
          rw [inv_p]
        right_inv := fun i => by
          change (p.1 (((p⁻¹).1 (i, false)).1, false)).1 = i
          rw [G_edge p (((p⁻¹).1 (i, false)).1, false) ((p⁻¹).1 (i, false)) rfl]
          change (p.1 (p.1⁻¹ _)).1 = i
          rw [p_inv] }
    have hr : p.1 ((root n).1, false) = root n := p.2.1
    refine ⟨⟨(π, fun i => (p.1 (i, false)).2), ⟨?_, ?_⟩⟩, ?_⟩
    · change (p.1 ((root n).1, false)).1 = _; rw [hr]
    · change (p.1 ((root n).1, false)).2 = _; rw [hr]; rfl
    · apply Subtype.ext; ext1 a
      change lab π _ a = p.1 a
      rw [lab_apply]; exact (hinv p a.1 a.2).symm

theorem card_perm_fix (m : ℕ) :
    Fintype.card {π : Equiv.Perm (Fin (m+1)) // π 0 = 0} = m.factorial := by
  have e : {π : Equiv.Perm (Fin (m+1)) // π 0 = 0} ≃ Equiv.Perm (Fin m) :=
    (Equiv.subtypeEquiv Equiv.Perm.decomposeFin (q := fun x => x.1 = 0) (by
      intro π
      obtain ⟨⟨a, e⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective π
      rw [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.apply_symm_apply])).trans
    { toFun := fun x => x.1.2
      invFun := fun e => ⟨(0, e), rfl⟩
      left_inv := by rintro ⟨⟨a, e⟩, h⟩; simp only at h; subst h; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

theorem card_bool_fix (m : ℕ) :
    Fintype.card {ε : Fin (m+1) → Bool // ε 0 = false} = 2 ^ m := by
  have e : {ε : Fin (m+1) → Bool // ε 0 = false} ≃ (Fin m → Bool) :=
    { toFun := fun ε i => ε.1 i.succ
      invFun := fun ε => ⟨Fin.cons false ε, rfl⟩
      left_inv := by
        rintro ⟨ε, h⟩; apply Subtype.ext; funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact h.symm
        · rfl
      right_inv := fun ε => rfl }
  rw [Fintype.card_congr e]; simp

theorem card_G (m : ℕ) :
    Fintype.card (G (Nat.succPNat m)) = m.factorial * 2 ^ m := by
  rw [← Fintype.card_of_bijective lab_bijective]
  have e : LabData (Nat.succPNat m) ≃ {π : Equiv.Perm (Fin (m+1)) // π 0 = 0} ×
      {ε : Fin (m+1) → Bool // ε 0 = false} :=
    { toFun := fun q => (⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, card_perm_fix, card_bool_fix]

theorem card_G_pos (n : ℕ+) : 0 < Fintype.card (G n) := Fintype.card_pos

theorem card_G_up (n N : ℕ+) (h : (N : ℕ) = n + 1) :
    Fintype.card (G N) = 2 * n * Fintype.card (G n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = Nat.succPNat m := ⟨n.natPred, (PNat.succPNat_natPred n).symm⟩
  obtain rfl : N = Nat.succPNat (m+1) := PNat.eq h
  rw [card_G, card_G, Nat.factorial_succ, pow_succ, Nat.succPNat_coe]
  simp only [Nat.succ_eq_add_one]; ring
end
end CriticalFK.P72

import CriticalFK.P72Insert

/-! Leaf insertion for the labelled maps of ST1: the new edge gets the last label. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P72
open ST1

def up (n : ℕ+) : ℕ+ := ⟨(n : ℕ) + 1, Nat.succ_pos _⟩

section
variable {n : ℕ+}

def old (i : Edge n) : Edge (up n) := Fin.castSucc i
def new (n : ℕ+) : Edge (up n) := Fin.last n

theorem old_ne_new (i : Edge n) : old i ≠ new n := Fin.castSucc_ne_last i
theorem old_inj {i j : Edge n} : old i = old j ↔ i = j := Fin.castSucc_inj

def cutFun (a : Dart (up n)) : Dart n ⊕ Bool :=
  if h : (a.1 : ℕ) < n then .inl (⟨a.1, h⟩, a.2) else .inr a.2

def cut : Dart (up n) ≃ Dart n ⊕ Bool where
  toFun := cutFun
  invFun | .inl x => (old x.1, x.2) | .inr b => (new n, b)
  left_inv := by
    rintro ⟨i, b⟩
    by_cases h : (i : ℕ) < n
    · simp only [cutFun, h, dite_true]; rfl
    · simp only [cutFun, h, dite_false]
      refine Prod.ext (Fin.ext ?_) rfl
      have hi : (i : ℕ) < n + 1 := i.isLt
      change (n : ℕ) = i
      omega
  right_inv := by
    rintro (⟨i, b⟩ | b)
    · have h : ((old i : Edge (up n)) : ℕ) < n := i.isLt
      simp only [cutFun, h, dite_true]; rfl
    · have h : ¬ ((new n : Edge (up n)) : ℕ) < n := lt_irrefl _
      simp only [cutFun, h, dite_false]

@[simp] theorem cut_symm_inl (x : Dart n) : cut.symm (.inl x) = (old x.1, x.2) := rfl
@[simp] theorem cut_symm_inr (b : Bool) : (cut (n := n)).symm (.inr b) = (new n, b) := rfl
@[simp] theorem cut_old (x : Dart n) : cut (old x.1, x.2) = .inl x := cut.apply_symm_apply (.inl x)
@[simp] theorem cut_new (b : Bool) : cut (n := n) (new n, b) = .inr b :=
  cut.apply_symm_apply (.inr b)

theorem cut_flip (a : Dart (up n)) : cut (edgeFlip _ a) = sumFlip (edgeFlip n) (cut a) := by
  obtain ⟨x, rfl⟩ := cut.symm.surjective a
  rcases x with ⟨i, b⟩ | b
  · rw [cut_symm_inl, cut_old (i, b), sumFlip_inl, flip_apply, flip_apply]
    exact cut_old (i, !b)
  · rw [flip_apply]
    simp only [cut_symm_inr, cut_new]
    cases b <;> simp

def ins (σ : Rotation n) (d : Dart n) : Rotation (up n) :=
  (cut.trans (insPerm σ d)).trans cut.symm

theorem cut_ins (σ : Rotation n) (d : Dart n) (a : Dart (up n)) :
    cut (ins σ d a) = insPerm σ d (cut a) := cut.apply_symm_apply _
theorem cut_ins_symm (σ : Rotation n) (d : Dart n) (a : Dart (up n)) :
    cut ((ins σ d).symm a) = (insPerm σ d).symm (cut a) := by
  rw [Equiv.eq_symm_apply, ← cut_ins, Equiv.apply_symm_apply]

/-- Restriction of a set of edges to the old edges. -/
def restr (A : Finset (Edge (up n))) : Finset (Edge n) := Finset.univ.filter (fun i => old i ∈ A)
@[simp] theorem mem_restr (A : Finset (Edge (up n))) (i : Edge n) : i ∈ restr A ↔ old i ∈ A := by
  simp [restr]
theorem restr_compl (A : Finset (Edge (up n))) : restr Aᶜ = (restr A)ᶜ := by ext i; simp

abbrev openCut (A : Finset (Edge (up n))) : Dart n ⊕ Bool → Prop := fun y => (cut.symm y).1 ∈ A

theorem crel_cut (σ : Rotation n) (d : Dart n) (A : Finset (Edge (up n))) (a b : Dart (up n)) :
    crel (ins σ d) A a b ↔
      gen (insPerm σ d) (sumFlip (edgeFlip n)) (openCut A) (cut a) (cut b) := by
  simp only [crel, gen, openCut, ← cut_ins, ← cut_flip, cut.injective.eq_iff,
    Equiv.symm_apply_apply]

theorem crel_face_cut (σ : Rotation n) (d : Dart n) (A : Finset (Edge (up n)))
    (a b : Dart (up n)) :
    crel (faceRotation (ins σ d)) A a b ↔
      gen ((sumFlip (edgeFlip n)).trans (insPerm σ d).symm) (sumFlip (edgeFlip n))
        (openCut A) (cut a) (cut b) := by
  simp only [crel, gen, openCut, Equiv.trans_apply, ← cut_flip, ← cut_ins_symm, ← face_apply,
    cut.injective.eq_iff, Equiv.symm_apply_apply]

theorem gen_old (s f : Equiv.Perm (Dart n)) (A : Finset (Edge (up n))) :
    gen s f (fun x => openCut A (.inl x)) = gen s f (fun x => x.1 ∈ restr A) := by
  funext x y; simp [gen, openCut]

theorem k_ins_occ (σ : Rotation n) (d : Dart n) (A : Finset (Edge (up n))) (h : new n ∈ A) :
    k (ins σ d) A = k σ (restr A) := by
  rw [k_eq, k_eq, Nat.card_congr (quotCongr cut (crel_cut σ d A)),
    Nat.card_congr (insClusterOcc σ d (edgeFlip n) (openCut A) h), gen_old]

theorem k_ins_vac (σ : Rotation n) (d : Dart n) (A : Finset (Edge (up n))) (h : new n ∉ A) :
    k (ins σ d) A = k σ (restr A) + 1 := by
  rw [k_eq, k_eq, Nat.card_congr (quotCongr cut (crel_cut σ d A)),
    Nat.card_congr (insClusterVac σ d (edgeFlip n) (openCut A) h h), gen_old]
  have : Fintype (Quot (crel σ (restr A))) := Fintype.ofFinite _
  change Nat.card (Option (Quot (crel σ (restr A)))) = _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

theorem k_ins_face (σ : Rotation n) (d : Dart n) (A : Finset (Edge (up n))) :
    k (faceRotation (ins σ d)) A = k (faceRotation σ) (restr A) := by
  rw [k_eq, k_eq, Nat.card_congr (quotCongr cut (crel_face_cut σ d A)),
    Nat.card_congr (insFace σ d (edgeFlip n) (openCut A)), gen_old]
  rfl

theorem vertexCount_eq_k (σ : Rotation n) : vertexCount σ = k σ ∅ := by
  rw [vertexCount_eq, k_eq]
  congr 2; funext x y; simp [vrel, crel]

theorem restr_empty : restr (∅ : Finset (Edge (up n))) = ∅ := by ext; simp
theorem restr_univ : restr (Finset.univ : Finset (Edge (up n))) = Finset.univ := by ext; simp

theorem connected_iff_k (σ : Rotation n) :
    (∀ x y, (clusterGraph σ Finset.univ).Reachable x y) ↔ k σ Finset.univ = 1 := by
  rw [connected_iff, k_eq, Nat.card_eq_one_iff_unique]
  constructor
  · intro h
    refine ⟨⟨fun a b => ?_⟩, ⟨Quot.mk _ (root n)⟩⟩
    induction a using Quot.ind; induction b using Quot.ind; exact h _ _
  · rintro ⟨h, _⟩ x y; exact h.elim _ _

theorem planar_ins (σ : Rotation n) (d : Dart n) : Planar (ins σ d) ↔ Planar σ := by
  unfold Planar
  rw [connected_iff_k, connected_iff_k, k_ins_occ σ d _ (Finset.mem_univ _), restr_univ]
  simp only [vertexCount_eq_k]
  rw [k_ins_vac σ d _ (Finset.notMem_empty _), k_ins_face, restr_empty]
  have : ((up n : ℕ+) : ℕ) = n + 1 := rfl
  rw [this]; constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by omega⟩

theorem k_pos (σ : Rotation n) (A : Finset (Edge n)) : 0 < k σ A := by
  unfold k; exact Fintype.card_pos_iff.mpr ⟨(clusterGraph σ A).connectedComponentMk (root n)⟩

theorem ell_ins_occ (σ : Rotation n) (d : Dart n) (A : Finset (Edge (up n))) (h : new n ∈ A) :
    ell (ins σ d) A = ell σ (restr A) := by
  unfold ell dualEdges; rw [k_ins_occ σ d A h, k_ins_face, restr_compl]

theorem ell_ins_vac (σ : Rotation n) (d : Dart n) (A : Finset (Edge (up n))) (h : new n ∉ A) :
    ell (ins σ d) A = ell σ (restr A) + 1 := by
  unfold ell dualEdges; rw [k_ins_vac σ d A h, k_ins_face, restr_compl]
  have := k_pos σ (restr A); omega

/-! Values on darts, and the inverse operation. -/
theorem ins_leaf (σ : Rotation n) (d : Dart n) : ins σ d (new n, true) = (new n, true) := by
  apply cut.injective; rw [cut_ins, cut_new, insPerm_leaf]
theorem ins_low (σ : Rotation n) (d : Dart n) : ins σ d (new n, false) ≠ (new n, false) := by
  intro h; have := congrArg cut h
  rw [cut_ins, cut_new, insPerm_low] at this; cases this
theorem ins_fixed_old (σ : Rotation n) (d x : Dart n) :
    ins σ d (old x.1, x.2) = (old x.1, x.2) ↔ x ≠ d ∧ σ x = x := by
  rw [← cut.injective.eq_iff, cut_ins, cut_old]
  by_cases h : x = d
  · subst h; rw [insPerm_self]; simp
  · rw [insPerm_ne σ d h]; simp [h]

theorem ins_injective {σ τ : Rotation n} {d d' : Dart n} (h : ins σ d = ins τ d') :
    σ = τ ∧ d = d' := by
  apply insPerm_injective
  ext x
  have := congrArg cut (Equiv.congr_fun h (cut.symm x))
  simpa only [cut_ins, Equiv.apply_symm_apply] using this

/-- In a connected map with a nonroot edge, that edge is not an isolated segment. -/
theorem not_both_fixed (τ : Rotation n) (h : ∀ x y, (clusterGraph τ Finset.univ).Reachable x y)
    (a : Dart n) (ha : a.1 ≠ (root n).1) (h1 : τ a = a) : τ (edgeFlip n a) ≠ edgeFlip n a := by
  intro h2
  have hi : ∀ x y, Relation.EqvGen (crel τ Finset.univ) x y → (x.1 = a.1 ↔ y.1 = a.1) := by
    intro x y hxy
    have key : ∀ x, x.1 = a.1 → τ x = x := by
      intro x hx
      by_cases hb : x.2 = a.2
      · rw [Prod.ext hx hb, h1]
      · have : x = edgeFlip n a := by
          rw [flip_apply]; refine Prod.ext hx ?_
          cases hx2 : x.2 <;> cases ha2 : a.2 <;> simp_all
        rw [this, h2]
    induction hxy with
    | rel x y hr =>
      rcases hr with rfl | ⟨_, rfl⟩
      · constructor
        · intro hx; rw [key x hx]; exact hx
        · intro hx
          have h3 := key _ hx
          rw [τ.injective h3] at hx; exact hx
      · rw [flip_apply]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact ha (((hi a (root n) (reachable_eqvGen _ (h _ _))).1 rfl).symm)

theorem ins_surjective (τ : Rotation (up n)) (h : Planar τ)
    (h1 : τ (new n, true) = (new n, true)) : ∃ σ d, τ = ins σ d := by
  have h0 : (new n : Edge (up n)) ≠ (root (up n)).1 := by
    intro h; have := congrArg Fin.val h
    have hp : 0 < (n : ℕ) := n.property
    change (n : ℕ) = 0 at this; omega
  have h2 := not_both_fixed τ h.1 (new n, true) h0 h1
  rw [flip_apply] at h2
  obtain ⟨σ, d, hσ⟩ := insPerm_surjective ((cut.symm.trans τ).trans cut)
    (by simp only [Equiv.trans_apply, cut_symm_inr, h1, cut_new])
    (by
      intro h3; apply h2; apply cut.injective
      simpa only [Equiv.trans_apply, cut_symm_inr, Bool.not_true, cut_new] using h3)
  refine ⟨σ, d, ?_⟩
  ext1 a
  apply cut.injective
  rw [cut_ins, ← hσ]; simp
end
end CriticalFK.P72

import CriticalFK.P388Cycle
import CriticalFK.P388Reroot
import CriticalFK.P72Marks

/-! The split of the root vertex by one occupied edge, on labelled decorated maps:
planarity and loop number are kept, and the rooted class determines the source. -/
noncomputable section
open scoped Classical
open Function (minimalPeriod)
namespace CriticalFK.P388
open ST1 P72

section
variable {n : ℕ+}

theorem root_cut : cut (root (up n)) = .inl (root n) := cut_old (root n)

def splitRot (σ : Rotation n) (j : ℕ) : Rotation (up n) :=
  (cut.trans (spl σ (cx σ (root n) j) (cy σ (root n)))).trans cut.symm

theorem cut_split (σ : Rotation n) (j : ℕ) (a : Dart (up n)) :
    cut (splitRot σ j a) = spl σ (cx σ (root n) j) (cy σ (root n)) (cut a) :=
  cut.apply_symm_apply _
theorem cut_split_symm (σ : Rotation n) (j : ℕ) (a : Dart (up n)) :
    cut ((splitRot σ j).symm a) = (spl σ (cx σ (root n) j) (cy σ (root n))).symm (cut a) := by
  rw [Equiv.eq_symm_apply, ← cut_split, Equiv.apply_symm_apply]

theorem crel_split (σ : Rotation n) (j : ℕ) (A : Finset (Edge (up n))) (a b : Dart (up n)) :
    crel (splitRot σ j) A a b ↔ gen (spl σ (cx σ (root n) j) (cy σ (root n)))
      (sumFlip (edgeFlip n)) (openCut A) (cut a) (cut b) := by
  simp only [crel, gen, openCut, ← cut_split, ← cut_flip, cut.injective.eq_iff,
    Equiv.symm_apply_apply]

theorem crel_face_split (σ : Rotation n) (j : ℕ) (A : Finset (Edge (up n))) (a b : Dart (up n)) :
    crel (faceRotation (splitRot σ j)) A a b ↔
      gen ((sumFlip (edgeFlip n)).trans (spl σ (cx σ (root n) j) (cy σ (root n))).symm)
        (sumFlip (edgeFlip n)) (openCut A) (cut a) (cut b) := by
  simp only [crel, gen, openCut, Equiv.trans_apply, ← cut_flip, ← cut_split_symm, ← face_apply,
    cut.injective.eq_iff, Equiv.symm_apply_apply]

variable (σ : Rotation n) {j : ℕ} (hj : j + 1 < minimalPeriod σ (root n))
include hj

theorem k_split_occ (A : Finset (Edge (up n))) (h : new n ∈ A) :
    k (splitRot σ j) A = k σ (restr A) := by
  rw [k_eq, k_eq, Nat.card_congr (quotCongr cut (crel_split σ j A)),
    Nat.card_congr (cycleCluster σ (root n) hj (edgeFlip n) (openCut A) h), gen_old]

theorem k_split_face (A : Finset (Edge (up n))) (h : new n ∉ A) :
    k (faceRotation (splitRot σ j)) A = k (faceRotation σ) (restr A) := by
  rw [k_eq, k_eq, Nat.card_congr (quotCongr cut (crel_face_split σ j A)),
    Nat.card_congr (splFaces σ (cxy σ (root n) hj) (edgeFlip n) (openCut A) h h), gen_old]
  rfl

theorem k_split_empty : k (splitRot σ j) ∅ = k σ ∅ + 1 := by
  rw [k_eq, k_eq, Nat.card_congr (quotCongr cut (crel_split σ j ∅)),
    Nat.card_congr (cycleVertex σ (root n) hj (edgeFlip n) (openCut ∅)
      (fun a => Finset.notMem_empty _)), gen_old, restr_empty]
  have : Fintype (Quot (crel σ ∅)) := Fintype.ofFinite _
  change Nat.card (Option (Quot (crel σ ∅))) = _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

theorem split_planar (h : Planar σ) : Planar (splitRot σ j) := by
  unfold Planar at *
  rw [connected_iff_k] at *
  rw [k_split_occ σ hj _ (Finset.mem_univ _), restr_univ]
  simp only [vertexCount_eq_k] at *
  rw [k_split_empty σ hj, k_split_face σ hj _ (Finset.notMem_empty _), restr_empty]
  have : ((up n : ℕ+) : ℕ) = n + 1 := rfl
  rw [this]; exact ⟨h.1, by omega⟩

theorem split_period : minimalPeriod (splitRot σ j) (root (up n)) = j + 2 := by
  rw [conj_period cut.injective (cut_split σ j), root_cut, spl_period σ (root n) hj]

omit hj in
theorem restr_addEdge (A : Finset (Edge n)) (b : Bool) : restr (addEdge A b) = A := by
  ext i; simp

def splitMap (T : Decorated n) {j : ℕ} (hj : j + 1 < minimalPeriod T.1.val (root n)) :
    Decorated (up n) :=
  (⟨splitRot T.1.val j, split_planar _ hj T.1.property⟩, addEdge T.2 true)

omit hj in
/-- The FK weight is kept. -/
theorem split_ell (T : Decorated n) {j : ℕ} (hj : j + 1 < minimalPeriod T.1.val (root n)) :
    ell (splitMap T hj).1.val (splitMap T hj).2 = ell T.1.val T.2 := by
  unfold ell dualEdges
  change k (splitRot T.1.val j) (addEdge T.2 true) +
    k (faceRotation (splitRot T.1.val j)) (addEdge T.2 true)ᶜ - 1 = _
  rw [k_split_occ _ hj _ (by simp), k_split_face _ hj _ (by simp), restr_compl, restr_addEdge]

omit hj in
/-- Rooted isomorphic splits have the same place of the cut and isomorphic sources. -/
theorem split_isom {T U : Decorated n} {j l : ℕ} (hj : j + 1 < minimalPeriod T.1.val (root n))
    (hl : l + 1 < minimalPeriod U.1.val (root n)) (h : Isom (splitMap T hj) (splitMap U hl)) :
    j = l ∧ Isom T U := by
  obtain ⟨p, hr, hf, hv, hA⟩ := h
  change ∀ d, p (splitRot T.1.val j d) = splitRot U.1.val l (p d) at hv
  have hjl : j = l := by
    have h1 := conj_period p.injective hv (root (up n))
    rw [hr, split_period _ hj, split_period _ hl] at h1
    omega
  refine ⟨hjl, ?_⟩
  -- transport to the darts `Dart n ⊕ Bool`
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm (Dart n ⊕ Bool), ∀ a, ρ (cut a) = cut (p a) :=
    ⟨(cut.symm.trans p).trans cut, fun a => by simp⟩
  have rv : ∀ a, ρ (spl T.1.val (cx T.1.val (root n) j) (cy T.1.val (root n)) a) =
      spl U.1.val (cx U.1.val (root n) l) (cy U.1.val (root n)) (ρ a) := by
    intro a
    obtain ⟨a, rfl⟩ := cut.surjective a
    rw [← cut_split, hρ, hv, cut_split, hρ]
  have rf : ∀ a, ρ (sumFlip (edgeFlip n) a) = sumFlip (edgeFlip n) (ρ a) := by
    intro a
    obtain ⟨a, rfl⟩ := cut.surjective a
    rw [← cut_flip, hρ, hf, cut_flip, hρ]
  have rr : ρ (.inl (root n)) = .inl (root n) := by rw [← root_cut, hρ, hr]
  have r0 : ρ (.inr false) = .inr false := by
    have h1 := rv (.inr false)
    rw [spl_e _ _ hj, rr, ← spl_e U.1.val (root n) hl] at h1
    exact ((spl U.1.val (cx U.1.val (root n) l) (cy U.1.val (root n))).injective h1).symm
  have r1 : ρ (.inr true) = .inr true := by
    have h1 := rf (.inr false)
    rwa [r0, sumFlip_false] at h1
  have rb : ∀ b, ρ (.inr b) = .inr b := fun b => by cases b <;> assumption
  have hq : ∀ a, ∃ b, ρ (.inl a) = .inl b := by
    intro a
    cases h : ρ (.inl a) with
    | inl b => exact ⟨b, rfl⟩
    | inr b => rw [← rb b] at h; exact absurd (ρ.injective h) (by simp)
  choose q hq using hq
  have qi : Function.Injective q := fun a b hab =>
    Sum.inl.inj (ρ.injective ((hq a).trans ((congrArg Sum.inl hab).trans (hq b).symm)))
  have rj : ∀ a, ρ (jump (spl T.1.val (cx T.1.val (root n) j) (cy T.1.val (root n))) a) =
      jump (spl U.1.val (cx U.1.val (root n) l) (cy U.1.val (root n))) (ρ a) := by
    rintro (a | b)
    · rw [hq]; exact hq a
    · rw [rb]; exact (rv _).trans (by rw [rb]; rfl)
  refine ⟨Equiv.ofBijective q (Finite.injective_iff_bijective.1 qi), ?_, ?_, ?_, ?_⟩
  · exact Sum.inl.inj ((hq _).symm.trans rr)
  · intro a
    apply Sum.inl.inj (β := Bool)
    change Sum.inl (q (edgeFlip n a)) = Sum.inl (edgeFlip n (q a))
    rw [← hq, ← sumFlip_inl, rf, hq, sumFlip_inl]
  · intro a
    apply Sum.inl.inj (β := Bool)
    change Sum.inl (q (T.1.val a)) = Sum.inl (U.1.val (q a))
    rw [← hq, ← jump_spl T.1.val (root n) hj, rj, rv, hq, jump_spl U.1.val (root n) hl]
  · intro a
    change a.1 ∈ T.2 ↔ (q a).1 ∈ U.2
    have h1 := hA (cut.symm (.inl a))
    have h2 : p (cut.symm (.inl a)) = cut.symm (.inl (q a)) := by
      rw [Equiv.eq_symm_apply, ← hρ, Equiv.apply_symm_apply, hq]
    rw [h2] at h1
    change old a.1 ∈ addEdge T.2 true ↔ old (q a).1 ∈ addEdge U.2 true at h1
    rwa [old_mem_addEdge, old_mem_addEdge] at h1
end
end CriticalFK.P388

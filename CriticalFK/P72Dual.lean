import CriticalFK.P72CoreCoeff

/-! Duality exchanges occupied and vacant roots and preserves the loop number,
so the maps with an occupied root carry one half of the partition function. -/
noncomputable section
open scoped Classical
open Finset
namespace CriticalFK.P72
open ST1 S03

section
variable {n : ℕ+}

theorem doubleFace (σ : Rotation n) (x : Dart n) :
    faceRotation (faceRotation σ) (edgeFlip n x) = edgeFlip n (σ x) := by
  apply (faceRotation σ).injective
  rw [rot_face, flip_flip, face_apply, flip_flip, Equiv.symm_apply_apply]

theorem k_doubleFace (σ : Rotation n) (A : Finset (Edge n)) :
    k (faceRotation (faceRotation σ)) A = k σ A := by
  rw [k_eq, k_eq]
  refine (Nat.card_congr (quotCongr (edgeFlip n) fun a b => ?_)).symm
  simp only [crel, doubleFace, (edgeFlip n).injective.eq_iff]
  simp only [flip_apply]

theorem dual_connected (σ : Rotation n)
    (h : ∀ x y, Quot.mk (crel σ univ) x = Quot.mk (crel σ univ) y) (x y : Dart n) :
    Quot.mk (crel (faceRotation σ) univ) x = Quot.mk (crel (faceRotation σ) univ) y := by
  have hf : ∀ z, Quot.mk (crel (faceRotation σ) univ) z =
      Quot.mk (crel (faceRotation σ) univ) (edgeFlip n z) := fun z =>
    Quot.sound (Or.inr ⟨mem_univ _, rfl⟩)
  let q : Quot (crel σ univ) → Quot (crel (faceRotation σ) univ) :=
    Quot.lift (Quot.mk _) (by
      rintro a b (rfl | ⟨_, rfl⟩)
      · have h1 : Quot.mk (crel (faceRotation σ) univ) (edgeFlip n (σ a)) = Quot.mk _ a := by
          refine Quot.sound (Or.inl ?_)
          rw [face_apply, flip_flip, Equiv.symm_apply_apply]
        exact ((hf (σ a)).trans h1).symm
      · exact hf a)
  exact congrArg q (h x y)

theorem dual_isPlanar {σ : Rotation n} (h : Planar σ) : Planar (faceRotation σ) := by
  refine ⟨(connected_iff _).2 (dual_connected σ ((connected_iff σ).1 h.1)), ?_⟩
  rw [← h.2, vertexCount_k (faceRotation (faceRotation σ)), k_doubleFace, ← vertexCount_k, add_comm]

def dualMap (x : Decorated n) : Decorated n :=
  (⟨faceRotation x.1.val, dual_isPlanar x.1.property⟩, x.2ᶜ)

theorem dualMap_injective : Function.Injective (dualMap (n := n)) := by
  intro x y h
  have h1 : faceRotation x.1.val = faceRotation y.1.val :=
    congrArg (fun z : Decorated n => z.1.val) h
  have h2 : x.2ᶜ = y.2ᶜ := congrArg Prod.snd h
  refine Prod.ext (Subtype.ext ?_) (compl_injective h2)
  have h3 := mul_right_cancel (show x.1.val.symm * edgeFlip n = y.1.val.symm * edgeFlip n from h1)
  exact Equiv.symm_bijective.injective h3

theorem ell_dual (x : Decorated n) : ell (dualMap x).1.val (dualMap x).2 = ell x.1.val x.2 := by
  change k (faceRotation x.1.val) x.2ᶜ + k (faceRotation (faceRotation x.1.val)) x.2ᶜᶜ - 1 =
    k x.1.val x.2 + k (faceRotation x.1.val) x.2ᶜ - 1
  rw [k_doubleFace, compl_compl, add_comm]

def occ (x : Decorated n) : ℚ := if (root n).1 ∈ x.2 then wt x else 0

theorem occ_act (p : G n) (x : Decorated n) : occ (act p x) = occ x := by
  have h := act_mem p x (root n)
  rw [p.2.1] at h
  simp only [occ, h, wt_act]

theorem occ_half : ∑ x : Decorated n, occ x = U n 0 / 2 := by
  have hb : Function.Bijective (dualMap (n := n)) :=
    Finite.injective_iff_bijective.1 dualMap_injective
  have h1 : ∑ x : Decorated n, occ x = ∑ x : Decorated n, (wt x - occ x) := by
    rw [← Function.Bijective.sum_comp hb]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h2 : wt (dualMap x) = wt x := by unfold wt weight; rw [ell_dual]
    have h3 : (root n).1 ∈ (dualMap x).2 ↔ (root n).1 ∉ x.2 := mem_compl
    simp only [occ, h2, h3]
    by_cases h : (root n).1 ∈ x.2 <;> simp [h]
  rw [Finset.sum_sub_distrib] at h1
  have h2 : U n 0 = ∑ x : Decorated n, wt x := by simp [U]
  rw [h2]; linarith

/-- The factor one half in (3.2). -/
theorem occupied_half (n : ℕ+) :
    ((∑ M : ST1.F n, occ (representative M) : ℚ) : ℝ) = S03.Z n / 2 := by
  rw [sum_class occ occ_act, occ_half, Z_eq, u]; push_cast; ring
end
end CriticalFK.P72

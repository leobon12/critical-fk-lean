import CriticalFK.P72Dual
import CriticalFK.S19DefsExperiments
import Mathlib.Dynamics.PeriodicPts.Defs

/-! Rerooting of labelled maps; the degree as the length of a cycle. -/
noncomputable section
open scoped Classical
open Function (minimalPeriod)
namespace CriticalFK.P388
open ST1 P72

section
variable {n : ℕ+}

theorem conj_period {α β : Type} {f : α → α} {g : β → β} {p : α → β}
    (hp : Function.Injective p) (h : ∀ a, p (f a) = g (p a)) (a : α) :
    minimalPeriod f a = minimalPeriod g (p a) := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  have h1 : p (f^[n] a) = g^[n] (p a) := (Function.Semiconj.iterate_right (f := p) h n) a
  change f^[n] a = a ↔ g^[n] (p a) = p a
  rw [← h1, hp.eq_iff]

theorem same_iterate (σ : Rotation n) {a b : Dart n} (h : Relation.EqvGen (vrel σ) a b) :
    ∃ k, σ^[k] a = b := by
  have h1 : σ.SameCycle a b := by
    induction h with
    | rel a b h => exact ⟨1, by simpa using h⟩
    | refl => exact .refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨k, -, hk⟩ := h1.exists_pow_eq'
  exact ⟨k, by rw [← hk, Equiv.Perm.iterate_eq_pow]⟩

theorem period_pos (σ : Rotation n) (a : Dart n) : 0 < minimalPeriod σ a :=
  Function.minimalPeriod_pos_of_mem_periodicPts
    (σ.injective.mem_periodicPts a)

/-- The number of incidences at a vertex is the length of its cycle. -/
theorem degree_eq (σ : Rotation n) (a : Dart n) :
    S19.incidenceDegree σ a = minimalPeriod σ a := by
  have h : (Finset.univ.filter fun b => (vertexGraph σ).connectedComponentMk b =
      (vertexGraph σ).connectedComponentMk a) =
      (Finset.range (minimalPeriod σ a)).image (fun k => σ^[k] a) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := same_iterate σ
        (reachable_eqvGen _ (SimpleGraph.ConnectedComponent.exact h.symm))
      exact ⟨k % minimalPeriod σ a, Nat.mod_lt _ (period_pos σ a),
        by rw [Function.iterate_mod_minimalPeriod_eq, hk]⟩
    · rintro ⟨k, -, rfl⟩
      refine SimpleGraph.ConnectedComponent.sound ((reachable_iff_quot _ _ _).2 ?_)
      induction k with
      | zero => rfl
      | succ k ih =>
        have h1 : Quot.mk (vrel σ) (σ^[k] a) = Quot.mk (vrel σ) (σ (σ^[k] a)) := Quot.sound rfl
        rw [Function.iterate_succ_apply']; exact h1.symm.trans ih
  unfold S19.incidenceDegree
  rw [h, Finset.card_image_of_injOn, Finset.card_range]
  intro k hk l hl hkl
  exact Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := a)
    (Set.mem_Iio.2 (Finset.mem_range.1 hk)) (Set.mem_Iio.2 (Finset.mem_range.1 hl)) hkl

theorem degree_le (σ : Rotation n) (a : Dart n) : minimalPeriod σ a ≤ 2 * (n : ℕ) := by
  rw [← degree_eq]
  unfold S19.incidenceDegree
  refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
  simp [Dart, mul_comm]

/-! A relabelling of edges and directions which need not fix the root. -/
variable (π : Equiv.Perm (Edge n)) (ε : Edge n → Bool)

theorem lab_flip (d : Dart n) : lab π ε (edgeFlip n d) = edgeFlip n (lab π ε d) := by
  simp only [lab_apply, flip_apply, Bool.not_xor]

theorem lab_k (σ τ : Rotation n) (A : Finset (Edge n))
    (h : ∀ a, lab π ε (σ a) = τ (lab π ε a)) : k τ (A.map π.toEmbedding) = k σ A := by
  rw [k_eq, k_eq]
  refine (Nat.card_congr (quotCongr (lab π ε) (fun a b => ?_))).symm
  have h1 : (lab π ε a).1 ∈ A.map π.toEmbedding ↔ a.1 ∈ A := by
    rw [lab_apply, Finset.mem_map_equiv]; simp
  simp only [crel, ← h, ← lab_flip, (lab π ε).injective.eq_iff, h1]

theorem lab_face (σ τ : Rotation n) (h : ∀ a, lab π ε (σ a) = τ (lab π ε a)) (a : Dart n) :
    lab π ε (faceRotation σ a) = faceRotation τ (lab π ε a) := by
  apply τ.injective; rw [← h, rot_face, rot_face, lab_flip]

def labRot (σ : Rotation n) : Rotation n := ((lab π ε).symm.trans σ).trans (lab π ε)
theorem labRot_apply (σ : Rotation n) (a : Dart n) :
    lab π ε (σ a) = labRot π ε σ (lab π ε a) := by simp [labRot]

theorem lab_planar {σ : Rotation n} (h : Planar σ) : Planar (labRot π ε σ) := by
  have h0 := labRot_apply π ε σ
  have he : ∀ τ ρ : Rotation n, (∀ a, lab π ε (τ a) = ρ (lab π ε a)) →
      vertexCount ρ = vertexCount τ := fun τ ρ h1 => by
    rw [vertexCount_k, vertexCount_k, ← lab_k π ε τ ρ ∅ h1, Finset.map_empty]
  refine ⟨?_, ?_⟩
  · rw [connected_iff_k, ← (connected_iff_k σ).1 h.1, ← lab_k π ε σ _ Finset.univ h0]
    congr 1; ext i; simp
  · rw [he _ _ h0, he _ _ (lab_face π ε _ _ h0)]; exact h.2

def labMap (x : Decorated n) : Decorated n :=
  (⟨labRot π ε x.1.val, lab_planar π ε x.1.property⟩, x.2.map π.toEmbedding)

theorem labMap_injective : Function.Injective (labMap (n := n) π ε) := by
  intro x y h
  refine Prod.ext (Subtype.ext (Equiv.ext fun a => ?_)) ?_
  · have h1 : labRot π ε x.1.val = labRot π ε y.1.val :=
      congrArg (fun z : Decorated n => z.1.val) h
    apply (lab π ε).injective; rw [labRot_apply, h1, ← labRot_apply]
  · exact Finset.map_injective _ (congrArg Prod.snd h)

theorem labMap_ell (x : Decorated n) :
    ell (labMap π ε x).1.val (labMap π ε x).2 = ell x.1.val x.2 := by
  have h0 := labRot_apply π ε x.1.val
  have h1 : (x.2.map π.toEmbedding)ᶜ = (x.2ᶜ).map π.toEmbedding := by
    ext i; simp [Finset.mem_map_equiv]
  unfold ell dualEdges
  change k (labRot π ε x.1.val) (x.2.map _) +
    k (faceRotation (labRot π ε x.1.val)) (x.2.map _)ᶜ - 1 = _
  rw [lab_k π ε _ _ _ h0, h1, lab_k π ε _ _ _ (lab_face π ε _ _ h0)]

/-- Every dart can be made the root. -/
theorem exists_reroot (a : Dart n) : ∃ (π : Equiv.Perm (Edge n)) (ε : Edge n → Bool),
    lab π ε a = root n := by
  refine ⟨Equiv.swap a.1 (root n).1, fun _ => a.2, ?_⟩
  rw [lab_apply]
  simp [root]

/-- Weighted sums of a function of the degree do not depend on the dart. -/
theorem sum_reroot (g : ℕ → ℝ) (a : Dart n) :
    ∑ x : Decorated n, (weight x.1.val x.2 : ℝ) * g (minimalPeriod x.1.val a) =
      ∑ x : Decorated n, (weight x.1.val x.2 : ℝ) * g (minimalPeriod x.1.val (root n)) := by
  obtain ⟨π, ε, h⟩ := exists_reroot a
  rw [← Function.Bijective.sum_comp (Finite.injective_iff_bijective.1 (labMap_injective π ε))
    (fun x : Decorated n => (weight x.1.val x.2 : ℝ) * g (minimalPeriod x.1.val (root n)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold weight
  rw [labMap_ell, ← h]
  congr 2
  exact conj_period (lab π ε).injective (labRot_apply π ε x.1.val) a

/-- The same for the faces. -/
theorem sum_dual (g : ℕ → ℝ) (a : Dart n) :
    ∑ x : Decorated n, (weight x.1.val x.2 : ℝ) * g (minimalPeriod (faceRotation x.1.val) a) =
      ∑ x : Decorated n, (weight x.1.val x.2 : ℝ) * g (minimalPeriod x.1.val a) := by
  rw [← Function.Bijective.sum_comp (Finite.injective_iff_bijective.1 (dualMap_injective (n := n)))
    (fun x : Decorated n => (weight x.1.val x.2 : ℝ) * g (minimalPeriod x.1.val a))]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold weight; rw [ell_dual]; rfl
end
end CriticalFK.P388

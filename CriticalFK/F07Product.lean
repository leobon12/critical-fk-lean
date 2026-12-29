import CriticalFK.F07Defs
import Mathlib.Tactic.Abel

namespace CriticalFK.F07

theorem integral_product_splitting {B : Type*} [Fintype B] {n : ℕ} {d : B → ℕ}
    (M : IntVec n →ₗ[ℤ] ((b : B) → IntVec (d b)))
    (G : Set (IntVec n)) (hspan : Submodule.span ℤ G = ⊤)
    (hsupport : ∀ g ∈ G, SinglePatch (M g)) : SplitImage M := by
  classical
  have isolate (b : B) (y : IntVec n) : Pi.single b (M y b) ∈ LinearMap.range M := by
    let Q := (LinearMap.range M).comap
      ((LinearMap.single ℤ (fun b => IntVec (d b)) b).comp (patchMap M b))
    have hQ : Submodule.span ℤ G ≤ Q := by
      apply Submodule.span_le.mpr
      intro g hg
      change Pi.single b (M g b) ∈ LinearMap.range M
      by_cases hz : M g b = 0
      · simp [hz]
      · have heq : Pi.single b (M g b) = M g := by
          funext b'
          by_cases hb : b' = b
          · subst b'
            simp
          · have hzero : M g b' = 0 :=
              (hsupport g hg b b' (Ne.symm hb)).resolve_left hz
            simp [Pi.single_eq_of_ne hb, hzero]
        rw [heq]
        exact ⟨g, rfl⟩
    exact hQ (hspan ▸ Submodule.mem_top)
  apply le_antisymm
  · rintro x ⟨y, rfl⟩ b _
    exact ⟨y, rfl⟩
  · intro x hx
    rw [← LinearMap.sum_single_apply (fun b => IntVec (d b)) x]
    apply Submodule.sum_mem
    intro b _
    obtain ⟨y, hy⟩ := hx b (Set.mem_univ b)
    change M y b = x b at hy
    rw [← hy]
    exact isolate b y

theorem simultaneous_column_reduction {B : Type*} [Fintype B] {n k : ℕ} {d : B → ℕ}
    (M : IntVec n →ₗ[ℤ] ((b : B) → IntVec (d b))) (hsplit : SplitImage M)
    (C R : Fin k → ((b : B) → IntVec (d b)))
    (hreduce : ∀ a b, C a b - R a b ∈ LinearMap.range (patchMap M b)) :
    ∃ t : Fin k → IntVec n, ∀ (e : IntVec k) (y : IntVec n),
      M (y + ∑ a, e a • t a) + ∑ a, e a • R a = M y + ∑ a, e a • C a := by
  have hcol (a : Fin k) : C a - R a ∈ LinearMap.range M := by
    rw [hsplit]
    exact fun b _ => hreduce a b
  choose t ht using hcol
  refine ⟨t, fun e y => ?_⟩
  simp only [map_add, map_sum, map_smul, ht, smul_sub, Finset.sum_sub_distrib]
  abel

theorem affine_product {B : Type*} [Fintype B] {n : ℕ} {d : B → ℕ}
    (M : IntVec n →ₗ[ℤ] ((b : B) → IntVec (d b))) (hsplit : SplitImage M)
    (c : (b : B) → IntVec (d b)) :
    affineLattice (LinearMap.range M) c =
      Set.pi Set.univ (fun b => affineLattice (LinearMap.range (patchMap M b)) (c b)) := by
  ext x
  change x - c ∈ LinearMap.range M ↔ _
  rw [hsplit]
  rfl

theorem affineLattice_eq_iff {V : Type*} [AddCommGroup V] [Module ℤ V]
    (L : Submodule ℤ V) (c c' : V) :
    affineLattice L c = affineLattice L c' ↔ c - c' ∈ L := by
  constructor
  · intro h
    have hc : c ∈ affineLattice L c := by simp [affineLattice]
    rw [h] at hc
    exact hc
  · intro h
    ext x
    change x - c ∈ L ↔ x - c' ∈ L
    constructor
    · intro hx
      have := L.add_mem hx h
      simpa only [sub_add_sub_cancel] using this
    · intro hx
      have := L.sub_mem hx h
      simpa only [sub_sub_sub_cancel_right] using this

theorem fixed_coordinate_fibers {B : Type*} [Fintype B] {n : ℕ} {d r : B → ℕ}
    (M : IntVec n →ₗ[ℤ] ((b : B) → IntVec (d b))) (hsplit : SplitImage M)
    (P : (b : B) → IntVec (d b) →ₗ[ℤ] IntVec (r b))
    (c x₀ : (b : B) → IntVec (d b)) (hx₀ : x₀ ∈ affineLattice (LinearMap.range M) c) :
    {x | x ∈ affineLattice (LinearMap.range M) c ∧ ∀ b, P b (x b) = P b (x₀ b)} =
      Set.pi Set.univ (fun b => affineLattice
        (LinearMap.range (patchMap M b) ⊓ LinearMap.ker (P b)) (x₀ b)) := by
  have hcenter : affineLattice (LinearMap.range M) c =
      affineLattice (LinearMap.range M) x₀ :=
    ((affineLattice_eq_iff _ x₀ c).mpr hx₀).symm
  rw [hcenter, affine_product M hsplit]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
    affineLattice, Submodule.mem_inf, LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact forall_and.symm

theorem free_retained_coordinates {B : Type*} [Fintype B] {n : ℕ} {d r : B → ℕ}
    (M : IntVec n →ₗ[ℤ] ((b : B) → IntVec (d b))) (hsplit : SplitImage M)
    (P : (b : B) → IntVec (d b) →ₗ[ℤ] IntVec (r b))
    (hfree : ∀ b z, ∃ y, P b (M y b) = z)
    (c : (b : B) → IntVec (d b)) (z : (b : B) → IntVec (r b)) :
    ∃ x ∈ affineLattice (LinearMap.range M) c, ∀ b, P b (x b) = z b := by
  choose y hy using fun b => hfree b (z b - P b (c b))
  refine ⟨fun b => M (y b) b + c b, ?_, ?_⟩
  · rw [affine_product M hsplit]
    intro b _
    change M (y b) b + c b - c b ∈ LinearMap.range (patchMap M b)
    simpa only [add_sub_cancel_right] using
      (show M (y b) b ∈ LinearMap.range (patchMap M b) from ⟨y b, rfl⟩)
  · intro b
    simp only [map_add, hy, sub_add_cancel]

end CriticalFK.F07

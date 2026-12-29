import CriticalFK.P1298Plan

/-! P1428: the integer splitting behind `P1298.Gap3`. A ℤ-linear map M of lattices has a linear
integer section on its range; the section extends to a real linear map (ℝ is divisible), and a
ℤ-basis of the kernel gives an injective real linear map. -/
noncomputable section
open Set
open scoped BigOperators
namespace CriticalFK.P1428

/-- Coordinatewise cast. -/
def ic {ι : Type*} (x : ι → ℤ) : ι → ℝ := fun i => (x i : ℝ)

theorem ic_add {ι : Type*} (x y : ι → ℤ) : ic (x + y) = ic x + ic y := by
  funext i; simp [ic]

/-- `ic` as a ℤ-linear map. -/
def icL (ι : Type*) : (ι → ℤ) →ₗ[ℤ] (ι → ℝ) where
  toFun := ic
  map_add' := ic_add
  map_smul' c x := by funext i; simp [ic]

/-- Real extension of an integer linear map. -/
def ext {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : (ι → ℤ) →ₗ[ℤ] V) : (ι → ℝ) →ₗ[ℝ] V := by
  classical exact ∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).smulRight (f (Pi.single i 1))

theorem ext_ic {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : (ι → ℤ) →ₗ[ℤ] V) (x : ι → ℤ) : ext f (ic x) = f x := by
  classical
  conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
  simp only [ext, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, ic]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_smul_eq_zsmul, ← map_zsmul]
  congr 1
  rw [← Pi.single_smul]; simp

theorem linear_ext {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f g : (ι → ℝ) →ₗ[ℝ] V} (h : ∀ x : ι → ℤ, f (ic x) = g (ic x)) : f = g := by
  classical
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
  have e : ic (Pi.single i 1 : ι → ℤ) = Pi.single i 1 := by
    funext j; by_cases hj : j = i
    · subst hj; simp [ic]
    · simp [ic, hj]
  simpa [e] using h (Pi.single i 1)

/-- A homomorphism from a subgroup into a real vector space of functions extends. -/
theorem extend {k D : ℕ} (N : Submodule ℤ (Fin k → ℤ)) (f : N →ₗ[ℤ] (Fin D → ℝ)) :
    ∃ g : (Fin k → ℤ) →ₗ[ℤ] (Fin D → ℝ), ∀ v : N, g v = f v := by
  have hB : Module.Baer ℤ (Fin D → ℝ) := Module.Baer.of_divisible _ 
  obtain ⟨g, hg⟩ := hB.extension_property N.subtype N.injective_subtype f
  exact ⟨g, fun v => LinearMap.congr_fun hg v⟩

theorem splitting {D k : ℕ} (M : (Fin D → ℤ) →ₗ[ℤ] (Fin k → ℤ)) :
    ∃ (A : (Fin k → ℝ) →ₗ[ℝ] (Fin D → ℝ))
      (L : (Fin (Module.finrank ℤ (LinearMap.ker M)) → ℝ) →ₗ[ℝ] (Fin D → ℝ))
      (s : (Fin k → ℤ) → (Fin D → ℤ))
      (b : (Fin (Module.finrank ℤ (LinearMap.ker M)) → ℤ) → (Fin D → ℤ)),
      Function.Injective L ∧ Function.Injective b ∧ (∀ n, ic (b n) = L (ic n)) ∧
      (∀ v ∈ LinearMap.range M, ic (s v) = A (ic v)) ∧
      ∀ v ∈ LinearMap.range M, ∀ Y, M Y = v ↔ ∃ n, s v + b n = Y := by
  classical
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property M.rangeRestrict
    (LinearMap.id : LinearMap.range M →ₗ[ℤ] _) M.surjective_rangeRestrict
  have hσ' : ∀ v : LinearMap.range M, M (σ v) = v := fun v =>
    congrArg Subtype.val (LinearMap.congr_fun hσ v)
  let β := Module.finBasis ℤ (LinearMap.ker M)
  let bl : (Fin (Module.finrank ℤ (LinearMap.ker M)) → ℤ) →ₗ[ℤ] (Fin D → ℤ) :=
    (LinearMap.ker M).subtype ∘ₗ β.equivFun.symm.toLinearMap
  have hb0 : ∀ n, M (bl n) = 0 := fun n => (β.equivFun.symm n).2
  let q : (Fin D → ℤ) →ₗ[ℤ] LinearMap.ker M :=
    LinearMap.codRestrict _ (LinearMap.id - σ ∘ₗ M.rangeRestrict) fun w => by
      rw [LinearMap.mem_ker]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, hσ']
      simp
  let R : (Fin D → ℤ) →ₗ[ℤ] (Fin (Module.finrank ℤ (LinearMap.ker M)) → ℤ) :=
    β.equivFun.toLinearMap ∘ₗ q
  have hR : ∀ n, R (bl n) = n := by
    intro n
    have h1 : q (bl n) = β.equivFun.symm n := by
      apply Subtype.ext
      have h2 : M.rangeRestrict (bl n) = 0 := Subtype.ext (hb0 n)
      change bl n - σ (M.rangeRestrict (bl n)) = _
      rw [h2, map_zero, sub_zero]; rfl
    change β.equivFun (q (bl n)) = n
    rw [h1]; exact β.equivFun.apply_symm_apply n
  obtain ⟨g, hg⟩ := extend (LinearMap.range M) (icL (Fin D) ∘ₗ σ)
  refine ⟨ext g, ext (icL _ ∘ₗ bl),
    fun v => if h : v ∈ LinearMap.range M then σ ⟨v, h⟩ else 0, bl, ?_,
    Function.LeftInverse.injective hR, fun n => ?_, fun v hv => ?_, fun v hv Y => ?_⟩
  · have hc : ext (icL _ ∘ₗ R) ∘ₗ ext (icL _ ∘ₗ bl) = LinearMap.id := by
      refine linear_ext fun n => ?_
      have h1 : ext (icL _ ∘ₗ bl) (ic n) = ic (bl n) := ext_ic _ n
      have h2 : ext (icL _ ∘ₗ R) (ic (bl n)) = ic (R (bl n)) := ext_ic _ _
      rw [LinearMap.comp_apply, h1, h2, hR]; rfl
    exact Function.LeftInverse.injective (LinearMap.congr_fun hc)
  · exact (ext_ic (icL _ ∘ₗ bl) n).symm
  · rw [ext_ic]; simp only [dite_eq_left hv]; exact (hg ⟨v, hv⟩).symm
  · simp only [dite_eq_left hv]
    constructor
    · intro hY
      have hm : Y - σ ⟨v, hv⟩ ∈ LinearMap.ker M := by
        rw [LinearMap.mem_ker, map_sub, hσ', hY]; exact sub_self v
      refine ⟨β.equivFun ⟨_, hm⟩, ?_⟩
      have : bl (β.equivFun ⟨_, hm⟩) = Y - σ ⟨v, hv⟩ := by
        change ((β.equivFun.symm (β.equivFun ⟨_, hm⟩) : LinearMap.ker M) : Fin D → ℤ) = _
        rw [LinearEquiv.symm_apply_apply]
      rw [this]; abel
    · rintro ⟨n, rfl⟩
      rw [map_add, hσ', hb0, add_zero]

end CriticalFK.P1428

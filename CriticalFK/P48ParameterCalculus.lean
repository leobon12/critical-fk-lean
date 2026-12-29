import CriticalFK.P48MobiusSmooth
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P48

theorem smooth_partial_iteratedFDeriv
    {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : A × E → F} {x : A × E}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (m : ℕ) :
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : A × E => iteratedFDeriv ℝ m (fun z => f (p.1, z)) p.2) x := by
  induction m with
  | zero =>
    exact hf.continuousLinearMap_comp
      ((continuousMultilinearCurryFin0 ℝ E F).symm : _ →L[ℝ] E [×0]→L[ℝ] F)
  | succ m ih =>
    have h : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : (A × E) × E =>
          iteratedFDeriv ℝ m (fun z => f (p.1.1, z)) p.2) (x, x.2) :=
      ih.comp (x, x.2) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
    have h' : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p : A × E => fderiv ℝ
          (fun z => iteratedFDeriv ℝ m (fun w => f (p.1, w)) z) p.2) x :=
      h.fderiv (f := fun p z => iteratedFDeriv ℝ m (fun w => f (p.1, w)) z)
        contDiffAt_snd (by simp)
    exact h'.continuousLinearMap_comp
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F).symm :
        _ →L[ℝ] E [×(m + 1)]→L[ℝ] F)

theorem compact_parameter_neighborhood
    {A E : Type*} [TopologicalSpace A] [TopologicalSpace E]
    {D : Set (A × E)} (hD : IsOpen D) {a : A} {K : Set E}
    (hK : IsCompact K) (ha : ∀ z ∈ K, (a, z) ∈ D) :
    ∃ U : Set A, IsOpen U ∧ a ∈ U ∧ U ×ˢ K ⊆ D := by
  obtain ⟨U, V, hU, hV, haU, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hD (by
      rintro ⟨x, z⟩ ⟨hx, hz⟩
      have hx' : x = a := hx
      subst x
      exact ha z hz)
  exact ⟨U, hU, haU (mem_singleton a), (prod_mono Subset.rfl hKV).trans hUV⟩

theorem compact_parameter_uniform
    {A E F : Type*} [TopologicalSpace A] [TopologicalSpace E] [UniformSpace F]
    {f : A → E → F} {U : Set A} {K : Set E} {a : A}
    (hK : IsCompact K) (hU : U ∈ 𝓝 a)
    (hf : ContinuousOn f.uncurry (U ×ˢ K)) :
    TendstoUniformlyOn f (f a) (𝓝 a) K := by
  intro u hu
  obtain ⟨v, hv, h⟩ := hK.mem_uniformity_of_prod hf (mem_of_mem_nhds hU)
    (symmetrize_mem_uniformity hu)
  rw [nhdsWithin_eq_nhds.mpr hU] at hv
  filter_upwards [hv] with p hp z hz
  exact (h p hp z hz).2

theorem smooth_partial_uniform
    {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : A × E → F} {D : Set (A × E)} (hD : IsOpen D)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D) {a : A} {K : Set E}
    (hK : IsCompact K) (ha : ∀ z ∈ K, (a, z) ∈ D) (m : ℕ) :
    TendstoUniformlyOn
      (fun p z => iteratedFDeriv ℝ m (fun w => f (p, w)) z)
      (iteratedFDeriv ℝ m (fun w => f (a, w))) (𝓝 a) K := by
  obtain ⟨U, hU, haU, hUK⟩ := compact_parameter_neighborhood hD hK ha
  apply compact_parameter_uniform hK (hU.mem_nhds haU)
  intro p hp
  exact (smooth_partial_iteratedFDeriv
    ((hf p (hUK hp)).contDiffAt (hD.mem_nhds (hUK hp))) m).continuousAt.continuousWithinAt

end CriticalFK.P48

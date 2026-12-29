import CriticalFK.P29LineAC
import Mathlib.Topology.OpenPartialHomeomorph.Composition

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P29

theorem outerRadius_comp_isometry (f : ℂ → ℂ) (e : ℂ ≃ᵢ ℂ) (x : ℂ) (r : ℝ) :
    S16.outerRadius (f ∘ e) x r = S16.outerRadius f (e x) r := by
  apply le_antisymm
  · apply iSup_le
    intro z
    exact le_iSup_of_le ⟨e z, by simpa only [mem_sphere, e.dist_eq] using z.property⟩ le_rfl
  · apply iSup_le
    intro z
    have hz : e.symm z ∈ sphere x r := by
      simpa only [mem_sphere, ← e.dist_eq (e.symm z) x, e.apply_symm_apply] using z.property
    exact le_iSup_of_le ⟨e.symm z, hz⟩ (by simp only [Function.comp_apply, e.apply_symm_apply, le_refl])

theorem innerRadius_comp_isometry (f : ℂ → ℂ) (e : ℂ ≃ᵢ ℂ) (x : ℂ) (r : ℝ) :
    S16.innerRadius (f ∘ e) x r = S16.innerRadius f (e x) r := by
  apply le_antisymm
  · apply le_iInf
    intro z
    have hz : e.symm z ∈ sphere x r := by
      simpa only [mem_sphere, ← e.dist_eq (e.symm z) x, e.apply_symm_apply] using z.property
    exact iInf_le_of_le ⟨e.symm z, hz⟩ (by simp only [Function.comp_apply, e.apply_symm_apply, le_refl])
  · apply le_iInf
    intro z
    exact iInf_le_of_le ⟨e z, by simpa only [mem_sphere, e.dist_eq] using z.property⟩ le_rfl

theorem quarterEccentricity_comp_isometry (f : ℂ → ℂ) (e : ℂ ≃ᵢ ℂ) (x : ℂ) :
    S16.quarterEccentricity (f ∘ e) x = S16.quarterEccentricity f (e x) := by
  simp only [S16.quarterEccentricity, outerRadius_comp_isometry, innerRadius_comp_isometry]

/-- Exchange of the two Cartesian coordinates. -/
def coordinateSwap : ℂ ≃ᵢ ℂ where
  toFun z := Complex.mk z.im z.re
  invFun z := Complex.mk z.im z.re
  left_inv z := by rfl
  right_inv z := by rfl
  isometry_toFun := Isometry.of_dist_eq (fun z w => by
    change dist (Complex.mk z.im z.re) (Complex.mk w.im w.re) =
      dist (Complex.mk z.re z.im) (Complex.mk w.re w.im)
    simp only [Complex.dist_mk]
    rw [add_comm])

@[simp] theorem coordinateSwap_apply (z : ℂ) : coordinateSwap z = Complex.mk z.im z.re := rfl

@[simp] theorem coordinateSwap_symm : coordinateSwap.symm = coordinateSwap := rfl

/-- Precomposition preserves the metric hypothesis exactly. -/
def precomposeIsometry (f : OpenPartialHomeomorph ℂ ℂ) (e : ℂ ≃ᵢ ℂ) :
    OpenPartialHomeomorph ℂ ℂ := e.toHomeomorph.toOpenPartialHomeomorph.trans f

@[simp] theorem precomposeIsometry_apply (f : OpenPartialHomeomorph ℂ ℂ) (e : ℂ ≃ᵢ ℂ) (z : ℂ) :
    precomposeIsometry f e z = f (e z) := rfl

@[simp] theorem precomposeIsometry_source (f : OpenPartialHomeomorph ℂ ℂ) (e : ℂ ≃ᵢ ℂ) :
    (precomposeIsometry f e).source = e ⁻¹' f.source := by
  simp [precomposeIsometry, OpenPartialHomeomorph.trans_source]

theorem metric_precomposeIsometry (f : OpenPartialHomeomorph ℂ ℂ) (e : ℂ ≃ᵢ ℂ)
    {K : ℝ≥0} (h : ∀ z ∈ f.source, S16.quarterEccentricity f z ≤ (K : ℝ≥0∞)) :
    ∀ z ∈ (precomposeIsometry f e).source,
      S16.quarterEccentricity (precomposeIsometry f e) z ≤ (K : ℝ≥0∞) := by
  intro z hz
  change S16.quarterEccentricity (f ∘ e) z ≤ _
  rw [quarterEccentricity_comp_isometry]
  exact h _ (by simpa using hz)

end CriticalFK.P29

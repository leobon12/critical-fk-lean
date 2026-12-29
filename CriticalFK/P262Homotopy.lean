import CriticalFK.ST3Sphere
import CriticalFK.F06Definitions
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Homotopy.Basic

/-! P262: uniformly close maps into the sphere are homotopic (used for the orientation, page 81). -/
noncomputable section
open Set Filter Topology
namespace CriticalFK.P262

/-- Two maps into the unit sphere at distance less than one are joined by the normalized chord. -/
theorem homotopic_unitSphere {Z : Type*} [TopologicalSpace Z] (f g : C(Z, F06.Sphere))
    (h : ∀ u, dist (f u) (g u) < 1) : ContinuousMap.Homotopic f g := by
  let E := EuclideanSpace ℝ (Fin 3)
  let c : unitInterval × Z → E := fun q => (f q.2 : E) + (q.1 : ℝ) • ((g q.2 : E) - (f q.2 : E))
  have hf : Continuous fun q : unitInterval × Z => (f q.2 : E) :=
    continuous_subtype_val.comp (f.continuous.comp continuous_snd)
  have hg : Continuous fun q : unitInterval × Z => (g q.2 : E) :=
    continuous_subtype_val.comp (g.continuous.comp continuous_snd)
  have hc : Continuous c :=
    hf.add ((continuous_subtype_val.comp continuous_fst).smul (hg.sub hf))
  have hfn : ∀ u, ‖(f u : E)‖ = 1 := fun u => mem_sphere_zero_iff_norm.1 (f u).2
  have hgn : ∀ u, ‖(g u : E)‖ = 1 := fun u => mem_sphere_zero_iff_norm.1 (g u).2
  have hpos : ∀ q, 0 < ‖c q‖ := by
    rintro ⟨t, u⟩
    have h1 : ‖(g u : E) - (f u : E)‖ < 1 := by
      have h0 : dist (f u : E) (g u : E) < 1 := h u
      rwa [dist_comm, dist_eq_norm] at h0
    have h2 : ‖(t : ℝ) • ((g u : E) - (f u : E))‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
      nlinarith [t.2.1, t.2.2, norm_nonneg ((g u : E) - (f u : E))]
    refine norm_pos_iff.2 fun h0 => ?_
    have h3 : (f u : E) = -((t : ℝ) • ((g u : E) - (f u : E))) := eq_neg_of_add_eq_zero_left h0
    have h4 := hfn u
    rw [h3, norm_neg] at h4
    linarith
  have hr : ∀ q, (‖c q‖)⁻¹ • c q ∈ Metric.sphere (0 : E) 1 := fun q => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos q).ne']
  have hrc : Continuous fun q => (‖c q‖)⁻¹ • c q :=
    (hc.norm.inv₀ fun q => (hpos q).ne').smul hc
  let r : C(unitInterval × Z, F06.Sphere) := ⟨fun q => ⟨_, hr q⟩, hrc.subtype_mk hr⟩
  refine ⟨⟨r, fun u => Subtype.ext ?_, fun u => Subtype.ext ?_⟩⟩
  · have h0 : c (0, u) = f u := by simp [c]
    change (‖c (0, u)‖)⁻¹ • c (0, u) = (f u : E)
    rw [h0, hfn, inv_one, one_smul]
  · have h0 : c (1, u) = g u := by simp [c]
    change (‖c (1, u)‖)⁻¹ • c (1, u) = (g u : E)
    rw [h0, hgn, inv_one, one_smul]

/-- One positive distance works for all source spaces. -/
theorem homotopic_of_near : ∃ δ > 0, ∀ (Z : Type) [TopologicalSpace Z] (f g : C(Z, ST3.Sphere)),
    (∀ u, dist (f u) (g u) < δ) → ContinuousMap.Homotopic f g := by
  let e : ST3.Sphere ≃ₜ F06.Sphere :=
    onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp [Complex.finrank_real_complex])
  obtain ⟨δ, hδ, he⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous e.continuous) 1 one_pos
  refine ⟨δ, hδ, fun Z _ f g h => ?_⟩
  let E : C(ST3.Sphere, F06.Sphere) := ⟨e, e.continuous⟩
  let E' : C(F06.Sphere, ST3.Sphere) := ⟨e.symm, e.symm.continuous⟩
  have h1 := (ContinuousMap.Homotopic.refl E').comp
    (homotopic_unitSphere (E.comp f) (E.comp g) fun u => he (h u))
  have h2 : ∀ k : C(Z, ST3.Sphere), E'.comp (E.comp k) = k := fun k =>
    ContinuousMap.ext fun u => e.symm_apply_apply (k u)
  rwa [h2, h2] at h1

end CriticalFK.P262

import CriticalFK.P495BoundaryModulus
import CriticalFK.P191Glue
import CriticalFK.F01ExteriorModel

/-! P660: two regular disks are welded along their boundaries by length: a homeomorphism of the sphere which puts the closed disc onto the
other side of the unit circle, with the wanted meeting of the boundary labels. Only topology is claimed. -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical unitInterval
namespace CriticalFK.P660
open S48 ST3 InteractingSLE.WangWu InteractingSLE.Foundations.Schoenflies
open IGBlueprint.Lib.SphereTopology (invertHomeo)

theorem label_norm {y : LoopDisk} (hy : RegularDisk y) (t : ℝ) : ‖y.label t‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (P495.rerootDisk_regular hy t).1

theorem label_continuous {y : LoopDisk} (hy : RegularDisk y) : Continuous y.label :=
  P91.label_cont zero_lt_one hy.2.1 (mem_sphere_zero_iff_norm.1 hy.1)

theorem label_onto {y : LoopDisk} (hy : RegularDisk y) {z : ℂ} (hz : ‖z‖ = 1) : ∃ t ∈ Icc (0 : ℝ) 1, y.label t = z := by
  obtain ⟨t, ht⟩ : ∃ t, y.label t = z :=
    ⟨_, P91.label_cdf_turn zero_lt_one hy.2.1 (mem_sphere_zero_iff_norm.1 hy.1) hz⟩
  exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, by rw [← ht]; exact P91.label_fract _ _ t⟩

theorem label_int {y : LoopDisk} (hy : RegularDisk y) {u v : ℝ} (h : y.label u = y.label v) : ∃ n : ℤ, u - v = n :=
  P114.label_eq_int zero_lt_one hy.2.1 (mem_sphere_zero_iff_norm.1 hy.1) h

theorem label_shift (y : LoopDisk) (t : ℝ) (n : ℤ) : y.label (t + n) = y.label t := P114.label_int _ _ t n

/-- The circle map which matches the labels. -/
theorem exists_circle_map {y₀ y₁ : LoopDisk} (h₀ : RegularDisk y₀) (h₁ : RegularDisk y₁) :
    ∃ ψ : ℂ → ℂ, ContinuousOn ψ (sphere 0 1) ∧ MapsTo ψ (sphere 0 1) (sphere 0 1) ∧ InjOn ψ (sphere 0 1) ∧
      SurjOn ψ (sphere 0 1) (sphere 0 1) ∧ ∀ t, ψ (y₁.label (-t)) = (y₀.label t)⁻¹ := by
  have hch : ∀ z : ℂ, ∃ t : ℝ, ‖z‖ = 1 → y₁.label (-t) = z := fun z => by
    by_cases hz : ‖z‖ = 1
    · obtain ⟨t, -, ht⟩ := label_onto h₁ hz
      exact ⟨-t, fun _ => by rw [neg_neg]; exact ht⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose τ hτ using hch
  let ψ : ℂ → ℂ := fun z => (y₀.label (τ z))⁻¹
  have key : ∀ t, ψ (y₁.label (-t)) = (y₀.label t)⁻¹ := fun t => by
    obtain ⟨n, hn⟩ := label_int h₁ (hτ _ (label_norm h₁ (-t)))
    have : τ (y₁.label (-t)) = t + ((-n : ℤ) : ℝ) := by push_cast; linarith
    change (y₀.label (τ (y₁.label (-t))))⁻¹ = _
    rw [this, label_shift]
  refine ⟨ψ, ?_, fun z _ => ?_, fun z hz w hw e => ?_, fun w hw => ?_, key⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let f : Icc (0 : ℝ) 1 → sphere (0 : ℂ) 1 := fun t => ⟨y₁.label (-t.1), mem_sphere_zero_iff_norm.2 (label_norm h₁ _)⟩
    have hf : Continuous f := ((label_continuous h₁).comp continuous_subtype_val.neg).subtype_mk _
    have hs : Function.Surjective f := fun z => by
      obtain ⟨t, ht, e⟩ := label_onto h₁ (mem_sphere_zero_iff_norm.1 z.2)
      refine ⟨⟨1 - t, by linarith [ht.2], by linarith [ht.1]⟩, Subtype.ext ?_⟩
      change y₁.label (-(1 - t)) = z.1
      rw [← e, show -(1 - t) = t + ((-1 : ℤ) : ℝ) by push_cast; ring, label_shift]
    rw [(hf.isClosedMap.isQuotientMap hf hs).continuous_iff]
    have : (sphere (0 : ℂ) 1).domRestrict ψ ∘ f = fun t : Icc (0 : ℝ) 1 => (y₀.label t.1)⁻¹ := funext fun t => key t.1
    rw [this]
    exact ((label_continuous h₀).comp continuous_subtype_val).inv₀ fun t h => by
      have := label_norm h₀ t.1
      rw [show y₀.label t.1 = 0 from h, norm_zero] at this
      exact zero_ne_one this
  · rw [mem_sphere_zero_iff_norm]
    change ‖(y₀.label (τ z))⁻¹‖ = 1
    rw [norm_inv, label_norm h₀, inv_one]
  · obtain ⟨n, hn⟩ := label_int h₀ (inv_injective e)
    rw [← hτ z (mem_sphere_zero_iff_norm.1 hz), ← hτ w (mem_sphere_zero_iff_norm.1 hw)]
    rw [show -τ z = -τ w + ((-n : ℤ) : ℝ) by push_cast; linarith, label_shift]
  · have hw' : ‖w⁻¹‖ = 1 := by rw [norm_inv, mem_sphere_zero_iff_norm.1 hw, inv_one]
    obtain ⟨t, -, ht⟩ := label_onto h₀ hw'
    exact ⟨y₁.label (-t), mem_sphere_zero_iff_norm.2 (label_norm h₁ _), by rw [key, ht, inv_inv]⟩

/-- A circle homeomorphism extends to the sphere and keeps the norms. -/
theorem extend_circle {ψ : ℂ → ℂ} (hc : ContinuousOn ψ (sphere 0 1)) (hm : MapsTo ψ (sphere 0 1) (sphere 0 1))
    (hi : InjOn ψ (sphere 0 1)) (hs : SurjOn ψ (sphere 0 1) (sphere 0 1)) :
    ∃ R : ℂ ≃ₜ ℂ, (∀ z, ‖R z‖ = ‖z‖) ∧ ∀ z ∈ sphere (0 : ℂ) 1, R z = ψ z := by
  let e : ℂ ≃ ℂ := Equiv.ofBijective (radialExt ψ) ⟨injective_radialExt hm hi, surjective_radialExt hs⟩
  have hprop : Tendsto (radialExt ψ) (cocompact ℂ) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
    have : norm ∘ radialExt ψ = (norm : ℂ → ℝ) := funext (norm_radialExt hm)
    rw [this]
    exact tendsto_comap
  exact ⟨e.toHomeomorphOfContinuousClosed (continuous_radialExt hc hm)
    (isProperMap_iff_tendsto_cocompact.2 ⟨continuous_radialExt hc hm, hprop⟩).isClosedMap, norm_radialExt hm,
    fun z hz => radialExt_of_mem_sphere hz⟩

/-- **The weld.** -/
theorem exists_weld {y₀ y₁ : LoopDisk} (h₀ : RegularDisk y₀) (h₁ : RegularDisk y₁) :
    ∃ W : Sphere ≃ₜ Sphere, W '' closedDisc = (OnePoint.some '' ball (0 : ℂ) 1)ᶜ ∧
      W '' (OnePoint.some '' sphere (0 : ℂ) 1) = OnePoint.some '' sphere (0 : ℂ) 1 ∧
      ∀ t, W (OnePoint.some (y₁.label (-t))) = OnePoint.some (y₀.label t) := by
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := exists_circle_map h₀ h₁
  obtain ⟨R, hR, hRc⟩ := extend_circle h1 h2 h3 h4
  let K : Sphere ≃ₜ Sphere := R.onePointCongr
  have hK (z : ℂ) : K (OnePoint.some z) = OnePoint.some (R z) := rfl
  have hinv {z : ℂ} (hz : ‖z‖ = 1) : invertHomeo (OnePoint.some z) = OnePoint.some z⁻¹ :=
    IGBlueprint.Lib.SphereTopology.invert_pt_of_ne (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero))
  have hKd : K '' closedDisc = closedDisc := by
    unfold closedDisc
    ext z; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨R w, by rw [mem_closedBall_zero_iff, hR]; exact mem_closedBall_zero_iff.1 hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨OnePoint.some (R.symm w), ⟨_, ?_, rfl⟩, by rw [hK, R.apply_symm_apply]⟩
      rw [mem_closedBall_zero_iff, ← hR, R.apply_symm_apply]; exact mem_closedBall_zero_iff.1 hw
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → (K.trans invertHomeo) (OnePoint.some z) = OnePoint.some (R z)⁻¹ := fun z hz =>
    hinv (by rw [hR, hz])
  refine ⟨K.trans invertHomeo, ?_, ?_, fun t => ?_⟩
  · have : (K.trans invertHomeo) '' closedDisc = invertHomeo '' (K '' closedDisc) := by
      rw [image_image]; rfl
    rw [this, hKd]
    exact F01.invert_image_closedDisk
  · ext z; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw
      exact ⟨(R w)⁻¹, by rw [mem_sphere_zero_iff_norm, norm_inv, hR, hw, inv_one], (hcirc w hw).symm⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw
      have h6 : ‖R.symm w⁻¹‖ = 1 := by rw [← hR, R.apply_symm_apply, norm_inv, hw, inv_one]
      exact ⟨OnePoint.some (R.symm w⁻¹), ⟨_, mem_sphere_zero_iff_norm.2 h6, rfl⟩,
        by rw [hcirc _ h6, R.apply_symm_apply, inv_inv]⟩
  · rw [hcirc _ (label_norm h₁ _), hRc _ (mem_sphere_zero_iff_norm.2 (label_norm h₁ _)), h5, inv_inv]

end CriticalFK.P660
#print axioms CriticalFK.P660.exists_weld

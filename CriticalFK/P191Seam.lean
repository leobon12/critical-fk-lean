import CriticalFK.P192Jordan
import InteractingSLE.Foundations.Topology.Schoenflies.Radial

/-! A homeomorphism of a simple loop onto itself which is near the identity extends to a
homeomorphism of the sphere near the identity (Schoenflies and the radial extension). -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P191
open ST3 InteractingSLE.WangWu InteractingSLE.Foundations.Schoenflies IGBlueprint.Lib.CurveBorel

/-- A frame of a simple loop of the plane: the loop is the image of the unit circle, its interior the
image of the disk, and infinity is fixed. -/
theorem exists_frame {η : Loop} (hs : η.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ z : ℂ, OnePoint.some (G z) ∈ η.trace ↔ ‖z‖ = 1) ∧
      ∀ z : ℂ, OnePoint.some (G z) ∈ loopInterior η ↔ ‖z‖ < 1 := by
  obtain ⟨G, h1, h2⟩ := exists_homeomorph_jordanIn (P39.planeTrace_jordan hs hi)
  refine ⟨G, fun z => ?_, fun z => ?_⟩
  · change G z ∈ P39.planeTrace η ↔ _
    rw [← h1, G.injective.mem_set_image, mem_sphere_zero_iff_norm]
  · rw [← P39.inside_eq_loopInterior hs hi, OnePoint.coe_injective.mem_set_image, ← h2,
      G.injective.mem_set_image, mem_ball_zero_iff]

theorem circle_le_dist {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z - w‖ ≤ dist (OnePoint.some z : ST3.Sphere) (OnePoint.some w) := by
  have h := two_sarg_le_sdist (OnePoint.some z) (OnePoint.some w)
  have e : sarg (OnePoint.some z) (OnePoint.some w) =
      ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) := rfl
  rw [e, hz, hw, Real.mul_self_sqrt (by norm_num)] at h
  refine le_trans (le_of_eq ?_) h
  ring

theorem dist_le_radial {z w : ℂ} {d : ℝ} (hw : ‖w‖ = ‖z‖) (h : ‖z - w‖ ≤ ‖z‖ * d) (hd : 0 ≤ d) :
    dist (OnePoint.some z : ST3.Sphere) (OnePoint.some w) ≤ Real.pi * d := by
  refine (sdist_le_pi_mul (OnePoint.some z) (OnePoint.some w)).trans ?_
  have e : sarg (OnePoint.some z) (OnePoint.some w) =
      ‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2)) := rfl
  rw [e, hw, Real.mul_self_sqrt (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖z‖ - 1), mul_nonneg hd (sq_nonneg (‖z‖ - 1)), norm_nonneg z]

/-- **Correction along a loop.** -/
theorem exists_correction {η : Loop} (hs : η.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ g : ST3.Sphere → ST3.Sphere, ContinuousOn g η.trace →
      InjOn g η.trace → g '' η.trace = η.trace → (∀ u ∈ η.trace, dist (g u) u < δ) →
      ∃ h : ST3.Sphere ≃ₜ ST3.Sphere, EqOn h g η.trace ∧ (∀ z, dist (h z) z < ε) ∧
        ∀ z, h z ∈ loopInterior η ↔ z ∈ loopInterior η := by
  obtain ⟨G, hG1, hG2⟩ := exists_frame hs hi
  let E : ST3.Sphere ≃ₜ ST3.Sphere := G.onePointCongr
  have hE (z : ℂ) : E (OnePoint.some z) = OnePoint.some (G z) := rfl
  have hEi : E OnePoint.infty = OnePoint.infty := rfl
  obtain ⟨a, ha, hEa⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous E.continuous) ε hε
  obtain ⟨δ, hδ, hEb⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous E.symm.continuous) (a / 4) (by linarith)
  refine ⟨δ, hδ, fun g hc hinj him hd => ?_⟩
  -- the map in the frame
  let ψ : ℂ → ℂ := fun z => P192.planeValue (E.symm (g (E (OnePoint.some z))))
  have key (z : ℂ) (hz : ‖z‖ = 1) : OnePoint.some (ψ z) = E.symm (g (E (OnePoint.some z))) ∧
      ‖ψ z‖ = 1 := by
    have h1 : g (E (OnePoint.some z)) ∈ η.trace := him ▸ mem_image_of_mem g ((hG1 z).2 hz)
    have h2 : E.symm (g (E (OnePoint.some z))) ≠ OnePoint.infty := fun h => hi (by
      have := congrArg E h
      rw [E.apply_symm_apply, hEi] at this
      rwa [this] at h1)
    have h3 := P192.coe_planeValue h2
    refine ⟨h3, (hG1 _).1 ?_⟩
    rw [← hE, h3, E.apply_symm_apply]
    exact h1
  have hm : MapsTo ψ (sphere 0 1) (sphere 0 1) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz ⊢
    exact (key z hz).2
  have hcψ : ContinuousOn ψ (sphere 0 1) := fun z hz => by
    rw [mem_sphere_zero_iff_norm] at hz
    have h1 : ContinuousWithinAt (fun z : ℂ => E.symm (g (E (OnePoint.some z)))) (sphere 0 1) z := by
      refine E.symm.continuous.continuousAt.comp_continuousWithinAt
        (ContinuousWithinAt.comp (f := fun z : ℂ => E (OnePoint.some z)) (g := g) (t := η.trace)
          (hc _ ((hG1 z).2 hz)) (E.continuous.comp OnePoint.continuous_coe).continuousWithinAt
          fun w hw => (hG1 w).2 (mem_sphere_zero_iff_norm.1 hw))
    refine (P192.planeValue_continuousAt ?_).comp_continuousWithinAt h1
    rw [← (key z hz).1]
    exact OnePoint.coe_ne_infty _
  have hiψ : InjOn ψ (sphere 0 1) := fun z hz w hw e => by
    rw [mem_sphere_zero_iff_norm] at hz hw
    have h1 := congrArg (OnePoint.some : ℂ → ST3.Sphere) e
    rw [(key z hz).1, (key w hw).1] at h1
    exact OnePoint.coe_injective
      (E.injective (hinj ((hG1 z).2 hz) ((hG1 w).2 hw) (E.symm.injective h1)))
  have hsψ : SurjOn ψ (sphere 0 1) (sphere 0 1) := fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw
    obtain ⟨u, hu, hgu⟩ : E (OnePoint.some w) ∈ g '' η.trace := him.symm ▸ (hG1 w).2 hw
    have hui : u ≠ OnePoint.infty := fun h => hi (h ▸ hu)
    have h3 : E.symm u ≠ OnePoint.infty := fun h => hui (by
      rw [← E.apply_symm_apply u, h, hEi])
    have h4 := P192.coe_planeValue h3
    have h5 : E (OnePoint.some (P192.planeValue (E.symm u))) = u := by
      rw [h4, E.apply_symm_apply]
    have h6 : ‖P192.planeValue (E.symm u)‖ = 1 := (hG1 _).1 (by rw [← hE, h5]; exact hu)
    refine ⟨P192.planeValue (E.symm u), mem_sphere_zero_iff_norm.2 h6, OnePoint.coe_injective ?_⟩
    rw [(key _ h6).1, h5, hgu, E.symm_apply_apply]
  obtain ⟨hc', hi', hn, hs'⟩ := (⟨continuous_radialExt hcψ hm, injective_radialExt hm hiψ,
    norm_radialExt hm, surjective_radialExt hsψ⟩ : Continuous (radialExt ψ) ∧
      Function.Injective (radialExt ψ) ∧ (∀ z, ‖radialExt ψ z‖ = ‖z‖) ∧
      Function.Surjective (radialExt ψ))
  -- the extension to the sphere
  let e : ℂ ≃ ℂ := Equiv.ofBijective (radialExt ψ) ⟨hi', hs'⟩
  have hprop : Tendsto (radialExt ψ) (cocompact ℂ) (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
    have : norm ∘ radialExt ψ = (norm : ℂ → ℝ) := funext hn
    rw [this]
    exact tendsto_comap
  let R : ℂ ≃ₜ ℂ := e.toHomeomorphOfContinuousClosed hc'
    (isProperMap_iff_tendsto_cocompact.2 ⟨hc', hprop⟩).isClosedMap
  have hR (z : ℂ) : R z = radialExt ψ z := rfl
  let K : ST3.Sphere ≃ₜ ST3.Sphere := R.onePointCongr
  have hK (z : ℂ) : K (OnePoint.some z) = OnePoint.some (R z) := rfl
  have hKi : K OnePoint.infty = OnePoint.infty := rfl
  have small (z : ST3.Sphere) : dist (K z) z < a := by
    cases z using OnePoint.rec with
    | infty => rw [hKi, dist_self]; exact ha
    | coe z =>
      rw [hK, dist_comm]
      have h0 : ‖z - R z‖ ≤ ‖z‖ * (a / 4) := by
        by_cases hz : z = 0
        · have : R z = 0 := norm_eq_zero.1 (by rw [hR, hn, hz, norm_zero])
          rw [this, hz]; simp
        have hu := mem_sphere_zero_iff_norm.1 (div_norm_mem_sphere hz)
        set u := z / ((‖z‖ : ℝ) : ℂ) with hud
        have e1 : z = ((‖z‖ : ℝ) : ℂ) * u := by
          rw [hud, mul_div_cancel₀ _ (ofReal_norm_ne_zero hz)]
        have e2 : z - R z = ((‖z‖ : ℝ) : ℂ) * (u - ψ u) := by
          rw [mul_sub, ← e1]; rfl
        rw [e2, norm_mul, Complex.norm_real, norm_norm]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
        refine (circle_le_dist hu (key u hu).2).trans ?_
        rw [(key u hu).1, dist_comm]
        have h7 := hEb (hd _ ((hG1 u).2 hu))
        rw [← hE, E.symm_apply_apply] at h7
        exact h7.le
      refine (dist_le_radial (by rw [hR, hn]) h0 (by linarith)).trans_lt ?_
      nlinarith [Real.pi_lt_four]
  refine ⟨(E.symm.trans K).trans E, fun u hu => ?_, fun z => ?_, fun z => ?_⟩
  · have hui : u ≠ OnePoint.infty := fun h => hi (h ▸ hu)
    have h3 : E.symm u ≠ OnePoint.infty := fun h => hui (by rw [← E.apply_symm_apply u, h, hEi])
    have h4 := P192.coe_planeValue h3
    have h5 : E (OnePoint.some (P192.planeValue (E.symm u))) = u := by rw [h4, E.apply_symm_apply]
    have h6 : ‖P192.planeValue (E.symm u)‖ = 1 := (hG1 _).1 (by rw [← hE, h5]; exact hu)
    change E (K (E.symm u)) = g u
    rw [← h4, hK, hR, radialExt_of_mem_sphere (mem_sphere_zero_iff_norm.2 h6), (key _ h6).1, h5,
      E.apply_symm_apply]
  · have h := hEa (small (E.symm z))
    rwa [E.apply_symm_apply] at h
  · change E (K (E.symm z)) ∈ _ ↔ _
    obtain ⟨w, rfl⟩ := E.surjective z
    rw [E.symm_apply_apply]
    cases w using OnePoint.rec with
    | infty => rw [hKi]
    | coe w => rw [hK, hE, hE, hG2, hG2, hR, hn]

#print axioms exists_correction
end CriticalFK.P191

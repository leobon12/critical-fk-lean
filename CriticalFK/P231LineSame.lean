import CriticalFK.P231LineTour
import IGBlueprint.Lib.N17_2Rev

/-! P231, scaling of the exploration, third part: the scaled exploration of `h` is an exploration of the scaled field. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S05
open S44 (IsTour Tours Met InTour contact turn ring filling trunkAt loopLayer)

variable {c : ℝ≥0} {h h' : HField} {ψ : ℝ≥0 ≃o ℝ≥0} {g : Geometry}

theorem inTour_shr (hc : 0 < c) (H : IsTour h g) {s : ℝ≥0} (h1 : InTour g (c * s)) : InTour (shrunkGeo c ψ h' g) s := by
  obtain ⟨j, a, b, hj, hs⟩ := h1
  have ea : c * (c⁻¹ * a) = a := mul_inv_cancel_left₀ hc.ne' a
  have eb : c * (c⁻¹ * b) = b := mul_inv_cancel_left₀ hc.ne' b
  rw [← ea, ← eb] at hj hs
  obtain ⟨i, hi⟩ := exc_exists hc H hj
  exact ⟨i, _, _, hi, (mul_mem_Ioo hc).1 hs⟩

theorem shr_im (c : ℝ≥0) (z : ℂ) : (shr c z).im = z.im / Real.sqrt c := Complex.div_ofReal_im _ _

theorem shr_far (hc : 0 < c) {f : ℝ≥0 → ℂ} (hf : Tendsto (fun t => pt (f t)) atTop (𝓝 pole)) :
    Tendsto (fun t => pt (shr c (f (c * t)))) atTop (𝓝 pole) := by
  have hr : (0 : ℝ) < (Real.sqrt c)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hc))
  have hm : Tendsto (fun t : ℝ≥0 => c * t) atTop atTop := (OrderIso.mulLeft₀ c hc).tendsto_atTop
  have h1 := hf.comp hm
  have h2 : Tendsto (dilation (Real.sqrt c)⁻¹) (𝓝 pole) (𝓝 pole) := by
    have := (IGBlueprint.Lib.N17_2Rev.continuous_dilation hr).tendsto pole
    exact this
  refine (h2.comp h1).congr fun t => ?_
  show pt (((Real.sqrt c)⁻¹ : ℝ) * f (c * t)) = pt (f (c * t) / _)
  rw [Complex.ofReal_inv, ← div_eq_inv_mul]

/-- **The scaled exploration is an exploration of the scaled field.** -/
theorem tour_scaled (S : Shrunk c h h' ψ) (H : IsTour h g) : IsTour h' (shrunkGeo c ψ h' g) := by
  have hc := S.pos
  have hr : (0 : ℝ) < Real.sqrt c := Real.sqrt_pos.2 (by exact_mod_cast hc)
  have cm : Continuous fun t : ℝ≥0 => c * t := continuous_const.mul continuous_id
  refine ⟨⟨(H.driver.1.comp cm).div_const _, ?_⟩, ⟨(H.full.1.comp cm).div_const _, fun t => ?_⟩, ?_, shr_far hc H.far, fun u => rfl,
    ⟨ψ.continuous.comp (H.clock.1.comp cm), ψ.monotone.comp (H.clock.2.1.comp fun a b hab => mul_le_mul_right hab c), ?_,
      ψ.tendsto_atTop.comp (H.clock.2.2.2.comp ((OrderIso.mulLeft₀ c hc).tendsto_atTop))⟩, fun u => rfl, fun t ht => ?_, fun s t hst hq => ?_,
    fun j a b hj => (excOf_spec hj).2, fun j a b hj => ?_, fun j hj => ?_⟩
  · show g.driver (c * 0) / _ = 0
    rw [mul_zero, H.driver.2, zero_div]
  · show 0 ≤ (shr c _).im
    rw [shr_im]; exact div_nonneg (H.full.2 _) hr.le
  · have hd := H.trace.dilate hc.ne'
    have e1 : InteractingSLE.Sec7.Dilation.dilPath c g.driver = fun s => g.driver (c * s) / Real.sqrt c :=
      funext fun t => (div_eq_inv_mul _ _).symm
    have e2 : (⊤ : ℝ≥0∞) / (c : ℝ≥0∞) = ⊤ := ENNReal.top_div_of_ne_top ENNReal.coe_ne_top
    have e3 : (fun t => (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * g.full (c * t)) = fun s => shr c (g.full (c * s)) := funext fun t => by
      rw [Complex.ofReal_inv, ← div_eq_inv_mul]; rfl
    rw [e1, e2, e3] at hd
    exact hd
  · show ψ (g.clock (c * 0)) = 0
    rw [mul_zero, H.clock.2.2.1]; exact ψ.map_bot
  · obtain ⟨h1, h2⟩ := H.off (c * t) fun k => ht (inTour_shr hc H k)
    refine ⟨?_, congrArg (· / Real.sqrt c) h2⟩
    show shr c (g.full (c * t)) = trunkAt h' (ψ (g.clock (c * t)))
    rw [h1, S.trunk, H.trunk]
  · obtain ⟨j, a, b, hj, h1, h2⟩ := H.pause (c * s) (c * t) ((mul_lt_mul_iff_right₀ hc).2 hst) (ψ.injective hq)
    have ea : c * (c⁻¹ * a) = a := mul_inv_cancel_left₀ hc.ne' a
    have eb : c * (c⁻¹ * b) = b := mul_inv_cancel_left₀ hc.ne' b
    rw [← ea, ← eb] at hj
    rw [← ea] at h1; rw [← eb] at h2
    obtain ⟨i, hi⟩ := exc_exists hc H hj
    exact ⟨i, _, _, hi, (mul_le_mul_iff_right₀ hc).1 h1, (mul_le_mul_iff_right₀ hc).1 h2⟩
  · obtain ⟨⟨n, hn⟩, -, -⟩ := excOf_spec hj
    obtain ⟨m, hm, T⟩ := H.tours n _ _ hn
    obtain ⟨i, h1, h2, h3⟩ := S.loop m hm.1
    exact ⟨i, (met_shr S hm.1 h1 h2).2 hm, tours_shr S hm h2 h3 T⟩
  · obtain ⟨n, h1, h2, h3⟩ := S.back j hj.1
    have hm := (met_shr S h1 hj.1 h2).1 hj
    obtain ⟨k, ⟨a, b, hk, T⟩, -⟩ := H.all n hm
    have ea : c * (c⁻¹ * a) = a := mul_inv_cancel_left₀ hc.ne' a
    have eb : c * (c⁻¹ * b) = b := mul_inv_cancel_left₀ hc.ne' b
    rw [← ea, ← eb] at hk T
    obtain ⟨i, hi⟩ := exc_exists hc H hk
    refine ⟨i, ⟨_, _, hi, tours_shr S hm h2 h3 T⟩, ?_⟩
    rintro i' ⟨a', b', hi', T'⟩
    obtain ⟨⟨n', hn'⟩, w1, w2⟩ := excOf_spec hi'
    have T0 := tours_shr S hm h2 h3 T
    have q : g.clock (c * a') = g.clock (c * (c⁻¹ * a)) :=
      ψ.injective ((T'.still a' ⟨le_rfl, T'.lt.le⟩).trans (T0.still _ ⟨le_rfl, T0.lt.le⟩).symm)
    obtain ⟨e1, e2⟩ := exc_clock H hn' hk ((mul_mem_Icc hc).2 ⟨le_rfl, T'.lt.le⟩) ((mul_mem_Icc hc).2 ⟨le_rfl, T0.lt.le⟩) q
    obtain ⟨-, v1, v2⟩ := excOf_spec hi
    rw [← mul_left_cancel₀ hc.ne' e1, ← mul_left_cancel₀ hc.ne' e2] at v1 v2
    rcases lt_trichotomy i' i with l | l | l
    · exact absurd w1 (v2 i' l)
    · exact l
    · exact absurd v1 (w2 i l)

theorem similar_shr (hc : 0 < c) (H : IsTour h g) : Similar c g (shrunkGeo c ψ h' g) := by
  have hr : (0 : ℝ) < Real.sqrt c := Real.sqrt_pos.2 (by exact_mod_cast hc)
  refine ⟨hc, fun s => rfl, fun s => rfl, fun s => ?_, fun s e => ⟨fun ⟨n, hn⟩ => (excOf_spec hn).1, fun ⟨n, hn⟩ => exc_exists hc H hn⟩⟩
  show g.driver (c * s) / Real.sqrt c - g.force (c * s) / Real.sqrt c < 0 ↔ g.driver (c * s) - g.force (c * s) < 0
  rw [← sub_div, div_lt_iff₀ hr, zero_mul]

end CriticalFK.P231

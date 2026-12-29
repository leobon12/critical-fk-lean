import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Analysis.Normed.Module.Basic

/-! P472, part 41: two parametrizations of the circle with the same coincidences differ by a homeomorphism of the plane which keeps the norm. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P472

/-- The radial extension of a circle map. -/
def cone (k : ℂ → ℂ) (z : ℂ) : ℂ := (‖z‖ : ℂ) * k (z / ‖z‖)

theorem unit_mem {z : ℂ} (hz : z ≠ 0) : z / ‖z‖ ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]

theorem cone_norm {k : ℂ → ℂ} (hk : MapsTo k (sphere 0 1) (sphere 0 1)) (z : ℂ) : ‖cone k z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · simp [cone, hz]
  · have := mem_sphere_zero_iff_norm.1 (hk (unit_mem hz))
    rw [cone, norm_mul, this, mul_one, Complex.norm_real, norm_norm]

theorem cone_sphere {k : ℂ → ℂ} {z : ℂ} (hz : ‖z‖ = 1) : cone k z = k z := by simp [cone, hz]

theorem cone_cont {k : ℂ → ℂ} (hc : ContinuousOn k (sphere 0 1)) (hk : MapsTo k (sphere 0 1) (sphere 0 1)) : Continuous (cone k) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h0 : cone k 0 = 0 := by simp [cone]
    unfold ContinuousAt
    rw [h0, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [cone_norm hk]
    simpa using (continuous_norm (E := ℂ)).tendsto 0
  · have h1 : ContinuousOn (cone k) {0}ᶜ := by
      refine (Complex.continuous_ofReal.comp continuous_norm).continuousOn.mul (hc.comp ?_ fun w hw => unit_mem hw)
      exact continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn fun w hw => by simpa using hw
    exact h1.continuousAt (isOpen_compl_singleton.mem_nhds hz)

theorem cone_bij {k : ℂ → ℂ} (hk : BijOn k (sphere 0 1) (sphere 0 1)) : Function.Bijective (cone k) := by
  have hN := cone_norm hk.mapsTo
  constructor
  · intro z w e
    have h1 : ‖z‖ = ‖w‖ := by rw [← hN z, ← hN w, e]
    by_cases hz : z = 0
    · subst hz; rw [norm_zero] at h1; exact (norm_eq_zero.1 h1.symm).symm
    · have hw : w ≠ 0 := fun h => hz (norm_eq_zero.1 (by rw [h1, h, norm_zero]))
      have h2 : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
      unfold cone at e
      rw [h1] at e
      have h3 := hk.injOn (by rw [← h1]; exact unit_mem hz) (unit_mem hw) (mul_left_cancel₀ h2 e)
      exact (div_left_inj' h2).1 h3
  · intro w
    by_cases hw : w = 0
    · exact ⟨0, by simp [cone, hw]⟩
    · obtain ⟨u, hu, e⟩ := hk.surjOn (unit_mem hw)
      have hu1 := mem_sphere_zero_iff_norm.1 hu
      have h2 : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
      refine ⟨‖w‖ * u, ?_⟩
      have h3 : ‖(‖w‖ : ℂ) * u‖ = ‖w‖ := by rw [norm_mul, hu1, mul_one, Complex.norm_real, norm_norm]
      unfold cone
      rw [h3, mul_div_cancel_left₀ _ h2, e, mul_div_cancel₀ _ h2]

/-- **The matching homeomorphism.** -/
theorem exists_match {X : Type*} [TopologicalSpace X] [CompactSpace X] {φ ψ : X → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφr : range φ = sphere 0 1) (hψr : range ψ = sphere 0 1) (h : ∀ x y, φ x = φ y ↔ ψ x = ψ y) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z, ‖H z‖ = ‖z‖) ∧ ∀ x, H (φ x) = ψ x := by
  classical
  have hφm : ∀ x, φ x ∈ sphere (0 : ℂ) 1 := fun x => hφr ▸ mem_range_self x
  have hψm : ∀ x, ψ x ∈ sphere (0 : ℂ) 1 := fun x => hψr ▸ mem_range_self x
  have hs : ∀ z ∈ sphere (0 : ℂ) 1, ∃ x, φ x = z := fun z hz => by rw [← hφr] at hz; exact hz
  let k : ℂ → ℂ := fun z => if hz : ∃ x, φ x = z then ψ hz.choose else 0
  have hk : ∀ x, k (φ x) = ψ x := fun x => by
    have hx : ∃ y, φ y = φ x := ⟨x, rfl⟩
    show (if hz : ∃ y, φ y = φ x then ψ hz.choose else 0) = _
    rw [dif_pos hx]
    exact (h _ _).1 hx.choose_spec
  have hb : BijOn k (sphere 0 1) (sphere 0 1) := by
    refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun w hw => ?_⟩
    · obtain ⟨x, rfl⟩ := hs z hz; rw [hk]; exact hψm x
    · obtain ⟨x, rfl⟩ := hs z hz; obtain ⟨y, rfl⟩ := hs w hw
      rw [hk, hk] at e; exact (h _ _).2 e
    · rw [← hψr] at hw; obtain ⟨x, rfl⟩ := hw; exact ⟨φ x, hφm x, hk x⟩
  have hc : ContinuousOn k (sphere 0 1) := by
    let f : X → sphere (0 : ℂ) 1 := fun x => ⟨φ x, hφm x⟩
    have hf : Continuous f := hφ.subtype_mk _
    have hq : IsQuotientMap f := hf.isClosedMap.isQuotientMap hf fun z => by
      obtain ⟨x, e⟩ := hs z.1 z.2; exact ⟨x, Subtype.ext e⟩
    rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
    exact hψ.congr fun x => (hk x).symm
  have hcont := cone_cont hc hb.mapsTo
  have hN := cone_norm hb.mapsTo
  have hp : IsProperMap (cone k) := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨hcont, ?_⟩
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
    have : norm ∘ cone k = norm := funext hN
    rw [this]; exact tendsto_comap
  refine ⟨(Equiv.ofBijective _ (cone_bij hb)).toHomeomorphOfContinuousClosed hcont hp.isClosedMap, hN, fun x => ?_⟩
  exact (cone_sphere (mem_sphere_zero_iff_norm.1 (hφm x))).trans (hk x)

end CriticalFK.P472

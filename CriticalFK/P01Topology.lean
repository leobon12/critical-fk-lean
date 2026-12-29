import CriticalFK.P01Plane
import CriticalFK.P01Bounded
import CriticalFK.P01Parameter
import CriticalFK.P01Modulus
import Mathlib.Topology.Homeomorph.Lemmas

/-! Ding–Gwynne's critical planar topology theorem, including the full
logarithmic exponent range and arbitrary continuous field additions. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open SupercriticalLQGUniqueness
open LQGMetric (DistC IsGFFPlusCont)
open AlmostSureLFPP (ofPlane planeIso)

namespace CriticalFK.P01

namespace Plane

/-- The forward identity is continuous after returning from `ℝ²` to `ℂ`. -/
theorem continuous_pt (D : DistC → LSCMetric) (h : DistC)
    (hc : Continuous (ofPlane D (liftField h)).toExtMetric.pt) :
    Continuous (D h).pt := by
  let M := ofPlane D (liftField h)
  let e : M.toExtMetric.Space → (D h).Space := planeIso.symm
  have he : Isometry e := by
    intro x y
    change (D h).1 (planeIso.symm x, planeIso.symm y) = M (x, y)
    change (D h).1 (planeIso.symm x, planeIso.symm y) =
      (D (AlmostSureLFPP.toPlane (liftField h))).1 (planeIso.symm x, planeIso.symm y)
    rw [toPlane_lift]
  have hcomp := he.continuous.comp (hc.comp planeIso.continuous)
  exact hcomp.congr fun z => planeIso.symm_apply_apply z

end Plane

/-- Critical planar topology, including a possibly dependent continuous addition. -/
theorem critical_topology {ξ : Set.Ioi (0 : ℝ)} (hQ : IsLFPPExponent ξ 2)
    {D : DistC → LSCMetric} (hD : IsStrongLQGMetric ξ 2 D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistC) (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, (∀ z w : ℂ, (D (h ω)).1 (z, w) < ⊤) ∧
      IsHomeomorph (D (h ω)).pt := by
  filter_upwards [Plane.ae_log_bound hQ hD P h hh,
    SupercriticalConformalCovariance.Domain.ae_sample_of_isGFFPlusCont hD P h hh] with ω hb hr
  have hθ : 0 < (ξ : ℝ) / 8 := div_pos ξ.2 (by norm_num)
  have hθc : (ξ : ℝ) / 8 < (ξ : ℝ) / 4 := by linarith [ξ.2]
  have hc := SubcriticalLimit.A17.continuous_pt hθ (hb _ hθ hθc)
  refine ⟨fun z w => ?_, ?_⟩
  · have hf := SubcriticalLimit.A17.finite_of_continuous_pt hc (planeIso z) (planeIso w)
    rwa [Plane.metric_lift] at hf
  · let e : ℂ ≃ₜ (D (h ω)).Space :=
      { toEquiv := Equiv.refl _
        continuous_toFun := Plane.continuous_pt D (h ω) hc
        continuous_invFun := hr.1 }
    exact e.isHomeomorph

/-- The logarithmic modulus, simultaneously on all bounded sets. -/
theorem critical_log_modulus {ξ : Set.Ioi (0 : ℝ)} (hQ : IsLFPPExponent ξ 2)
    {D : DistC → LSCMetric} (hD : IsStrongLQGMetric ξ 2 D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistC) (hh : IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ θ : ℝ, 0 < θ → θ < (ξ : ℝ) / 4 →
      ∀ U : Set ℂ, Bornology.IsBounded U → ∃ C : ℝ, 0 < C ∧
        ∀ z ∈ U, ∀ w ∈ U, z ≠ w →
          (D (h ω)).1 (z, w) ≤
            ENNReal.ofReal (C * (max 1 (Real.log (1 / ‖z - w‖))) ^ (-θ)) := by
  filter_upwards [Plane.ae_log_bound hQ hD P h hh] with ω hb θ hθ hθc U hU
  have hu : Bornology.IsBounded (planeIso '' U) := (planeIso.lipschitz.isBounded_image hU)
  obtain ⟨C, hC, hc⟩ := (hb θ hθ hθc).bounded hθ _ hu
  refine ⟨C, hC, fun z hz w hw hzw => ?_⟩
  have h1 := hc (planeIso z) (mem_image_of_mem _ hz) (planeIso w) (mem_image_of_mem _ hw)
    (fun he => hzw (planeIso.injective he))
  rw [Plane.metric_lift, ← map_sub, planeIso.norm_map] at h1
  exact h1

end CriticalFK.P01

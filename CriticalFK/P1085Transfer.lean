import CriticalFK.P1085Defs

/-! Exact local support properties survive total-variation convergence.
The final Campbell transport uses the graph embedding, so does not require
measurability of the uncountable angular-trace predicate. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1085
open S10 P203

theorem ae_mem_of_tv {X : Type} [MeasurableSpace X]
    (μ : ℕ → Measure X) (ν : Measure X)
    [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (hlim : Tendsto (fun n => tv (μ n) ν) atTop (𝓝 0))
    {E : Set X} (hE : MeasurableSet E)
    (h : ∀ᶠ n in atTop, ∀ᵐ x ∂μ n, x ∈ E) : ∀ᵐ x ∂ν, x ∈ E := by
  have hz : Tendsto (fun n => (μ n Eᶜ).toReal) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h] with n hn
    rw [show μ n Eᶜ = 0 from ae_iff.mp hn, ENNReal.toReal_zero]
  have he := tendsto_nhds_unique
    (P203.tendsto_measure_real_of_tv μ ν hlim hE.compl) hz
  exact ae_iff.mpr (((ENNReal.toReal_eq_zero_iff _).mp he).resolve_right
    (measure_ne_top ν Eᶜ))

theorem exists_lifts_of_local (Q : Measure WallSample) {p : Bool}
    (hg : SphereGeometry p Q)
    (hlocal : ∀ n, ∀ᵐ x ∂Q,
      LocalTraceSystem n (localField (fieldBall n) x.1) x.2)
    (hext : ∀ (n : ℕ) (J : AuxiliaryField) (W : S10.Wall), W.Valid →
      W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) →
      LocalLiftAtWall (fieldBall n) (localField (fieldBall n) J) W →
      ∃ h, LiftAtWall J W h) :
    ∀ᵐ x ∂wallCampbell Q, ∃ h, LiftAtWall x.1.1 x.2 h := by
  apply (P208.ae_wallCampbell_iff Q _).mpr
  filter_upwards [ae_all_iff.mpr hlocal, hg.valid, hg.avoids_pole] with x hx hv hp
  intro W hW
  obtain ⟨R, hR⟩ := P38.loop_trace_bounded_in_plane (hp W hW)
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have hball : W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) :=
    hR.trans (P38.disk_mono (by linarith))
  exact hext n x.1 W (hv.1 W hW).1 hball (hx n W hW hball)

end CriticalFK.P1085

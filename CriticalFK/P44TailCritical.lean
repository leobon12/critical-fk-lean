import CriticalFK.P44Portmanteau

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P44
open S01

/-- The critical tail inherits each uniform subcritical fractional-moment bound. -/
theorem critical_tail_from_subcritical {γ₀ s C K : ℝ} (hγ₀ : γ₀ < 2) (hs : 0 < s)
    (H : ∀ γ ∈ Ioo γ₀ 2,
      Moment shapeLaw s (fun ω => shapeMeasure γ 0 ω (cylinderTail K)) ≤ ENNReal.ofReal C) :
    Moment shapeLaw s (fun ω => criticalCylinderMeasure ω (cylinderTail K)) ≤ ENNReal.ofReal C := by
  let γ : ℕ → ℝ := fun n => nearParameter (chaosSubsequence n)
  have hm (n : ℕ) : Measurable (fun ω => shapeMeasure (γ n) 0 ω (cylinderTail K)) :=
    (Measure.measurable_coe (cylinderTail_open K).measurableSet).comp (measurable_shapeMeasure _ _)
  have hY : ∀ᵐ ω ∂shapeLaw, ∀ n, MoT.S03A2.AreaWeyl (γ n) (lateralField ω) := by
    apply ae_all_iff.2
    intro n
    exact Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (MoT.S04C3.ae_plane (P53.nearParameter_mem _)))
  have hl : ∀ᵐ ω ∂shapeLaw, criticalCylinderMeasure ω (cylinderTail K) ≤
      liminf (fun n => shapeMeasure (γ n) 0 ω (cylinderTail K)) atTop := by
    filter_upwards [radial_starts_ae, hY] with ω hω hYω
    by_cases hz : lateralCritical ω = 0
    · simp [criticalCylinderMeasure, hz]
    · exact vague_open_punctured (shape_vague_of_critical hω hYω hz) (cylinderTail_open K)
        (fun z hz => by
          simpa [points, deletedPlane, win, isOpen_compl_singleton.interior_eq] using hz.1)
  have hγ : Tendsto γ atTop (𝓝 2) :=
    P53.nearParameter_tendsto.comp P53.chaosSubsequence_strictMono.tendsto_atTop
  apply moment_liminf_bound shapeLaw hs hm hl
  filter_upwards [hγ.eventually (lt_mem_nhds hγ₀)] with n hn
  exact H (γ n) ⟨hn, (P53.nearParameter_mem _).2⟩

end CriticalFK.P44

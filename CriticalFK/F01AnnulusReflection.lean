import CriticalFK.F01CircleReflection

/-! Schwarz reflection enlarges an outer collar to the full reciprocal annulus. -/

noncomputable section
open Set Metric
open IGBlueprint.Lib.N74_1Collar (rf norm_rf)

namespace CriticalFK.F01

def reciprocalAnnulus (R : ℝ) : Set ℂ := {z | R⁻¹ < ‖z‖ ∧ ‖z‖ < R}

theorem reciprocalAnnulus_open (R : ℝ) : IsOpen (reciprocalAnnulus R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem reciprocalAnnulus_nonzero {R : ℝ} (hR : 1 < R) {z : ℂ}
    (hz : z ∈ reciprocalAnnulus R) : z ≠ 0 := by
  exact norm_pos_iff.mp ((inv_pos.mpr (zero_lt_one.trans hR)).trans hz.1)

theorem reciprocalAnnulus_reflect {R : ℝ} (hR : 1 < R) :
    MapsTo rf (reciprocalAnnulus R) (reciprocalAnnulus R) := by
  intro z hz
  have hRp : 0 < R := zero_lt_one.trans hR
  have hzp := norm_pos_iff.mpr (reciprocalAnnulus_nonzero hR hz)
  change R⁻¹ < ‖rf z‖ ∧ ‖rf z‖ < R
  rw [norm_rf]
  exact ⟨(inv_lt_inv₀ hRp hzp).mpr hz.2, (inv_lt_comm₀ hzp hRp).mpr hz.1⟩

theorem reflect_outer_annulus {R : ℝ} (hR : 1 < R) {f : ℂ → ℂ}
    (hc : ContinuousOn f {z | 1 ≤ ‖z‖ ∧ ‖z‖ < R})
    (hd : DifferentiableOn ℂ f {z | 1 < ‖z‖ ∧ ‖z‖ < R})
    (hi : InjOn f {z | 1 ≤ ‖z‖ ∧ ‖z‖ < R})
    (hb : ∀ z, ‖z‖ = 1 → ‖f z‖ = 1)
    (hs : ∀ z, 1 < ‖z‖ → ‖z‖ < R → 0 < ‖f z‖ ∧ ‖f z‖ < 1) :
    DifferentiableOn ℂ (circleReflectExtension f) (reciprocalAnnulus R) ∧
      InjOn (circleReflectExtension f) (reciprocalAnnulus R) ∧
      EqOn (circleReflectExtension f) f {z | 1 ≤ ‖z‖ ∧ ‖z‖ < R} ∧
      ∀ z ∈ reciprocalAnnulus R,
        (‖z‖ < 1 → 1 < ‖circleReflectExtension f z‖) ∧
        (‖z‖ = 1 → ‖circleReflectExtension f z‖ = 1) ∧
        (1 < ‖z‖ → ‖circleReflectExtension f z‖ < 1) := by
  have hn : ∀ z ∈ reciprocalAnnulus R, z ≠ 0 := fun _ hz => reciprocalAnnulus_nonzero hR hz
  have hc' : ContinuousOn f (reciprocalAnnulus R ∩ {z | 1 ≤ ‖z‖}) :=
    hc.mono (fun _ hz => ⟨hz.2, hz.1.2⟩)
  have hb' : ∀ z ∈ reciprocalAnnulus R, ‖z‖ = 1 → ‖f z‖ = 1 := fun z _ => hb z
  have hs' : ∀ z ∈ reciprocalAnnulus R, 1 < ‖z‖ → 0 < ‖f z‖ ∧ ‖f z‖ < 1 :=
    fun z hz h => hs z h hz.2
  have hi' : InjOn f (reciprocalAnnulus R ∩ {z | 1 ≤ ‖z‖}) :=
    fun _ hz _ hw => hi ⟨hz.2, hz.1.2⟩ ⟨hw.2, hw.1.2⟩
  refine ⟨circleReflectExtension_differentiable (reciprocalAnnulus_open R) hn
      (reciprocalAnnulus_reflect hR) hc' hb' hs' (hd.mono (fun _ hz => ⟨hz.2, hz.1.2⟩)),
    circleReflectExtension_injOn hn (reciprocalAnnulus_reflect hR) hb' hs' hi',
    fun z hz => circleReflectExtension_outer f hz.1, ?_⟩
  intro z hz
  exact circleReflectExtension_norm hn (reciprocalAnnulus_reflect hR) hb' hs' hz

end CriticalFK.F01

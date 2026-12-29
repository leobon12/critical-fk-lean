import CriticalFK.P1252Det
import CriticalFK.P1252Noise
import CriticalFK.P206SideFullKernel
import CriticalFK.P205Level

/-! P1252: the readings of the joint mean, on almost every fibre of the other wall. The
residual of the other side is quiet under the law `P₀` before conditioning; this passes to
the fibres of the dominated law `P`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1252
open S10 P205 P801 P1188

theorem measurable_inf_side (s s₂ : Side) : Measurable fun x : S10.Wall × S10.Wall =>
    sideWindow x.2 s ⊓ sideWindow x.1 s₂ :=
  P201.meas_inf.comp (((P206.measurable_sideWindow s).comp measurable_snd).prodMk
    ((P206.measurable_sideWindow s₂).comp measurable_fst))

theorem side_good {W : S10.Wall} (hW : W.Valid) (s : Side) :
    Extended (sideChart W s) disc (W.side s) ∧ points (sideWindow W s) = flat (W.side s) ∧
      LQGMetric.ZBAdmissible (sideWindow W s) :=
  ⟨(sideChart_spec hW s).1, P206.points_side W s, P206.side_admissible hW s⟩

/-- One sample: two quiet residuals give the readings of the mean of the joint record. -/
theorem reads_of_quiet {W : S10.Wall} (hW : W.Valid) {s : Side} {K K' g g' : PlaneField}
    {c r : ℝ} (hlift : K = shift K' r)
    (hg' : ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow W s) → g' φ = c * mass φ)
    (h1 : K - g ∈ Quiet (sideChart W s)) (h2 : K' - g' ∈ Quiet (sideChart W s))
    (b : Bool) {χ : ℝ → ℝ} (hχ : χ ∈ tests) :
    Tendsto (fun n => g (transportedSleeve ⊤ (sideChart W s) (if b then Real.pi else 0) n χ))
      atTop (𝓝 ((c + r) * ∫ t, χ t)) := by
  obtain ⟨hf, hp, -⟩ := side_good hW s
  have ha := tests_angular χ hχ
  have h3 := ((h2 b χ hχ).sub (h1 b χ hχ)).add_const ((c + r) * ∫ t, χ t)
  rw [sub_zero, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [mass_sleeve hf (if b then Real.pi else 0) ha,
    transported hf (if b then Real.pi else 0) ha] with n hm hs
  set φ := transportedSleeve ⊤ (sideChart W s) (if b then Real.pi else 0) n χ
  have e1 : K φ = K' φ + r * mass φ := by rw [hlift, Lib.N25_2Pin.shift_apply]
  have e2 : g' φ = c * mass φ := hg' φ (hs.1.trans hp.symm.subset)
  show (K' φ - g' φ) - (K φ - g φ) + _ = g φ
  rw [e1, e2, hm]
  ring

/-- Both residuals are quiet on almost every fibre of the other wall. -/
theorem both_quiet {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {μ μ₀ : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure μ₀] (hac : μ ≪ μ₀)
    {W₁ W₂ : Ω → S10.Wall} (h1 : Measurable W₁) (h2 : Measurable W₂) {s s₂ : Side}
    {N N' : Ω → PlaneField} (hN : Measurable N) (hN' : Measurable N')
    (hv : ∀ᵐ ω ∂μ₀, (W₂ ω).Valid)
    (hc : ∀ B : Set (S10.Wall × S10.Wall), MeasurableSet B → ∀ φ : PlaneTest,
      (∫ ω in (fun ω => (W₂ ω, W₁ ω)) ⁻¹' B, cis (N ω φ) ∂μ) =
        ∫ ω in (fun ω => (W₂ ω, W₁ ω)) ⁻¹' B, charGaussian 0
          (greenCov (points (sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂)) φ φ) ∂μ)
    (hc' : ∀ B : Set S10.Wall, MeasurableSet B → ∀ φ : PlaneTest,
      (∫ ω in W₂ ⁻¹' B, cis (N' ω φ) ∂μ₀) =
        ∫ ω in W₂ ⁻¹' B, charGaussian 0
          (greenCov (points (sideWindow (W₂ ω) s₂)) φ φ) ∂μ₀) :
    ∀ᵐ y ∂μ.map W₂, ∀ᵐ ω ∂condDistrib id W₂ μ y,
      N ω ∈ Quiet (sideChart y s₂) ∧ N' ω ∈ Quiet (sideChart y s₂) := by
  let := P206.wall_standardBorel
  let : Nonempty S10.Wall := ⟨defaultWall⟩
  have k1 := noise_fibres (μ := μ) hN (R := fun ω => (W₂ ω, W₁ ω)) (h2.prodMk h1)
    (a := Prod.fst) measurable_fst (measurable_inf_side s s₂) hc
    (f := fun y => sideChart y s₂) (V := fun y => y.side s₂) (W := fun y => sideWindow y s₂)
    (Lib.N22_1.ae_map_pred_source_sigmaFinite (h2.prodMk h1) (by
      filter_upwards [hac.ae_le hv] with ω hω
      obtain ⟨a, b, c⟩ := side_good hω s₂
      exact ⟨a, b, c, inf_le_right⟩))
  have k2 := noise_fibres (μ := μ₀) hN' (R := W₂) h2 (a := id) measurable_id
    (P206.measurable_sideWindow s₂) hc'
    (f := fun y => sideChart y s₂) (V := fun y => y.side s₂) (W := fun y => sideWindow y s₂)
    (Lib.N22_1.ae_map_pred_source_sigmaFinite h2 (by
      filter_upwards [hv] with ω hω
      obtain ⟨a, b, c⟩ := side_good hω s₂
      exact ⟨a, b, c, le_rfl⟩))
  have k3 := fibres_mono (p := fun y ω => N' ω ∈ Quiet (sideChart y s₂)) hac h2 k2
  filter_upwards [k1, k3] with y a b
  filter_upwards [a, b] with ω a b using ⟨a, b⟩

end CriticalFK.P1252

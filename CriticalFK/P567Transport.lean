import CriticalFK.P567Defs
import Mathlib.Probability.Kernel.CondDistrib

/-! P567: transport by conditional resampling, only measure theory. A sample ω in X with fields g ω and a pool; the new
sample is drawn given the changed fields, the kept reading u of ω and the reading v of one proposal of the pool. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P567.Resample

variable {A X Y Z P : Type} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace P]

section
variable {μ : Measure X} [IsFiniteMeasure μ] {g : X → A} (hg : Measurable g) {K : Kernel A X} [IsMarkovKernel K]
  (hK : μ.map (fun ω => (g ω, ω)) = (μ.map g) ⊗ₘ K)
include hg hK

/-- Integration over the sample, first over the fields. -/
theorem lintegral_disint {H : A × X → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, H (g ω, ω) ∂μ = ∫⁻ F, ∫⁻ ω, H (F, ω) ∂K F ∂(μ.map g) := by
  rw [← Measure.lintegral_compProd hH, ← hK]
  exact (lintegral_map hH (hg.prodMk measurable_id)).symm

/-- The law of (changed fields, kept reading, proposal reading) is dominated by the law of the same readings of one sample. -/
theorem read_le {Q : Kernel X P} [IsMarkovKernel Q] {ev : P → X} (hev : Measurable ev) {sb sf : A → A} (hsb : Measurable sb)
    (hsf : Measurable sf) (hQ : ∀ ω, (Q ω).map ev = K (sb (g ω))) {u : X → Y} {v : X → Z} (hu : Measurable u)
    (hv : Measurable v)
    (hreg : ∀ᵐ F ∂μ.map g, (K (sf F)).map (fun ω => (u ω, v ω)) = ((K F).map u).prod ((K (sb F)).map v))
    {ψ : A → ℝ≥0∞} (hψ : Measurable ψ) {S : Set A} (hS : MeasurableSet S) {Λ : ℝ≥0∞}
    (hdom : ∀ J : A → ℝ≥0∞, Measurable J → ∫⁻ F in S, J (sf F) ∂(μ.map g).withDensity ψ ≤
      Λ * ∫⁻ F, J F ∂(μ.map g).withDensity ψ)
    {h : A × (Y × Z) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, ψ (g ω.1) * S.indicator 1 (g ω.1) * h (sf (g ω.1), (u ω.1, v (ev ω.2))) ∂(μ ⊗ₘ Q) ≤
      Λ * ∫⁻ ω, ψ (g ω) * h (g ω, (u ω, v ω)) ∂μ := by
  have hSm : Measurable (S.indicator (1 : A → ℝ≥0∞)) := measurable_one.indicator hS
  have m1 : Measurable fun ω : X × P => ψ (g ω.1) * S.indicator 1 (g ω.1) * h (sf (g ω.1), (u ω.1, v (ev ω.2))) := by
    fun_prop
  let J : A → ℝ≥0∞ := fun F => ∫⁻ ω, h (F, (u ω, v ω)) ∂K F
  have mJ : Measurable J := by
    have : Measurable fun z : A × X => h (z.1, (u z.2, v z.2)) := by fun_prop
    exact this.lintegral_kernel_prod_right'
  have e1 : ∫⁻ ω, ψ (g ω.1) * S.indicator 1 (g ω.1) * h (sf (g ω.1), (u ω.1, v (ev ω.2))) ∂(μ ⊗ₘ Q) =
      ∫⁻ ω, ψ (g ω) * S.indicator 1 (g ω) * ∫⁻ ω₁, h (sf (g ω), (u ω, v ω₁)) ∂K (sb (g ω)) ∂μ := by
    rw [Measure.lintegral_compProd m1]
    refine lintegral_congr fun ω => ?_
    have m2 : Measurable fun ω₁ => h (sf (g ω), (u ω, v ω₁)) := by fun_prop
    change ∫⁻ p, ψ (g ω) * S.indicator 1 (g ω) * h (sf (g ω), (u ω, v (ev p))) ∂Q ω = _
    rw [← hQ, lintegral_map m2 hev]
    exact lintegral_const_mul _ (m2.comp hev)
  have m3 : Measurable fun z : A × X => ψ z.1 * S.indicator 1 z.1 * ∫⁻ ω₁, h (sf z.1, (u z.2, v ω₁)) ∂K (sb z.1) := by
    refine ((hψ.comp measurable_fst).mul (hSm.comp measurable_fst)).mul ?_
    have : Measurable fun z : (A × X) × X => h (sf z.1.1, (u z.1.2, v z.2)) := by fun_prop
    exact this.lintegral_kernel_prod_right' (κ := K.comap (fun z : A × X => sb z.1) (hsb.comp measurable_fst))
  have e2 : ∫⁻ ω, ψ (g ω) * S.indicator 1 (g ω) * ∫⁻ ω₁, h (sf (g ω), (u ω, v ω₁)) ∂K (sb (g ω)) ∂μ =
      ∫⁻ F, ψ F * (S.indicator 1 F * J (sf F)) ∂(μ.map g) := by
    rw [lintegral_disint hg hK (H := fun z => ψ z.1 * S.indicator 1 z.1 * ∫⁻ ω₁, h (sf z.1, (u z.2, v ω₁)) ∂K (sb z.1)) m3]
    refine lintegral_congr_ae (hreg.mono fun F hF => ?_)
    have m4 : Measurable fun w : Y × Z => h (sf F, w) := by fun_prop
    have m5 : Measurable fun ω => ∫⁻ ω₁, h (sf F, (u ω, v ω₁)) ∂K (sb F) := by
      have : Measurable fun z : X × X => h (sf F, (u z.1, v z.2)) := by fun_prop
      exact this.lintegral_prod_right'
    change ∫⁻ ω, ψ F * S.indicator 1 F * ∫⁻ ω₁, h (sf F, (u ω, v ω₁)) ∂K (sb F) ∂K F = _
    rw [lintegral_const_mul _ m5, mul_assoc]
    congr 2
    change _ = ∫⁻ ω, h (sf F, (u ω, v ω)) ∂K (sf F)
    have : IsProbabilityMeasure ((K (sb F)).map v) :=
      (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).2 inferInstance
    rw [← lintegral_map m4 (hu.prodMk hv), hF, lintegral_prod _ m4.aemeasurable, lintegral_map m4.lintegral_prod_right' hu]
    exact lintegral_congr fun ω => by
      have m9 : Measurable fun w : Z => h (sf F, (u ω, w)) := by fun_prop
      exact (lintegral_map m9 hv).symm
  have e3 : ∫⁻ ω, ψ (g ω) * h (g ω, (u ω, v ω)) ∂μ = ∫⁻ F, J F ∂(μ.map g).withDensity ψ := by
    have m6 : Measurable fun z : A × X => ψ z.1 * h (z.1, (u z.2, v z.2)) := by fun_prop
    rw [lintegral_disint hg hK (H := fun z => ψ z.1 * h (z.1, (u z.2, v z.2))) m6, lintegral_withDensity_eq_lintegral_mul _ hψ mJ]
    refine lintegral_congr fun F => ?_
    have m7 : Measurable fun ω => h (F, (u ω, v ω)) := by fun_prop
    exact lintegral_const_mul (ψ F) m7
  have e4 : ∫⁻ F, ψ F * (S.indicator 1 F * J (sf F)) ∂(μ.map g) = ∫⁻ F in S, J (sf F) ∂(μ.map g).withDensity ψ := by
    have m8 : Measurable fun F => S.indicator 1 F * J (sf F) := hSm.mul (mJ.comp hsf)
    rw [← lintegral_indicator hS]
    have : (S.indicator fun F => J (sf F)) = fun F => S.indicator 1 F * J (sf F) := by
      funext F; by_cases hF : F ∈ S <;> simp [hF]
    rw [this, lintegral_withDensity_eq_lintegral_mul _ hψ m8]
    rfl
  rw [e1, e2, e4, e3]
  exact hdom J mJ

/-- Drawing the sample given its readings, and then a fresh pool, gives back the weighted law. -/
theorem redraw [StandardBorelSpace X] [Nonempty X] {Q : Kernel X P} [IsMarkovKernel Q] {u : X → Y} {v : X → Z}
    (hu : Measurable u) (hv : Measurable v) {ψ : A → ℝ≥0∞} (hψ : Measurable ψ) {B : Set (X × P)} (hB : MeasurableSet B) :
    ∫⁻ ω, ψ (g ω) * (condDistrib id (fun ω => (g ω, (u ω, v ω))) μ (g ω, (u ω, v ω)) ⊗ₘ Q) B ∂μ =
      (μ ⊗ₘ Q).withDensity (fun ω => ψ (g ω.1)) B := by
  have hV : Measurable fun ω => (g ω, (u ω, v ω)) := hg.prodMk (hu.prodMk hv)
  set R := condDistrib id (fun ω => (g ω, (u ω, v ω))) μ
  have mQ : Measurable fun ω => Q ω (Prod.mk ω ⁻¹' B) := Kernel.measurable_kernel_prodMk_left hB
  have mH : Measurable fun z : (A × (Y × Z)) × X => ψ z.1.1 * Q z.2 (Prod.mk z.2 ⁻¹' B) :=
    (hψ.comp measurable_fst.fst).mul (mQ.comp measurable_snd)
  have hR : (μ.map fun ω => (g ω, (u ω, v ω))) ⊗ₘ R = μ.map fun ω => ((g ω, (u ω, v ω)), id ω) :=
    compProd_map_condDistrib hV.aemeasurable measurable_id.aemeasurable
  have e := Measure.lintegral_compProd (μ := μ.map fun ω => (g ω, (u ω, v ω))) (κ := R) mH
  rw [hR, lintegral_map mH (hV.prodMk measurable_id), lintegral_map (mH.lintegral_kernel_prod_right') hV] at e
  have mI : Measurable (B.indicator fun ω : X × P => ψ (g ω.1)) := (hψ.comp (hg.comp measurable_fst)).indicator hB
  rw [withDensity_apply _ hB, ← lintegral_indicator hB, Measure.lintegral_compProd mI]
  refine Eq.trans ?_ (e.symm.trans ?_)
  · refine lintegral_congr fun ω => ?_
    rw [Measure.compProd_apply hB]
    exact (lintegral_const_mul _ mQ).symm
  · refine lintegral_congr fun ω => ?_
    have : (fun p : P => B.indicator (fun ω : X × P => ψ (g ω.1)) (ω, p)) = (Prod.mk ω ⁻¹' B).indicator fun _ => ψ (g ω) := by
      funext p; by_cases hp : (ω, p) ∈ B
      · rw [indicator_of_mem hp, indicator_of_mem (by exact hp)]
      · rw [indicator_of_notMem hp, indicator_of_notMem (by exact hp)]
    change ψ (g ω) * Q ω _ = ∫⁻ p, B.indicator (fun ω : X × P => ψ (g ω.1)) (ω, p) ∂Q ω
    rw [this, lintegral_indicator_const (measurable_prodMk_left hB)]
    rfl

end
end CriticalFK.P567.Resample

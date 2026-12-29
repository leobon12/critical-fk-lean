import CriticalFK.P494Scale
import CriticalFK.P494Density
import CriticalFK.P189Proper
import Mathlib.Probability.Kernel.Disintegration.Unique

/-! P494: the conditional law of the critical disk of perimeter 1 given its area; all kernels `S08.diskAreaKernel 2 s` are its
images under the scaling, for almost every area. So `S08.U5_9_measurable` is not needed. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S04 S08

attribute [local instance] standard_state

theorem areaDensity_d (s v : ℝ) : areaDensity 1 s v = ENNReal.ofReal (S03.d s v) := by
  unfold areaDensity S03.d
  by_cases hv : 0 < v
  · rw [ite_eq_left hv, ite_eq_left hv]
    congr 1
    rw [Real.Gamma_one, show (2 * (1 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (-1 - (1 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, div_one]
    norm_cast
  · rw [ite_eq_right hv, ite_eq_right hv, ENNReal.ofReal_zero]

theorem areaLaw_unit : diskAreaLaw 1 1 = unitArea := by
  unfold diskAreaLaw unitArea
  congr 1; funext v; exact areaDensity_d 1 v

instance disk_prob' (s : ℝ) : IsProbabilityMeasure (diskLaw 2 s) := P101.disk_prob (Or.inr rfl) s

theorem area_law {s : ℝ} (hs : 0 < s) : (diskLaw 2 s).map diskArea = diskAreaLaw 1 s := (P158.l44 s hs).2.2.1

theorem measurable_mark : Measurable fun d : DiskState => (diskArea d, d) := P170.measurable_diskArea.prodMk measurable_id

/-- Area and disk. -/
def joint (s : ℝ) : Measure (ℝ × DiskState) := (diskLaw 2 s).map fun d => (diskArea d, d)

instance (s : ℝ) : IsProbabilityMeasure (joint s) := (Measure.isProbabilityMeasure_map_iff measurable_mark.aemeasurable).2 inferInstance

instance : Nonempty DiskState := (diskLaw 2 1).nonempty_of_neZero

theorem joint_fst {s : ℝ} (hs : 0 < s) : (joint s).fst = diskAreaLaw 1 s := by
  rw [← area_law hs, joint, Measure.fst, Measure.map_map measurable_fst measurable_mark]; rfl

/-- The critical disk of perimeter 1 given its area. -/
def ker : Kernel ℝ DiskState := (joint 1).condKernel

instance : IsMarkovKernel ker := by unfold ker; infer_instance

theorem ker_spec : unitArea ⊗ₘ ker = joint 1 := by
  rw [← areaLaw_unit, ← joint_fst one_pos]; unfold ker; exact (joint 1).disintegrate _

instance : IsProbabilityMeasure unitArea := by
  rw [← areaLaw_unit, ← joint_fst one_pos]; infer_instance

/-- Integration over the disk through its area. -/
theorem ker_integral {F : ℝ → DiskState → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ d, F (diskArea d) d ∂diskLaw 2 1 = ∫⁻ v, ∫⁻ d, F v d ∂ker v ∂unitArea := by
  have e := Measure.lintegral_compProd (μ := unitArea) (κ := ker) hF
  rw [ker_spec, joint, lintegral_map hF measurable_mark] at e
  exact e

theorem ker_area : ∀ᵐ v ∂unitArea, ∀ᵐ d ∂ker v, diskArea d = v := by
  have hm : MeasurableSet {p : ℝ × DiskState | diskArea p.2 = p.1} :=
    measurableSet_eq_fun (P170.measurable_diskArea.comp measurable_snd) measurable_fst
  have h : ∀ᵐ p ∂unitArea ⊗ₘ ker, diskArea p.2 = p.1 := by
    rw [ker_spec, joint, ae_map_iff measurable_mark.aemeasurable hm]
    exact ae_of_all _ fun d => rfl
  exact Measure.ae_ae_of_ae_compProd h

/-- The kernel at perimeter `s`. -/
def scaled (s : ℝ) (v : ℝ) : Measure DiskState := (ker (v / s ^ 2)).map (scaleDisk (s ^ 2))

instance scaled_prob (s v : ℝ) : IsProbabilityMeasure (scaled s v) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_scaleAt _).aemeasurable).2 inferInstance

theorem measurable_scaled : Measurable (Function.uncurry scaled) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have e : (fun p : ℝ × ℝ => Function.uncurry scaled p A) =
      fun p : ℝ × ℝ => ker (p.2 / p.1 ^ 2) (Prod.mk p ⁻¹' {q : (ℝ × ℝ) × DiskState | scaleDisk (q.1.1 ^ 2) q.2 ∈ A}) := by
    funext p
    exact Measure.map_apply (measurable_scaleAt _) hA
  have hm : MeasurableSet {q : (ℝ × ℝ) × DiskState | scaleDisk (q.1.1 ^ 2) q.2 ∈ A} :=
    (measurable_scaleDisk.comp ((measurable_fst.comp measurable_fst).pow_const 2 |>.prodMk measurable_snd)) hA
  rw [e]
  exact Kernel.measurable_kernel_prodMk_left (κ := ker.comap (fun p : ℝ × ℝ => p.2 / p.1 ^ 2) (by fun_prop)) hm

theorem measurable_scaledAt (s : ℝ) : Measurable (scaled s) := by
  have h : Measurable fun v : ℝ => Function.uncurry scaled (s, v) := measurable_scaled.comp measurable_prodMk_left
  exact h

theorem areaLaw_scale {s : ℝ} (hs : 0 < s) : diskAreaLaw 1 s = unitArea.map fun v => s ^ 2 * v := by
  have h2 : 0 < s ^ 2 := by positivity
  rw [← area_law hs, disk_scale hs, Measure.map_map P170.measurable_diskArea (measurable_scaleAt _), ← areaLaw_unit, ← area_law one_pos,
    Measure.map_map (by fun_prop) P170.measurable_diskArea]
  congr 1; funext d; exact area_scale h2 d

theorem scaled_spec {s : ℝ} (hs : 0 < s) : diskAreaLaw 1 s ⊗ₘ (⟨scaled s, measurable_scaledAt s⟩ : Kernel ℝ DiskState) = joint s := by
  have h2 : 0 < s ^ 2 := by positivity
  have hk : IsMarkovKernel (⟨scaled s, measurable_scaledAt s⟩ : Kernel ℝ DiskState) := ⟨fun v => scaled_prob s v⟩
  have hsf : SFinite (diskAreaLaw 1 s) := by rw [← joint_fst hs]; infer_instance
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have mS := measurable_scaleAt (s ^ 2)
  have mF : Measurable fun d => F (diskArea d, d) := hF.comp measurable_mark
  rw [Measure.lintegral_compProd hF, areaLaw_scale hs, lintegral_map hF.lintegral_kernel_prod_right' (by fun_prop), joint,
    lintegral_map hF measurable_mark, disk_scale hs, lintegral_map mF mS]
  have e := ker_integral (F := fun v d => F (s ^ 2 * v, scaleDisk (s ^ 2) d))
    (hF.comp ((by fun_prop : Measurable fun p : ℝ × DiskState => s ^ 2 * p.1).prodMk (mS.comp measurable_snd)))
  simp only [area_scale h2]
  rw [e]
  refine lintegral_congr fun v => ?_
  change ∫⁻ d, F (s ^ 2 * v, d) ∂(ker (s ^ 2 * v / s ^ 2)).map (scaleDisk (s ^ 2)) = _
  have mG : Measurable fun d => F (s ^ 2 * v, d) := hF.comp measurable_prodMk_left
  rw [mul_div_cancel_left₀ _ h2.ne', lintegral_map mG mS]

/-- One family for all perimeters. -/
theorem scaled_kernel : IsDiskAreaKernel 2 scaled := by
  refine ⟨measurable_scaled, fun s hs => ?_⟩
  rw [P189.shape_two]
  have hsf : SFinite (diskAreaLaw 1 s) := by rw [← joint_fst hs]; infer_instance
  have hk : IsMarkovKernel (⟨scaled s, measurable_scaledAt s⟩ : Kernel ℝ DiskState) := ⟨fun v => scaled_prob s v⟩
  refine ⟨measurable_scaledAt s, area_law hs, ?_, ?_⟩
  · have e := congrArg Measure.snd (scaled_spec hs)
    rw [Measure.snd_compProd, joint, Measure.snd, Measure.map_map measurable_snd measurable_mark] at e
    exact (Measure.map_id.symm.trans e.symm)
  · have hm : MeasurableSet {p : ℝ × DiskState | diskArea p.2 = p.1} :=
      measurableSet_eq_fun (P170.measurable_diskArea.comp measurable_snd) measurable_fst
    have h : ∀ᵐ p ∂diskAreaLaw 1 s ⊗ₘ (⟨scaled s, measurable_scaledAt s⟩ : Kernel ℝ DiskState), diskArea p.2 = p.1 := by
      rw [scaled_spec hs, joint, ae_map_iff measurable_mark.aemeasurable hm]
      exact ae_of_all _ fun d => rfl
    exact (Measure.ae_ae_of_ae_compProd h).mono fun v hv => ⟨scaled_prob s v, hv⟩

theorem chosen_kernel : IsDiskAreaKernel 2 (diskAreaKernel 2) := by
  have h : ∃ K, IsDiskAreaKernel 2 K := ⟨_, scaled_kernel⟩
  rw [show diskAreaKernel 2 = h.choose from dite_eq_left h]; exact h.choose_spec

/-- A disintegration over the area is unique. -/
theorem kernel_unique {s : ℝ} (hs : 0 < s) {K : ℝ → Measure DiskState}
    (h : IsAreaDisintegration (diskLaw 2 s) diskArea (diskAreaLaw 1 s) K) : ∀ᵐ v ∂diskAreaLaw 1 s, K v = (joint s).condKernel v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hP : MeasurableSet {v | IsProbabilityMeasure (K v)} := by
    have : {v | IsProbabilityMeasure (K v)} = {v | K v univ = 1} := by
      ext v; exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
    rw [this]; exact ((Measure.measurable_coe .univ).comp h1) (measurableSet_singleton _)
  let d₀ : DiskState := Classical.arbitrary _
  let K' : Kernel ℝ DiskState := ⟨fun v => if IsProbabilityMeasure (K v) then K v else Measure.dirac d₀, Measurable.ite hP h1 measurable_const⟩
  have hK' : ∀ v, K' v = if IsProbabilityMeasure (K v) then K v else Measure.dirac d₀ := fun _ => rfl
  have hk : IsMarkovKernel K' := ⟨fun v => by rw [hK']; split_ifs with h; exacts [h, inferInstance]⟩
  have hsf : IsProbabilityMeasure (diskAreaLaw 1 s) := by rw [← joint_fst hs]; infer_instance
  have hae : ∀ᵐ v ∂diskAreaLaw 1 s, K' v = K v := h4.mono fun v hv => by rw [hK', ite_eq_left hv.1]
  have key : joint s = (joint s).fst ⊗ₘ K' := by
    rw [joint_fst hs]
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    rw [Measure.lintegral_compProd hF, joint, lintegral_map hF measurable_mark]
    conv_lhs => rw [h3]
    have mF : Measurable fun d => F (diskArea d, d) := hF.comp measurable_mark
    rw [Measure.lintegral_bind h1.aemeasurable mF.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hae, h4] with v e1 e2
    rw [e1]
    exact lintegral_congr_ae (e2.2.mono fun d hd => by simp only [hd])
  have := eq_condKernel_of_measure_eq_compProd K' key
  rw [joint_fst hs] at this
  filter_upwards [this, hae] with v e1 e2
  rw [← e2, e1]

theorem kernel_eq {s : ℝ} (hs : 0 < s) : ∀ᵐ v : ℝ, 0 < v → diskAreaKernel 2 s v = scaled s v := by
  refine P189.ae_area hs ?_
  have h1 := chosen_kernel.2 s hs
  have h2 := scaled_kernel.2 s hs
  rw [P189.shape_two] at h1 h2
  filter_upwards [kernel_unique hs h1, kernel_unique hs h2] with v e1 e2
  rw [e1, e2]

end CriticalFK.P494

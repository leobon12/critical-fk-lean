import CriticalFK.P25Star
import IGBlueprint.Lib.N78_MxuCnd
import IGBlueprint.Lib.N42_1StageCurve

/-! P464, `Q13_grid`, 4: the field given the level line up to the fixed capacity `T`, for every legal word and every `κ ≤ 4`: Gaussian characters of the
complement of the head with the Borel mean `hm`. (`N78_Mxu.law_head` for `q = 4`, without the thin trace: `P25.thru` instead.) -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P464
open IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Kmv IGBlueprint.Lib.N4_5L InteractingSLE.WangWu
open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub)
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N4_5MeanObserve (meanObs measurable_meanObs)

variable {k : ℝ} {w : Word}

/-- The line up to the capacity `T`. -/
def sg (w : Word) (T : ℝ≥0) (c : Curve) : Curve := N42_1StageCurve.segment (stageOf w c) T

theorem meas_seg (T : ℝ≥0) : Measurable fun a : Stage => N42_1StageCurve.segment a T := by
  have h : Measurable fun a : Stage => (a, T) := measurable_id.prodMk measurable_const
  have h1 := N42_1StageCurve.measurable_segment.comp h
  simpa only [Function.comp_def] using h1

theorem meas_sg (T : ℝ≥0) : Measurable (sg w T) := (meas_seg T).comp (measurable_stageOf w)

/-- The Borel mean of a path. -/
def hm (k : ℝ) (w : Word) (c : Curve) (z : ℂ) : ℝ := meanObs k w (z, stageOf w c)

theorem meas_hm : Measurable fun p : ℂ × Curve => hm k w p.2 p.1 := by
  have h : Measurable fun p : ℂ × Curve => (p.1, stageOf w p.2) := measurable_fst.prodMk ((measurable_stageOf w).comp measurable_snd)
  exact (measurable_meanObs k w).comp h

/-! ### One stage -/

section Stage
variable {a : Stage} {T : ℝ≥0}

theorem seg_eq (hF : Facts w a) (hl : a.life = ⊤) : N42_1StageCurve.segment a T = (RootData.stopped a T).path := by
  rw [N42_1StageCurve.segment_eq a T (N4_3Start.eta_continuous hF.gen)]
  exact (N78_Mxu.stop_seg hF (by rw [hl]; exact ENNReal.coe_lt_top)).symm

theorem hm_stop (hF : Facts w a) (hl : a.life = ⊤) (h0 : 0 < T) (z : ℂ) :
    hm k w (RootData.stopped a T).path z = obsMean k w (RootData.stopped a T).path z := by
  have hT : (T : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
  rw [flow_stop hF hT, ite_eq_right h0.ne']
  unfold hm; rw [stageOf_stop hF hT]

/-- The two means of a stopped path agree. -/
theorem flow_hm (hF : Facts w a) (hl : a.life = ⊤) (hw : w.legal) (hr : IsRunOf w a.path a) (h0 : 0 < T) {z : ℂ}
    (hz : z ∈ offTr (RootData.stopped a T).path) :
    flowMean k w (RootData.stopped a T).path z = hm k w (RootData.stopped a T).path z := by
  have hT : (T : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
  have hz' : z ∈ offAt a T := by have := trace_stop hF hT; rw [← this]; exact hz
  rw [hm_stop hF hl h0]
  by_cases h : z ∈ QuantumZipper.fwdHull (drv a) T
  · have hM : N18_1Fin.MeanConv k w a := meanConv hF hl hw
    have hl0 : 0 < a.life := bot_le.trans_lt hT
    have hzo : z ∈ offTr a.path := off_whole hF hT isPreconnected_singleton (singleton_subset_iff.2 hz') (mem_singleton z) h rfl
    rw [flow_same hF hr hM hT hz' h, flow_closed hF hl hw hz' h]
    exact (obs_lim hF hzo (closing_pos' hF hl0 hzo.1) (conv_lim hF hr hl0 hM hzo)).symm
  · rw [flowMean_open hF hr hT hz'.1 h, flow_open hF hT hz'.1 h]

theorem hm_cont (hF : Facts w a) (hl : a.life = ⊤) (hw : w.legal) (hr : IsRunOf w a.path a) (h0 : 0 < T) :
    ContinuousOn (hm k w (RootData.stopped a T).path) (offTr (RootData.stopped a T).path) :=
  (cont_stop hF hr (meanConv hF hl hw) (by rw [hl]; exact ENNReal.coe_lt_top)).congr fun z hz => (flow_hm hF hl hw hr h0 hz).symm

end Stage

/-! ### The kernel -/

/-- `N4_5ZW.ae_condKernel_on` for every law of a path and a field. -/
theorem kernel_on {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Measure (Curve × HField)}
    [IsProbabilityMeasure ρ] {A : MeasurableSpace Ω} (hA : A ≤ mΩ) {Z : Ω → Curve} (hZ : Measurable[A] Z)
    {Y : Ω → HField} (hY : Measurable[mΩ] Y) (hlaw : @Measure.map _ _ mΩ _ (fun ω => (Z ω, Y ω)) P = ρ)
    {V : Set Curve} (hV : MeasurableSet V) {f : HField → ℂ} (hf : Measurable f) (hi : Integrable (f ∘ Y) P)
    {g : Curve → ℂ} (hg : Measurable g) (hgi : Integrable (g ∘ Z) P) (h : ∀ᵐ ω ∂P, Z ω ∈ V → P[f ∘ Y | A] ω = g (Z ω)) :
    ∀ᵐ ω ∂P, Z ω ∈ V → ∫ y, f y ∂ρ.condKernel (Z ω) = g (Z ω) := by
  let C : MeasurableSpace Ω := MeasurableSpace.comap Z inferInstance
  let : MeasurableSpace Ω := mΩ
  have hCA : C ≤ A := hZ.comap_le
  have hCm : C ≤ mΩ := hCA.trans hA
  have hZm : Measurable Z := hZ.mono hA le_rfl
  let D := Z ⁻¹' V
  have hDC : MeasurableSet[C] D := ⟨V, hV, rfl⟩
  have hDA : MeasurableSet[A] D := hCA _ hDC
  have hgc : Measurable[C] (g ∘ Z) := hg.comp (comap_measurable Z)
  have hEq : D.indicator (P[f ∘ Y | A]) =ᵐ[P] D.indicator (g ∘ Z) := by
    filter_upwards [h] with ω hω
    by_cases hd : ω ∈ D
    · simpa only [indicator_of_mem hd, Function.comp_apply] using hω hd
    · simp only [indicator_of_notMem hd]
  have hG : P[D.indicator (g ∘ Z) | C] = D.indicator (g ∘ Z) :=
    condExp_of_stronglyMeasurable hCm (hgc.indicator hDC).stronglyMeasurable (hgi.indicator (hCm _ hDC))
  have hI : D.indicator (P[f ∘ Y | C]) =ᵐ[P] D.indicator (g ∘ Z) := by
    calc
      D.indicator (P[f ∘ Y | C]) =ᵐ[P] P[D.indicator (f ∘ Y) | C] := (condExp_indicator (m := C) hi hDC).symm
      _ =ᵐ[P] P[P[D.indicator (f ∘ Y) | A] | C] := (condExp_condExp_of_le hCA hA).symm
      _ =ᵐ[P] P[D.indicator (P[f ∘ Y | A]) | C] := condExp_congr_ae (condExp_indicator hi hDA)
      _ =ᵐ[P] P[D.indicator (g ∘ Z) | C] := condExp_congr_ae hEq
      _ =ᵐ[P] D.indicator (g ∘ Z) := EventuallyEq.of_eq hG
  have hK := cond_fun hZm hY hlaw hf.stronglyMeasurable hi
  filter_upwards [hI, hK] with ω h1 h2 hω
  have hω' : ω ∈ D := hω
  rw [indicator_of_mem hω', indicator_of_mem hω'] at h1
  exact h2.symm.trans h1

end CriticalFK.P464

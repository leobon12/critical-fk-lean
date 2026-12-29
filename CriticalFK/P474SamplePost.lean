import CriticalFK.P474SampleCount

/-! Remaining domains and inverse clocks at sample-dependent times. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474.RawSamples
open S05
variable {X : Type} [MeasurableSpace X] (P : RawSamples X)

theorem complete_aemeasurable (γ : ℝ) (μ : Measure X) [SFinite μ]
    {T : X → ℝ≥0} (hT : Measurable T) :
    AEMeasurable (fun x => completeAt γ (P.disk x) (P.geo x) (T x)) μ := by
  have h := P106.aemeasurable_sInf μ
    (E := fun x s => (T x : ℝ) < P.clock γ (x, s))
    (measurableSet_lt (hT.coe_nnreal_real.comp measurable_fst) (P.clock_meas γ))
  simpa only [completeAt, P.clock_eq] using h

theorem complete_aemeasurable_of_ae (γ : ℝ) (μ : Measure X) [SFinite μ]
    {T : X → ℝ≥0} (hT : AEMeasurable T μ) :
    AEMeasurable (fun x => completeAt γ (P.disk x) (P.geo x) (T x)) μ := by
  refine (P.complete_aemeasurable γ μ hT.measurable_mk).congr ?_
  filter_upwards [hT.ae_eq_mk] with x hx
  rw [hx]

theorem ma_meas {Z : X → ℂ} (hZ : Measurable Z) :
    Measurable fun x => P114.Ma (P.disk x) (Z x) := by
  have hx : Measurable fun x => (P.disk x).1.2 := P.disk_meas.fst.snd
  have hy : Measurable fun x => (P.disk x).2 := P.disk_meas.snd
  have hm := P101.measurable_mid.comp (hx.prodMk hy)
  exact P110.measurable_mo hx hm hZ

theorem target_meas {T : X → ℝ≥0} (hT : Measurable T) :
    Measurable fun x => win (targetComponent (P.disk x) (P.geo x) (T x)) := by
  let F : X → ℂ → ℂ := fun x z => P114.Ma (P.disk x)
    (QuantumZipper.fwdMapInv (P106.Wr (P.geo x)) (T x) z)
  have hm : Measurable fun x => win (F x '' QuantumZipper.H) := by
    refine P106.measurable_image (f := F) ?_ ?_ ?_
    · intro x
      have hMa : ContinuousOn (P114.Ma (P.disk x)) QuantumZipper.H :=
        fun z hz => (P114.ma_diff (P.marks x) (le_of_lt hz)).continuousAt.continuousWithinAt
      exact hMa.comp (P106.conf (P.geo x) (T x)).1.continuousOn
        (fun z hz => ((P106.conf (P.geo x) (T x)).2.mapsTo hz).1)
    · intro x U hU ho
      change IsOpen (P114.Ma (P.disk x) ∘
        QuantumZipper.fwdMapInv (P106.Wr (P.geo x)) (T x) '' U)
      rw [Set.image_comp]
      apply QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H
        (fun z hz => (P114.ma_diff (P.marks x) (le_of_lt hz)).differentiableWithinAt)
        (P114.ma_bij (P.marks x)).injOn (P106.conf_open _ _ hU ho)
      rintro _ ⟨z, hz, rfl⟩
      exact ((P106.conf _ _).2.mapsTo (hU hz)).1
    · intro z hz
      exact P.ma_meas (P106.minv_meas P.geo_meas hT measurable_const (fun _ => hz))
  convert hm using 2 with x
  congr 1
  rw [P114.target_ma (P.marks x) (P.gen x)]
  change _ = (P114.Ma (P.disk x) ∘
    QuantumZipper.fwdMapInv (P106.Wr (P.geo x)) (T x)) '' QuantumZipper.H
  rw [Set.image_comp, (P106.conf _ _).2.image_eq, P106.DW_eq (P.gen x)]

theorem target_aemeasurable (μ : Measure X) {T : X → ℝ≥0}
    (hT : AEMeasurable T μ) :
    AEMeasurable (fun x => win (targetComponent (P.disk x) (P.geo x) (T x))) μ := by
  refine (P.target_meas hT.measurable_mk).aemeasurable.congr ?_
  filter_upwards [hT.ae_eq_mk] with x hx
  rw [hx]

end CriticalFK.P474.RawSamples

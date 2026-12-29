import CriticalFK.P607Disk
import CriticalFK.P158Law
import CriticalFK.P626Area
import MoT.S27F2A
import MoT.S34J1B
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Area marking preserves bulk goodness. The conclusion is on the marked-disk
field law, so the deterministic chart assertions apply to all selected charts
on one event. No measurability of `CriticalGood` is assumed. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal

namespace CriticalFK.P626
open S49

theorem ae_finite_mark {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {m : X → FiniteMeasure ℂ} (hm : Measurable m) {P : X → Prop}
    (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ q ∂μ.bind (fun x => (m x : Measure ℂ).map (Prod.mk x)), P q.1 := by
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  have mpre : MeasurableSet (Prod.fst ⁻¹' N : Set (X × ℂ)) := measurable_fst mN
  refine measure_mono_null (t := Prod.fst ⁻¹' N) (fun q hq => hN hq) ?_
  rw [Measure.bind_apply mpre (P607.measurable_finite_graph hm).aemeasurable]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
  rw [Measure.map_apply measurable_prodMk_left mpre]
  have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' N) = (∅ : Set ℂ) := by
    ext z
    simp [hx]
  rw [he, measure_empty]

theorem sfinite_finite_mark {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {m : X → FiniteMeasure ℂ} (hm : Measurable m) :
    SFinite (μ.bind fun x => (m x : Measure ℂ).map (Prod.mk x)) := by
  let κ : Kernel X (X × ℂ) := ⟨_, P607.measurable_finite_graph hm⟩
  haveI : IsSFiniteKernel κ := S27F2.isSFiniteKernel_of_finite κ fun x => by
    change (m x : Measure ℂ).map (Prod.mk x) univ ≠ ⊤
    rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ, preimage_univ]
    exact measure_ne_top _ _
  change SFinite (κ ∘ₘ μ)
  infer_instance

theorem markedDisk_sfinite (l : ℝ) : SFinite (markedDisk 2 l) := by
  haveI := P101.disk_prob (γ := 2) (Or.inr rfl) l
  exact sfinite_finite_mark (m := fun d : S04.DiskState => d.2.1) measurable_snd.fst

theorem markedDisk_good {l : ℝ} (hl : 0 < l) :
    ∀ᵐ d ∂markedDisk 2 l, P47.CriticalGood (discOf 2 d) := by
  have hf : ∀ᵐ d ∂markedDisk 2 l, P158.Fine d.1 :=
    ae_finite_mark (m := fun d : S04.DiskState => d.2.1) measurable_snd.fst
      (P158.disk_fine hl)
  filter_upwards [hf, P607.markedDisk_inside hl] with d hd hz
  rw [← P607.centered_discOf 2 d hz, P607.centered_rootMap 2 _ hz]
  exact (P291.ag_chart (P607.conf_rootMap hz) hd.1).1

theorem discLaw_good {l : ℝ} (hl : 0 < l) :
    ∀ᵐ h ∂discLaw 2 l, P47.CriticalGood h := by
  haveI := markedDisk_sfinite l
  haveI : StandardBorelSpace PField := LQGMetric.standardBorelSpace_distOn pWin
  have hm := P607.aemeasurable_discOf hl
  rw [discLaw, Measure.map_congr hm.ae_eq_mk]
  apply S34J1.ae_map' hm.measurable_mk
  filter_upwards [markedDisk_good hl, hm.ae_eq_mk] with d hd he
  rwa [← he]

end CriticalFK.P626

#print axioms CriticalFK.P626.markedDisk_sfinite
#print axioms CriticalFK.P626.discLaw_good

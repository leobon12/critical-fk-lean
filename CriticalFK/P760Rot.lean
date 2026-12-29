import CriticalFK.P601Reroot
import CriticalFK.P601Chart
import CriticalFK.P189Borel
import InteractingSLE.Foundations.Measure.AnalyticUniversal

/-! P760: turning the disk seen from its mark carries area and length along, for all angles at once. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P760
open S04 S49 P88
attribute [local irreducible] chg

/-- An almost sure property of the samples passes to the image law (s-finite, arbitrary predicate). -/
theorem ae_image {Ω C : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace C]
    [StandardBorelSpace C] {μ : Measure Ω} [SFinite μ] {f : Ω → C} (hf : AEMeasurable f μ)
    {p : C → Prop} (h : ∀ᵐ ω ∂μ, p (f ω)) : ∀ᵐ x ∂μ.map f, p x := by
  have h' : ∀ᵐ ω ∂μ, p (hf.mk f ω) := by
    filter_upwards [h, hf.ae_eq_mk] with ω h1 h2
    exact h2 ▸ h1
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h')
  rw [Measure.map_congr hf.ae_eq_mk]
  have hm := hf.measurable_mk
  have hA := InteractingSLE.nullMeasurableSet_image_of_measurable hm mN.compl (μ.map (hf.mk f))
  have ha : ∀ᵐ x ∂μ.map (hf.mk f), x ∈ hf.mk f '' Nᶜ := by
    rw [ae_iff]
    change (μ.map (hf.mk f)) (hf.mk f '' Nᶜ)ᶜ = 0
    rw [Measure.map_apply₀ hm.aemeasurable hA.compl]
    exact measure_mono_null (fun ω hω => by_contra fun hn => hω ⟨ω, hn, rfl⟩) h0
  filter_upwards [ha] with x hx
  obtain ⟨ω, hω, rfl⟩ := hx
  exact by_contra fun hn => hω (hN hn)

/-- Area and length turn with the field. -/
def Turns (h : PField) : Prop := ∀ w : ℂ, ‖w‖ = 1 →
  (circleLen 2 (chg 2 pWin (fun u => w * u) h)).map (fun u => w * u) = circleLen 2 h ∧
  (S41.area 2 (chg 2 pWin (fun u => w * u) h)).map (fun u => w * u) = S41.area 2 h

theorem turn_half (k : HField) {w : ℂ} (hw : ‖w‖ = 1) :
    chg 2 pWin (fun u => w * u) (chg 2 pWin uncayley k) =
      chg 2 pWin uncayley (moved 2 (P625.rotation w hw) k) := by
  unfold moved
  rw [chg_comp 2 P607.conf_uncayley_p (P603.conf_rot hw),
    chg_comp 2 (conf_act _) P607.conf_uncayley_p]
  apply S03S2.chg_congr'
  intro z hz
  change uncayley (w * z) = uncayley (autMap (P625.rotation w hw) (S04.cayley (uncayley z)))
  rw [cayley_uncayley (ne_one_of (mem_disk.1 (P603.p_le_d hz))), P625.rotation_map]

theorem turns_half {k : HField} (H : P470.Fine k) (HL : P468.CriticalBoundaryFull2 k) :
    Turns (chg 2 pWin uncayley k) := by
  intro w hw
  have hg : (fun u : ℂ => w * u) = autMap (P625.rotation w hw) :=
    (funext (P625.rotation_map w hw)).symm
  rw [turn_half k hw, hg]
  constructor
  · rw [P601.critical_circle_half (P468.critical_boundary_full_moved HL _),
      P468.critical_LM_cov HL, P601.critical_circle_half HL]
  · simp only [S41.area, ite_true]
    rw [P601.critical_punctured_half (H.moved _), P470.AM_cov H, P601.critical_punctured_half H]

local instance : StandardBorelSpace S04.StripField := LQGMetric.standardBorelSpace_distOn _
local instance : StandardBorelSpace PField := LQGMetric.standardBorelSpace_distOn _
local instance : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard

theorem disc_turns {l : ℝ} (hl : 0 < l) : ∀ᵐ h ∂discLaw 2 l, Turns h := by
  haveI := P625.marked_sfinite l
  refine ae_image (P601.chart_critical hl).1 ?_
  filter_upwards [P601.marked_lift (P601.critical_ready hl), P607.markedDisk_inside hl] with d hd hz
  rw [P625.discOf_halfDisk d hz]
  exact turns_half (hd.2.1.moved _) (P468.critical_boundary_full_moved hd.2.2 _)

/-- Integrals over the marked disk are integrals over the disk weighted by its area. -/
theorem marked_forget {l : ℝ} {F : DiskState → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ d, F d.1 ∂markedDisk 2 l =
      ∫⁻ d, F d ∂(diskLaw 2 l).withDensity (fun d => ENNReal.ofReal (S08.diskArea d)) := by
  have hm : Measurable fun d : DiskState × ℂ => F d.1 := hF.comp measurable_fst
  have ha : Measurable fun d : DiskState => ENNReal.ofReal (S08.diskArea d) :=
    ((P91.measurable_mass.comp measurable_snd.fst).ennreal_toReal).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ ha hF, markedDisk, Measure.lintegral_bind
    (P607.measurable_finite_graph (m := fun d : DiskState => d.2.1)
      measurable_snd.fst).aemeasurable hm.aemeasurable]
  refine lintegral_congr fun d => ?_
  rw [lintegral_map hm measurable_prodMk_left]
  change (∫⁻ _ : ℂ, F d ∂(d.2.1 : Measure ℂ)) = ENNReal.ofReal ((d.2.1 : Measure ℂ).real univ) * F d
  rw [lintegral_const, mul_comm, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end CriticalFK.P760

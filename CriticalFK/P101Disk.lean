import CriticalFK.P101DiskLaw
import CriticalFK.P101Chart
import CriticalFK.P101Select
import MoT.S05M6

/-! P101: **`S05.DiskKernelRegularity`** from `S04.L4_4_limit` (only the clause: at the critical value the boundary measure
of almost every disk is a length measure of the circle, without atoms). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P101
open CriticalFK.S04

section Aux
variable {γ : ℝ} {P : Measure S05.AuxiliaryD} [SFinite P]

/-- The two ends of the auxiliary chart are different points of the circle. -/
def Ends (p : S05.AuxiliaryD) : Prop := p.1.1.2 ∈ boundaryCircle ∧ p.2 ∈ boundaryCircle ∧ p.1.1.2 ≠ p.2

omit [SFinite P] in
theorem aemeasurable_raw (H : ∀ᵐ p ∂P, Ends p) : AEMeasurable (S05.auxiliaryRawField γ) P := by
  have h1 : Measurable fun p : S05.AuxiliaryD => S05.unitField γ p.1.1.1 :=
    (measurable_chg γ conf_strip).comp measurable_fst.fst.fst.fst
  have h2 : AEMeasurable (fun p : S05.AuxiliaryD => chg γ quantumStrip
      (fun z => P110.Mo p.1.1.2 (mid p.1.1.2 p.2) (Complex.exp z)) (S05.unitField γ p.1.1.1)) P := by
    refine S05M6.aemeasurable_chg γ h1.aemeasurable (H.mono fun p hp => ?_) fun z _ => ?_
    · exact conf_moStrip hp.1 (mid_norm _ _) (mid_im hp.1 hp.2.1 hp.2.2)
    · exact (measurable_mo.comp ((measurable_fst.fst.snd.prodMk
        (measurable_mid.comp (measurable_fst.fst.snd.prodMk measurable_snd))).prodMk measurable_const)).aemeasurable
  refine h2.congr (H.mono fun p hp => ?_)
  exact (S03S2.chg_congr' γ (strip_eq (d := (p.1.1, p.2)) hp.1 hp.2.1 hp.2.2) _).symm

theorem aemeasurable_center (H : ∀ᵐ p ∂P, Ends p) :
    AEMeasurable (fun p => S05.fieldGauge (S05.auxiliaryRawField γ p)) P :=
  (aemeasurable_gauge _).comp_aemeasurable (aemeasurable_raw H)

/-- The prime end of the target in the auxiliary chart. -/
theorem aemeasurable_prime (H : ∀ᵐ p ∂P, Ends p) :
    AEMeasurable (fun p => S05.primePreimage (S05.auxiliaryClosedMap γ p) p.1.2) P := by
  have hg := aemeasurable_center (γ := γ) H
  set g := hg.mk _ with hgdef
  have mg : Measurable g := hg.measurable_mk
  have mc : Measurable (circleFrom 1) := (P91.continuous_circleFrom 1).measurable
  have mV : Measurable fun q : S05.AuxiliaryD × ℝ => circleValue q.1.1.1.2 q.1.2 (g q.1) (circleFrom 1 q.2) :=
    measurable_circleValue.comp (((measurable_fst.fst.fst.snd.prodMk measurable_fst.snd).prodMk
      (mg.comp measurable_fst)).prodMk (mc.comp measurable_snd))
  have hE : MeasurableSet {q : S05.AuxiliaryD × ℝ | q.2 ∈ Icc (0 : ℝ) 1 ∧
      circleValue q.1.1.1.2 q.1.2 (g q.1) (circleFrom 1 q.2) = q.1.1.2} :=
    (measurable_snd measurableSet_Icc).inter (measurableSet_eq_fun mV measurable_fst.fst.snd)
  have h := mc.comp_aemeasurable (aemeasurable_sInf_section (ν := P) hE)
  refine h.congr ?_
  filter_upwards [H, hg.ae_eq_mk] with p hp hgp
  show circleFrom 1 (sInf {a : ℝ | a ∈ Icc (0 : ℝ) 1 ∧ circleValue p.1.1.2 p.2 (g p) (circleFrom 1 a) = p.1.2}) =
    circleFrom 1 (sInf {a : ℝ | a ∈ Icc (0 : ℝ) 1 ∧ S05.auxiliaryClosedMap γ p (circleFrom 1 a) = p.1.2})
  congr 2
  ext a
  have hc : circleFrom 1 a ∈ boundaryCircle := P91.circleFrom_mem (by simp [boundaryCircle]) a
  show _ ∧ _ ↔ _ ∧ _
  rw [closedMap_eq γ hp.1 hp.2.1 hp.2.2 hc, hgp]

theorem aemeasurable_closedState (H : ∀ᵐ p ∂P, Ends p) : AEMeasurable (S05.auxiliaryClosedState γ) P := by
  have h1 : AEMeasurable (fun p => chg γ quantumStrip (fun z => z + S05.fieldGauge (S05.auxiliaryRawField γ p))
      (S05.auxiliaryRawField γ p)) P := by
    refine S05M6.aemeasurable_chg γ (aemeasurable_raw H) (ae_of_all _ fun p => S06P9.conf_add _) fun z _ => ?_
    exact (Complex.measurable_ofReal.comp_aemeasurable (aemeasurable_center H)).const_add z
  exact ((((measurable_diskState γ).comp_aemeasurable h1).prodMk aemeasurable_const).prodMk
    (aemeasurable_prime H)).prodMk aemeasurable_const

end Aux

/-- **Kernel regularity**, from the limiting-law packet of L4.4. -/
theorem DiskKernelRegularity_of (h : CriticalFK.S04.L4_4_limit) : CriticalFK.S05.DiskKernelRegularity := by
  intro γ hγ
  have hγ' : S04.Subcritical γ ∨ γ = 2 := hγ.imp_left sub_iff.1
  refine ⟨measurable_K hγ', measurable_J hγ', fun l hl => K_prob h hγ' hl, fun z hz => ?_⟩
  have hs : 0 < S05.total z := add_pos hz.1 hz.2
  have hJ := J_prob h hγ' hs (z.1 / S05.total z)
  refine ⟨hJ, ?_⟩
  have hf : IsFiniteMeasure (auxiliaryMarkLaw γ (S05.total z) (z.1 / S05.total z)) := by
    refine ⟨lt_of_le_of_lt ?_ ENNReal.one_lt_top⟩
    refine (P91.graph_apply (P91.lenOf (fun p : RootedState × ℂ => p.1.1) measurable_fst.fst) MeasurableSet.univ).trans_le ?_
    refine (lintegral_mono fun a => (measure_mono (subset_univ _)).trans (P91.lengthProbability_le _)).trans ?_
    simp
  exact aemeasurable_closedState (aux_good h hγ' hs _)

/-- The same from the whole of L4.4, the hypothesis named in the map. -/
theorem DiskKernelRegularity_of_L4_4 (h : CriticalFK.S04.L4_4) : CriticalFK.S05.DiskKernelRegularity :=
  DiskKernelRegularity_of h.2.2

end CriticalFK.P101

import CriticalFK.P155Swap
import CriticalFK.P155Rough
import CriticalFK.P149BoundaryLaw
import CriticalFK.P99Limit
import CriticalFK.P131Data
import Mathlib.Probability.Kernel.Representation

/-! P155, part 14: the rooted critical disk as a function of the noise and one uniform number; how it depends on the lateral
field in a small ball; an independence lemma for products. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03S2
open scoped NNReal ENNReal Real unitInterval
namespace CriticalFK.P155
open CriticalFK.S04 CriticalFK.S05

/-- The disk of length `s` of a sample. -/
def stOf (s : ℝ) (ω : StripNoise) : DiskState := diskState 2 (S04.diskField 2 s ω)

theorem data2 {s : ℝ} (hs : 0 < s) : P131.Data 2 s :=
  P131.data_of P149.disk_joint (P99.L4_4_limit_of P149.local_chaos P149.untilted_limit P149.vanishing_tilt) (Or.inr rfl) hs

theorem meas_stOf {s : ℝ} (hs : 0 < s) : Measurable (stOf s) := (data2 hs).meas

theorem meas_field {s : ℝ} (hs : 0 < s) : Measurable (S04.diskField 2 s) := (data2 hs).field

theorem loc_field {s : ℝ} (hs : 0 < s) : LocGFF quantumStrip (stripNoiseLaw.map (S04.diskField 2 s)) := by
  have := (data2 hs).stripLoc
  rwa [P131.fieldLaw, shapeLaw, ite_eq_left rfl] at this

/-- **The root mark is a function of the boundary measure and one uniform number.** -/
theorem root_rep {s : ℝ} (hs : 0 < s) : ∃ lab : FiniteMeasure ℂ → I → ℂ, Measurable (Function.uncurry lab) ∧
    (stripNoiseLaw.prod (volume : Measure I)).map (fun p => (stOf s p.1, lab (stOf s p.1).2.2 p.2)) = S05.K 2 s := by
  classical
  have mA : MeasurableSet {ν : FiniteMeasure ℂ | P91.lenKer ν univ = 1} :=
    (Kernel.measurable_coe P91.lenKer MeasurableSet.univ) (measurableSet_singleton 1)
  let κ : Kernel (FiniteMeasure ℂ) ℂ := Kernel.piecewise mA P91.lenKer (Kernel.const _ (Measure.dirac 0))
  have hκ : IsMarkovKernel κ := ⟨fun ν => by
    constructor
    show Kernel.piecewise mA P91.lenKer (Kernel.const _ (Measure.dirac 0)) ν univ = 1
    rw [Kernel.piecewise_apply]
    split_ifs with h
    · exact h
    · simp⟩
  obtain ⟨lab, mlab, hlab⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
  refine ⟨lab, mlab, ?_⟩
  have hd := (data2 hs)
  have hg : ∀ᵐ d ∂diskLaw 2 s, (lengthProbability d.2.2).map (fun x => (d, x)) = (volume : Measure I).map fun u => (d, lab d.2.2 u) := by
    filter_upwards [hd.circle] with d h
    have h1 : P91.lenKer d.2.2 univ = 1 := (P91.lengthProbability_prob hs h).measure_univ
    have h2 : κ d.2.2 = lengthProbability d.2.2 := by
      show Kernel.piecewise mA P91.lenKer (Kernel.const _ (Measure.dirac 0)) d.2.2 = _
      rw [Kernel.piecewise_apply, ite_eq_left (show d.2.2 ∈ {ν : FiniteMeasure ℂ | P91.lenKer ν univ = 1} from h1)]; rfl
    rw [← h2, ← hlab]; exact Measure.map_map measurable_prodMk_left (mlab.comp measurable_prodMk_left)
  have hprob : IsProbabilityMeasure (diskLaw 2 s) := hd.prob
  have e1 : diskLaw 2 s = stripNoiseLaw.map (stOf s) := by unfold diskLaw shapeLaw; rw [ite_eq_left rfl]; rfl
  have mm : Measurable fun p : DiskState × I => (p.1, lab p.1.2.2 p.2) :=
    measurable_fst.prodMk (mlab.comp (measurable_fst.snd.snd.prodMk measurable_snd))
  have e2 : S05.K 2 s = ((diskLaw 2 s).prod (volume : Measure I)).map fun p => (p.1, lab p.1.2.2 p.2) := by
    show (diskLaw 2 s).bind _ = _
    rw [P91.bind_congr hg]
    ext B hB
    rw [Measure.map_apply mm hB, Measure.prod_apply (mm hB), Measure.bind_apply hB]
    · refine lintegral_congr fun d => ?_
      exact Measure.map_apply (f := fun u : I => (d, lab d.2.2 u)) (mm.comp measurable_prodMk_left) hB
    · refine (Measure.measurable_of_measurable_coe _ fun C hC => ?_).aemeasurable
      have : (fun d : DiskState => ((volume : Measure I).map fun u => (d, lab d.2.2 u)) C) =
          fun d => (volume : Measure I) (Prod.mk d ⁻¹' ((fun p : DiskState × I => (p.1, lab p.1.2.2 p.2)) ⁻¹' C)) :=
        funext fun d => Measure.map_apply (f := fun u : I => (d, lab d.2.2 u)) (mm.comp measurable_prodMk_left) hC
      rw [this]; exact measurable_measure_prodMk_left (mm hC)
  rw [e2, e1]
  have e3 : (stripNoiseLaw.map (stOf s)).prod (volume : Measure I) = (stripNoiseLaw.prod (volume : Measure I)).map (Prod.map (stOf s) id) := by
    have := Measure.map_prod_map stripNoiseLaw (volume : Measure I) (meas_stOf hs) measurable_id
    rwa [Measure.map_id] at this
  rw [e3, Measure.map_map mm ((meas_stOf hs).prodMap measurable_id)]; rfl

/-- **Locality of the disk in the lateral field.** -/
theorem swap_noise {Kh : Set ℂ} (hK : IsCompact Kh) (hKs : Kh ⊆ points quantumStrip) {s : ℝ} {ω ω' : StripNoise} (h1 : ω.1 = ω'.1)
    (h2 : Off Kh (latS ω.2) (latS ω'.2)) : SwapS (compactify '' Kh) (stOf s ω) (stOf s ω') := by
  have a1 : Off Kh (stripShape 2 ω) (stripShape 2 ω') := fun φ hφ => by
    show latS ω.2 φ + regular quantumStrip (fun z => hat 2 (S04.drift 2) ω.1 z.re) φ = latS ω'.2 φ + regular quantumStrip (fun z => hat 2 (S04.drift 2) ω'.1 z.re) φ
    rw [h2 φ hφ, h1]
  have a2 : shapePerimeter 2 ω = shapePerimeter 2 ω' := by unfold shapePerimeter; rw [strip_eq hK hKs a1]
  have a3 : Off Kh (S04.diskField 2 s ω) (S04.diskField 2 s ω') := fun φ hφ => by
    unfold S04.diskField
    rw [a2, S03F1.shift_eval, S03F1.shift_eval, a1 φ hφ]
  refine ⟨?_, ?_⟩
  · show finiteVersion ((stripLength 2 _).map compactify) = finiteVersion ((stripLength 2 _).map compactify)
    rw [length_eq' hK hKs a3]
  · refine (Off.chg 2 P104.conf_strip a3).mono fun z hz hz' => ⟨_, hz', P104.comp_log hz⟩

/-- Independence in one factor gives independence in the product, together with the other factor. -/
theorem ind_prod {A B S T : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace S] [MeasurableSpace T] {μ : Measure A}
    {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : B → S} {Y : B → T} (mX : Measurable X) (mY : Measurable Y)
    (h : IndepFun X Y ν) : IndepFun (fun p : A × B => (p.1, X p.2)) (fun p => Y p.2) (μ.prod ν) := by
  have mf : Measurable fun p : A × B => (p.1, X p.2) := measurable_fst.prodMk (mX.comp measurable_snd)
  have mg : Measurable fun p : A × B => Y p.2 := mY.comp measurable_snd
  refine (indepFun_iff_map_prod_eq_prod_map_map mf.aemeasurable mg.aemeasurable).2 ?_
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map mX.aemeasurable mY.aemeasurable).1 h
  have pX : IsProbabilityMeasure (ν.map X) := (Measure.isProbabilityMeasure_map_iff mX.aemeasurable).2 inferInstance
  have pY : IsProbabilityMeasure (ν.map Y) := (Measure.isProbabilityMeasure_map_iff mY.aemeasurable).2 inferInstance
  have e1 : (μ.prod ν).map (fun p => Y p.2) = ν.map Y := by
    have : (fun p : A × B => Y p.2) = Y ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map mY measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have e2 : (μ.prod ν).map (fun p : A × B => (p.1, X p.2)) = μ.prod (ν.map X) := by
    have := Measure.map_prod_map μ ν measurable_id mX
    rw [Measure.map_id] at this; exact this.symm
  have e3 : (μ.prod ν).map (fun p : A × B => (p.1, (X p.2, Y p.2))) = μ.prod (ν.map fun b => (X b, Y b)) := by
    have := Measure.map_prod_map μ ν measurable_id (mX.prodMk mY)
    rw [Measure.map_id] at this; exact this.symm
  have e4 : (fun p : A × B => ((p.1, X p.2), Y p.2)) = MeasurableEquiv.prodAssoc.symm ∘ fun p : A × B => (p.1, (X p.2, Y p.2)) := rfl
  have m3 : Measurable fun p : A × B => (p.1, (X p.2, Y p.2)) := measurable_fst.prodMk ((mX.prodMk mY).comp measurable_snd)
  rw [e1, e2, e4, ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable m3, e3, h1,
    ← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable MeasurableEquiv.prodAssoc.measurable,
    MeasurableEquiv.symm_comp_self, Measure.map_id]

end CriticalFK.P155

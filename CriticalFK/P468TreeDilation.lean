import CriticalFK.P468TreeProperty
import IGBlueprint.Lib.N5_3GraphDilation
import IGBlueprint.Lib.ExtWangWuLevelEqui

/-! The chart scale may be a measurable function of the earlier cuts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 P25.Tr IGBlueprint.Lib
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

theorem paired_dil_graph {l r : ℝ} (hl : -2 < l) (hr : -2 < r) (a : ℝ) :
    ∀ᵐ p ∂paired 4 (Word.adjacent l r),
      graphPath 4 (Word.adjacent l r) (dilField (Real.exp_pos a) p.2) =
        p.1.map (dilation (Real.exp a)) := by
  have hw := N7_1.legal_adj hl hr
  have h1 := N5_3.graphPath_dilation ord4.1 hw.1 (Real.exp_pos a)
  have he : N61_1.wdil (Real.exp a) (Word.adjacent l r) = Word.adjacent l r := by
    simp [N61_1.wdil, Word.adjacent]
  rw [he, ← N4_1.paired_snd' ord4.1 hw.1] at h1
  have h2 := (N15_6.fieldGraph_graphPath ord4.1 hw.1).2
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h1, h2] with p h1 h2
  rw [h2] at h1
  exact h1

def ScaledGraph (l r : ℝ) (a : Om → ℝ) (p : Om × (Curve × HField)) : Prop :=
  graphPath 4 (Word.adjacent l r) (dilField (Real.exp_pos (a p.1)) p.2.2) =
    p.2.1.map (dilation (Real.exp (a p.1)))

theorem measurableSet_scaledGraph {l r : ℝ} (hl : -2 < l) (hr : -2 < r)
    {a : Om → ℝ} (ha : Measurable a) : MeasurableSet {p | ScaledGraph l r a p} := by
  have hg := (N15_6.fieldGraph_graphPath ord4.1 (N7_1.legal_adj hl hr).1).1
  have hf : Measurable fun p : Om × (Curve × HField) =>
      dilField (Real.exp_pos (a p.1)) p.2.2 := ExtWangWuLevel.measurable_dilField_exp.comp
    ((ha.comp measurable_fst).prodMk measurable_snd.snd)
  have hc : Measurable fun p : Om × (Curve × HField) =>
      p.2.1.map (dilation (Real.exp (a p.1))) := by
    simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using ExtWangWuLevel.measurable_map_dilation_exp.comp
      ((ha.comp measurable_fst).neg.prodMk measurable_snd.fst)
  exact measurableSet_eq_fun (hg.comp hf) hc

theorem complete_node_dil_graph {T : Tr} {B : ℝ} (h : T.Ok B) (A : Set Nd) (ν : Nd)
    (hA : {κ | κ.length ≤ ν.length} ⊆ A)
    (hfull : ∀ᵐ ω ∂T.P, volume (H \ T.rg A ω) = 0)
    {x : ℝ × ℝ} {s σ : ℝ} (hf : Fits x s σ) (hS : T.S ν = std x s σ)
    (K : Kernel Om HField) [IsMarkovKernel K]
    (hK : ∀ ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
      Complex.exp (∑' μ, T.term Φ A ω μ))
    {a : Om → ℝ} (ha : Measurable a)
    (hu : ∀ ω c, a (Function.update ω ν c) = a ω)
    (hr : ∀ ω, a (cutRecord ν.length ω) = a ω) :
    ∀ᵐ q ∂T.P ⊗ₘ K, q.1 ∈ T.ex ν →
      graphPath 4 (Word.adjacent (wl x s σ) (wr x s σ))
        (dilField (Real.exp_pos (a q.1)) (unstdField s σ (nodeField T ν q.1 q.2))) =
        (q.1 ν).map (dilation (Real.exp (a q.1))) := by
  exact complete_node_property h A ν hA hfull hf hS K hK
    (ScaledGraph (wl x s σ) (wr x s σ) a) (measurableSet_scaledGraph hf.wl hf.wr ha)
    (fun ω c p => by simp only [ScaledGraph, hu])
    (fun ω p => by simp only [ScaledGraph, hr])
    (fun ω => paired_dil_graph hf.wl hf.wr (a ω))

end CriticalFK.P468

#print axioms CriticalFK.P468.complete_node_dil_graph

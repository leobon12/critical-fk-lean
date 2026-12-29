import CriticalFK.P468PlanCore

/-! The graph lines of the cutting tree are a Borel condition on all three samples. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped Classical ENNReal NNReal
namespace CriticalFK.P729
open S44 P25 P468 IGBlueprint.Lib
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

/-- One node: scale, field and curve vary together. -/
theorem measurable_scaled {X : Type*} [MeasurableSpace X] {l r : ℝ} (hl : -2 < l) (hr : -2 < r)
    {a : X → ℝ} {u : X → HField} {γ : X → Curve} (ha : Measurable a) (hu : Measurable u)
    (hγ : Measurable γ) :
    MeasurableSet {p | graphPath 4 (Word.adjacent l r) (dilField (Real.exp_pos (a p)) (u p)) =
      (γ p).map (dilation (Real.exp (a p)))} := by
  have hg := (N15_6.fieldGraph_graphPath ord4.1 (N7_1.legal_adj hl hr).1).1
  have h1 : Measurable fun p => dilField (Real.exp_pos (a p)) (u p) :=
    ExtWangWuLevel.measurable_dilField_exp.comp (ha.prodMk hu)
  have h2 : Measurable fun p => (γ p).map (dilation (Real.exp (a p))) := by
    simpa only [Function.comp_def, Pi.neg_apply, neg_neg] using
      ExtWangWuLevel.measurable_map_dilation_exp.comp (ha.neg.prodMk hγ)
  exact measurableSet_eq_fun (hg.comp h1) h2

/-- Coordinates of a triple, for an opaque function (so that nothing is unfolded). -/
theorem swap_read {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] (f : X → Y → W) (hf : Measurable fun q : X × Y => f q.1 q.2) :
    Measurable fun p : Y × (X × Z) => f p.2.1 p.1 :=
  hf.comp (measurable_snd.fst.prodMk measurable_fst)

theorem snd_read {X Y Z W : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] (f : X → Y → W) (hf : Measurable fun q : X × Y => f q.1 q.2) :
    Measurable fun p : Z × (X × Y) => f p.2.1 p.2.2 :=
  hf.comp measurable_snd

theorem measurable_node {T : Tr} {B : ℝ} (hT : T.Ok B) (ν : Nd) (s σ : ℝ) {l r : ℝ}
    (hl : -2 < l) (hr : -2 < r) :
    MeasurableSet {p : HField × (Om × HField) | p.2.1 ∈ T.ex ν →
      graphPath 4 (Word.adjacent l r) (dilField (Real.exp_pos (nodeLogScale T ν p.1 p.2.1))
        (unstdField s σ (nodeField T ν p.2.1 p.2.2))) =
      (p.2.1 ν).map (dilation (Real.exp (nodeLogScale T ν p.1 p.2.1)))} := by
  have ha : Measurable fun p : HField × (Om × HField) => nodeLogScale T ν p.1 p.2.1 :=
    swap_read (fun ω φ => nodeLogScale T ν φ ω) (measurable_nodeLogScale hT ν)
  have hn : Measurable fun p : HField × (Om × HField) =>
      unstdField s σ (nodeField T ν p.2.1 p.2.2) :=
    snd_read (fun ω ψ => unstdField s σ (nodeField T ν ω ψ))
      ((measurable_unstdField s σ).comp (measurable_nodeField hT ν))
  have hc : Measurable fun p : HField × (Om × HField) => p.2.1 ν :=
    (measurable_pi_apply ν).comp measurable_snd.fst
  have he : MeasurableSet {p : HField × (Om × HField) | p.2.1 ∈ T.ex ν} :=
    measurable_snd.fst (hT.mex ν)
  exact he.imp (measurable_scaled hl hr ha hn hc)

/-- The graph lines are a Borel condition on (quantum field, tree, auxiliary field). -/
theorem measurable_lines :
    MeasurableSet {p : HField × (Om × HField) | TreeLines p.1 p.2.2 p.2.1} := by
  refine MeasurableSet.congr (s := ⋂ (s : Side) (σ : List ℕ) (_ : σ ≠ []), _)
    (MeasurableSet.iInter fun s => MeasurableSet.iInter fun σ => MeasurableSet.iInter fun _ =>
      measurable_node cuttingTree_ok (beadAddress s σ) (s.sign * lm4)
        (beadOrientation (decide (Even σ.length)))
        (beadSplit_fits s (decide (Even σ.length))).wl (beadSplit_fits s (decide (Even σ.length))).wr) ?_
  ext p
  simp only [mem_iInter]
  exact Iff.rfl

end CriticalFK.P729
#print axioms CriticalFK.P729.measurable_lines

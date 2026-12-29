import CriticalFK.P468TreeStandard

/-! The curves of the completed tree are the level lines of the local field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 P25.Tr IGBlueprint.Lib

def NodeGraph (T : Tr) (ν : Nd) (x : ℝ × ℝ) (s σ : ℝ) (q : Om × HField) : Prop :=
  q.1 ∈ T.ex ν → graphPath 4 (Word.adjacent (wl x s σ) (wr x s σ))
    (unstdField s σ (nodeField T ν q.1 q.2)) = q.1 ν

theorem measurableSet_nodeGraph {T : Tr} {B : ℝ} (h : T.Ok B) (ν : Nd)
    {x : ℝ × ℝ} {s σ : ℝ} (hf : Fits x s σ) :
    MeasurableSet {q | NodeGraph T ν x s σ q} := by
  have hm := (N15_6.fieldGraph_graphPath ord4.1 (N7_1.legal_adj hf.wl hf.wr).1).1
  have hg := measurableSet_eq_fun (hm.comp ((measurable_unstdField s σ).comp
    (measurable_nodeField h ν))) ((measurable_pi_apply ν).comp measurable_fst)
  have he : {q | NodeGraph T ν x s σ q} = (Prod.fst ⁻¹' T.ex ν)ᶜ ∪
      {q : Om × HField | graphPath 4 (Word.adjacent (wl x s σ) (wr x s σ))
        (unstdField s σ (nodeField T ν q.1 q.2)) = q.1 ν} := by
    ext q
    simp only [NodeGraph, mem_union, mem_compl_iff, mem_preimage, mem_setOf_eq,
      imp_iff_not_or]
  rw [he]
  exact (measurable_fst (h.mex ν)).compl.union hg

/-- Identification of one curve under the finite-depth Gaussian kernel. -/
theorem finite_node_graph {T : Tr} {B : ℝ} (h : T.Ok B) (ν : Nd)
    {x : ℝ × ℝ} {s σ : ℝ} (hf : Fits x s σ) (hS : T.S ν = std x s σ)
    (K : Kernel Om HField) [IsMarkovKernel K]
    (hK : ∀ ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
      Complex.exp (∑' μ, T.term Φ {κ | κ.length ≤ ν.length} ω μ)) :
    ∀ᵐ q ∂T.P ⊗ₘ K, NodeGraph T ν x s σ q := by
  have hP := h.prob
  have hpr := fun μ => (h μ).prob
  have hc := std_conditional_graph hf
  rw [← hS] at hc
  have ha := (measurePreserving_eval_infinitePi (fun μ => (T.S μ).law) ν).quasiMeasurePreserving.ae hc
  apply (Measure.ae_compProd_iff (measurableSet_nodeGraph h ν hf)).2
  filter_upwards [h.ae_val, ha] with ω hv hc
  by_cases hν : ω ∈ T.ex ν
  · have hm : Measurable (nodeField T ν ω) :=
      (measurable_nodeField h ν).comp measurable_prodMk_left
    have hp : IsProbabilityMeasure ((K ω).map (nodeField T ν ω)) := inferInstance
    have hg := hc ((K ω).map (nodeField T ν ω)) hp
      (fun Φ => nodeField_char h hν (hv ν) K hK Φ)
    filter_upwards [ae_of_ae_map hm.aemeasurable hg] with u hu _ using hu
  · exact ae_of_all _ fun _ hν' => absurd hν' hν

theorem cutRecord_node {T : Tr} {ν : Nd} {d : ℕ} (hd : ν.length ≤ d) (ω : Om) :
    T.ch ν (cutRecord d ω) = T.ch ν ω ∧ (cutRecord d ω ∈ T.ex ν ↔ ω ∈ T.ex ν) := by
  apply Tr.agree
  intro μ hμ
  exact ite_eq_left ((Nat.le_of_lt hμ).trans hd)

theorem nodeGraph_record (T : Tr) (ν : Nd) (x : ℝ × ℝ) (s σ : ℝ) {d : ℕ}
    (hd : ν.length ≤ d) (q : Om × HField) :
    NodeGraph T ν x s σ (cutRecord d q.1, q.2) ↔ NodeGraph T ν x s σ q := by
  unfold NodeGraph nodeField
  dsimp only [Prod.fst, Prod.snd]
  rw [(cutRecord_node hd q.1).1, (cutRecord_node hd q.1).2]
  rw [show cutRecord d q.1 ν = q.1 ν from ite_eq_left hd]

/-- A completed tree has the same local line at each node whose ancestors
are retained in the finite prefix. -/
theorem complete_node_graph {T : Tr} {B : ℝ} (h : T.Ok B) (A : Set Nd) (ν : Nd)
    (hA : {κ | κ.length ≤ ν.length} ⊆ A)
    (hfull : ∀ᵐ ω ∂T.P, volume (H \ T.rg A ω) = 0)
    {x : ℝ × ℝ} {s σ : ℝ} (hf : Fits x s σ) (hS : T.S ν = std x s σ)
    (K : Kernel Om HField) [IsMarkovKernel K]
    (hK : ∀ ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
      Complex.exp (∑' μ, T.term Φ A ω μ)) :
    ∀ᵐ q ∂T.P ⊗ₘ K, NodeGraph T ν x s σ q := by
  have hP := h.prob
  obtain ⟨L, hL, hLc⟩ := cut_kernel h {κ | κ.length ≤ ν.length}
  letI := hL
  have he := kernel_record_eq h A ν.length hfull K L hK (by
    rw [inter_eq_right.mpr hA]
    exact hLc)
  have hg := finite_node_graph h ν hf hS L hLc
  have hm : Measurable fun q : Om × HField => (cutRecord ν.length q.1, q.2) :=
    ((measurable_cutRecord _).comp measurable_fst).prodMk measurable_snd
  have hg' : ∀ᵐ q ∂(T.P ⊗ₘ L).map (fun q => (cutRecord ν.length q.1, q.2)),
      NodeGraph T ν x s σ q := by
    apply (ae_map_iff hm.aemeasurable (measurableSet_nodeGraph h ν hf)).2
    exact hg.mono fun q hq => (nodeGraph_record T ν x s σ le_rfl q).2 hq
  rw [← he] at hg'
  exact (ae_of_ae_map hm.aemeasurable hg').mono fun q hq =>
    (nodeGraph_record T ν x s σ le_rfl q).1 hq

end CriticalFK.P468

#print axioms CriticalFK.P468.complete_node_graph

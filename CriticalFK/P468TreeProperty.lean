import CriticalFK.P468TreeConditional

/-! Local pair properties persist when the tree is completed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 P25.Tr

def NodeProperty (T : Tr) (ν : Nd) (s σ : ℝ)
    (R : Om × (Curve × HField) → Prop) (q : Om × HField) : Prop :=
  q.1 ∈ T.ex ν → R (q.1, (q.1 ν, unstdField s σ (nodeField T ν q.1 q.2)))

theorem measurableSet_nodeProperty {T : Tr} {B : ℝ} (h : T.Ok B) (ν : Nd) (s σ : ℝ)
    {R : Om × (Curve × HField) → Prop} (hR : MeasurableSet {p | R p}) :
    MeasurableSet {q | NodeProperty T ν s σ R q} := by
  have hm : Measurable fun q : Om × HField =>
      (q.1, (q.1 ν, unstdField s σ (nodeField T ν q.1 q.2))) :=
    measurable_fst.prodMk (((measurable_pi_apply ν).comp measurable_fst).prodMk
      ((measurable_unstdField s σ).comp (measurable_nodeField h ν)))
  have he : {q | NodeProperty T ν s σ R q} = (Prod.fst ⁻¹' T.ex ν)ᶜ ∪
      {q : Om × HField | R (q.1, (q.1 ν, unstdField s σ (nodeField T ν q.1 q.2)))} := by
    ext q
    simp only [NodeProperty, mem_union, mem_compl_iff, mem_preimage, mem_ofPred_eq, imp_iff_not_or]
  rw [he]
  exact (measurable_fst (h.mex ν)).compl.union (hm hR)

theorem nodeProperty_record (T : Tr) (ν : Nd) (s σ : ℝ)
    {R : Om × (Curve × HField) → Prop} {d : ℕ} (hd : ν.length ≤ d)
    (hr : ∀ ω p, R (cutRecord d ω, p) ↔ R (ω, p)) (q : Om × HField) :
    NodeProperty T ν s σ R (cutRecord d q.1, q.2) ↔ NodeProperty T ν s σ R q := by
  unfold NodeProperty nodeField
  dsimp only [Prod.fst, Prod.snd]
  rw [(cutRecord_node hd q.1).1, (cutRecord_node hd q.1).2,
    show cutRecord d q.1 ν = q.1 ν from ite_eq_left hd, hr]

theorem complete_node_property {T : Tr} {B : ℝ} (h : T.Ok B) (A : Set Nd) (ν : Nd)
    (hA : {κ | κ.length ≤ ν.length} ⊆ A)
    (hfull : ∀ᵐ ω ∂T.P, volume (H \ T.rg A ω) = 0)
    {x : ℝ × ℝ} {s σ : ℝ} (hf : Fits x s σ) (hS : T.S ν = std x s σ)
    (K : Kernel Om HField) [IsMarkovKernel K]
    (hK : ∀ ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
      Complex.exp (∑' μ, T.term Φ A ω μ))
    (R : Om × (Curve × HField) → Prop) (hR : MeasurableSet {p | R p})
    (hu : ∀ ω c p, R (Function.update ω ν c, p) ↔ R (ω, p))
    (hr : ∀ ω p, R (cutRecord ν.length ω, p) ↔ R (ω, p))
    (hp : ∀ ω, ∀ᵐ p ∂paired 4 (Word.adjacent (wl x s σ) (wr x s σ)), R (ω, p)) :
    ∀ᵐ q ∂T.P ⊗ₘ K, NodeProperty T ν s σ R q := by
  have hP := h.prob
  obtain ⟨L, hL, hLc⟩ := cut_kernel h {κ | κ.length ≤ ν.length}
  letI := hL
  have he := kernel_record_eq h A ν.length hfull K L hK (by
    rw [inter_eq_right.mpr hA]
    exact hLc)
  have hg := finite_node_property h ν hf hS L hLc R hR hu hp
  have hm : Measurable fun q : Om × HField => (cutRecord ν.length q.1, q.2) :=
    ((measurable_cutRecord _).comp measurable_fst).prodMk measurable_snd
  have hg' : ∀ᵐ q ∂(T.P ⊗ₘ L).map (fun q => (cutRecord ν.length q.1, q.2)),
      NodeProperty T ν s σ R q := by
    apply (ae_map_iff hm.aemeasurable (measurableSet_nodeProperty h ν s σ hR)).2
    exact hg.mono fun q hq => (nodeProperty_record T ν s σ le_rfl hr q).2 hq
  rw [← he] at hg'
  exact (ae_of_ae_map hm.aemeasurable hg').mono fun q hq =>
    (nodeProperty_record T ν s σ le_rfl hr q).1 hq

end CriticalFK.P468

#print axioms CriticalFK.P468.complete_node_property

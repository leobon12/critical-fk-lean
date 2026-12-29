import CriticalFK.P468TreeGraph

/-! Conditional local laws with an additional record of the ancestors. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 P25.Tr IGBlueprint.Lib
open InteractingSLE.Restart (ratComb)
open IGBlueprint.Lib.N4_5K (gCF offTr)

def standardConditional {x : ℝ × ℝ} {s σ : ℝ} (hf : Fits x s σ) : Kernel Curve HField := by
  have hp := N4_5K.isProb_paired ord4 (N5_2.ready_of_legal (N7_1.legal_adj hf.wl hf.wr))
  exact (paired 4 (Word.adjacent (wl x s σ) (wr x s σ))).condKernel

theorem std_conditional_law {x : ℝ × ℝ} {s σ : ℝ} (hf : Fits x s σ) :
    ∀ᵐ c ∂(std x s σ).law, ∀ μ : Measure HField, IsProbabilityMeasure μ →
      (∀ Φ : HTest, ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂μ =
        gc ((std x s σ).reg c) ((std x s σ).M c) Φ) →
      μ.map (unstdField s σ) = standardConditional hf c := by
  let w := Word.adjacent (wl x s σ) (wr x s σ)
  have hw := N7_1.legal_adj hf.wl hf.wr
  have hp : IsProbabilityMeasure (paired 4 w) := N4_5K.isProb_paired ord4 (N5_2.ready_of_legal hw)
  have hkc : ∀ᵐ c ∂(std x s σ).law, ∀ k,
      ∫ u, Complex.exp (Complex.I * (u (ratComb hWin k) : ℂ)) ∂(paired 4 w).condKernel c =
        gCF (offTr c) (mn (wl x s σ) (wr x s σ) c) (ratComb hWin k) :=
    ae_all_iff.2 fun k => ker_char hf.wl hf.wr _
  filter_upwards [std_gc hf, hkc] with c hc hk
  intro μ hμ hchar
  letI := hμ
  change μ.map (unstdField s σ) = (paired 4 w).condKernel c
  apply InteractingSLE.Restart.ext_of_integral_cexp_ratComb
  intro k
  rw [normalized_char hf hc hchar, hk]

theorem measurableSet_kernel_ae {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsSFiniteKernel K] {R : X × Y → Prop}
    (hR : MeasurableSet {q | R q}) : MeasurableSet {x | ∀ᵐ y ∂K x, R (x, y)} := by
  have hm := Kernel.measurable_kernel_prodMk_left (κ := K) hR.compl
  exact measurableSet_eq_fun hm measurable_const

theorem finite_node_property {T : Tr} {B : ℝ} (h : T.Ok B) (ν : Nd)
    {x : ℝ × ℝ} {s σ : ℝ} (hf : Fits x s σ) (hS : T.S ν = std x s σ)
    (K : Kernel Om HField) [IsMarkovKernel K]
    (hK : ∀ ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
      Complex.exp (∑' μ, T.term Φ {κ | κ.length ≤ ν.length} ω μ))
    (R : Om × (Curve × HField) → Prop) (hR : MeasurableSet {p | R p})
    (hu : ∀ ω c p, R (Function.update ω ν c, p) ↔ R (ω, p))
    (hp : ∀ ω, ∀ᵐ p ∂paired 4 (Word.adjacent (wl x s σ) (wr x s σ)), R (ω, p)) :
    ∀ᵐ q ∂T.P ⊗ₘ K, q.1 ∈ T.ex ν →
      R (q.1, (q.1 ν, unstdField s σ (nodeField T ν q.1 q.2))) := by
  have hP := h.prob
  have hpr := fun μ => (h μ).prob
  let w := Word.adjacent (wl x s σ) (wr x s σ)
  have hw := N7_1.legal_adj hf.wl hf.wr
  have hpair : IsProbabilityMeasure (paired 4 w) := N4_5K.isProb_paired ord4 (N5_2.ready_of_legal hw)
  have hl : (paired 4 w).fst = (T.S ν).law := by
    rw [hS]; exact N4_5ZT.paired_fst ord4.1 (N5_2.ready_of_legal hw).1
  have hd := (paired 4 w).disintegrate (paired 4 w).condKernel
  rw [hl] at hd
  let L := (paired 4 w).condKernel.comap (fun ω : Om => ω ν) (measurable_pi_apply ν)
  have hm : MeasurableSet {q : Om × HField | R (q.1, (q.1 ν, q.2))} :=
    (measurable_fst.prodMk (((measurable_pi_apply ν).comp measurable_fst).prodMk measurable_snd)) hR
  have ha : ∀ᵐ ω ∂T.P, ∀ᵐ u ∂(paired 4 w).condKernel (ω ν), R (ω, (ω ν, u)) := by
    apply h.ae_resample ν (measurableSet_kernel_ae L hm)
    intro ω
    have hh := hp ω
    rw [← hd] at hh
    filter_upwards [Measure.ae_ae_of_ae_compProd hh] with c hc
    change ∀ᵐ u ∂(paired 4 w).condKernel ((Function.update ω ν c) ν),
      R (Function.update ω ν c, ((Function.update ω ν c) ν, u))
    simpa only [Function.update_self, hu] using hc
  have hc := std_conditional_law hf
  rw [← hS] at hc
  have ha' := (measurePreserving_eval_infinitePi (fun μ => (T.S μ).law) ν).quasiMeasurePreserving.ae hc
  have mF : Measurable fun q : Om × HField =>
      (q.1, (q.1 ν, unstdField s σ (nodeField T ν q.1 q.2))) :=
    measurable_fst.prodMk (((measurable_pi_apply ν).comp measurable_fst).prodMk
      ((measurable_unstdField s σ).comp (measurable_nodeField h ν)))
  have hm' : MeasurableSet {q : Om × HField | q.1 ∈ T.ex ν →
      R (q.1, (q.1 ν, unstdField s σ (nodeField T ν q.1 q.2)))} := by
    have he : {q : Om × HField | q.1 ∈ T.ex ν →
        R (q.1, (q.1 ν, unstdField s σ (nodeField T ν q.1 q.2)))} =
        (Prod.fst ⁻¹' T.ex ν)ᶜ ∪ {q | R (q.1, (q.1 ν, unstdField s σ (nodeField T ν q.1 q.2)))} := by
      ext q; simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
    rw [he]
    exact (measurable_fst (h.mex ν)).compl.union (mF hR)
  apply (Measure.ae_compProd_iff hm').2
  filter_upwards [h.ae_val, ha, ha'] with ω hv ha hc
  by_cases hν : ω ∈ T.ex ν
  · have mn : Measurable (nodeField T ν ω) := (measurable_nodeField h ν).comp measurable_prodMk_left
    have he := hc ((K ω).map (nodeField T ν ω)) inferInstance
      (fun Φ => nodeField_char h hν (hv ν) K hK Φ)
    change ((K ω).map (nodeField T ν ω)).map (unstdField s σ) =
      (paired 4 w).condKernel (ω ν) at he
    rw [← he] at ha
    have ha1 := ae_of_ae_map (measurable_unstdField s σ).aemeasurable ha
    exact (ae_of_ae_map mn.aemeasurable ha1).mono fun u hu _ => hu
  · exact ae_of_all _ fun _ hν' => absurd hν' hν

end CriticalFK.P468

#print axioms CriticalFK.P468.finite_node_property

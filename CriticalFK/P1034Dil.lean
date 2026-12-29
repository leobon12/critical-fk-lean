import CriticalFK.P988Plan

/-! P1034: dilation covariance of the nested loops at the random scale of an occupied disk of the tree (`P988.Gap1`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1034
open P609 P25 P25.Tr P201 P988

/-- The covariance event, in the logarithm of the scale and the field. -/
def Ev : Set (ℝ × HField) :=
  {p | L p.2 = big (Real.exp p.1) (L (P467.dp (Real.exp p.1) p.2))}

attribute [local irreducible] P467.dp big L in
theorem meas_Ev (h : S43.U6_1a) : MeasurableSet Ev := by
  have := ST3.collection_secondCountable
  have h1 : Measurable fun p : ℝ × HField => P467.dp (Real.exp p.1) p.2 :=
    P467.measurable_dp.comp (measurable_snd.prodMk measurable_fst)
  have h2 : Measurable fun p : ℝ × HField => (p.1, L (P467.dp (Real.exp p.1) p.2)) :=
    measurable_fst.prodMk ((L_meas h).comp h1)
  have h3 : Measurable fun p : ℝ × HField => big (Real.exp p.1) (L (P467.dp (Real.exp p.1) p.2)) :=
    Measurable.comp (g := fun q : ℝ × ST3.LoopCollection => big (Real.exp q.1) q.2) big_meas h2
  exact measurableSet_eq_fun ((L_meas h).comp measurable_snd) h3

/-- An independent random scale is allowed. -/
theorem ae_indep (h : S43.U6_1a) {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {R : Measure B} [SFinite R] {t : A → ℝ} (ht : Measurable t)
    {W : B → HField} (hW : Measurable W) (hR : R.map W = P460.zeroLaw) :
    ∀ᵐ p ∂μ.prod R, (t p.1, W p.2) ∈ Ev := by
  have hm : Measurable fun p : A × B => (t p.1, W p.2) :=
    (ht.comp measurable_fst).prodMk (hW.comp measurable_snd)
  refine Measure.ae_prod_iff_ae_ae (hm (meas_Ev h)) |>.2 (ae_of_all _ fun a => ?_)
  have h1 := L_dil h (Real.exp_pos (t a))
  rw [← hR] at h1
  exact ae_of_ae_map hW.aemeasurable h1

/-- The logarithm of the scale at a node. -/
def lt (ν : Nd) (φ : HField) (ω : Om) : ℝ := Real.log (P467.md (P468.nodeQuantum Tr0 ν ω φ))

theorem meas_lt (ν : Nd) : Measurable fun q : Om × HField => lt ν q.2 q.1 :=
  Real.measurable_log.comp (P467.measurable_md.comp
    (P468.measurable_nodeQuantum (ok1 (show Kn.Vk .root from trivial)) ν))

theorem lt_cut (ν : Nd) (φ : HField) (ω : Om) : lt ν φ (cut ν ω) = lt ν φ ω := by
  unfold lt P468.nodeQuantum
  rw [chart_cut]

attribute [local irreducible] Ev lt shift P201.sb cv in
/-- One node, one length field. -/
theorem node_dil (h : S43.U6_1a) {N : Kernel Om HField} (hN : Ker .root one N) {s : Side} {e : Bool} {ν : Nd}
    (hd : IsDisk s e ν) (φ : HField) : ∀ᵐ q ∂Tr0.P ⊗ₘ N, q.1 ∈ Tr0.ex ν →
      (lt ν φ q.1, shift (pr (Tr0.ch ν q.1) q.2) (-cv s e)) ∈ Ev := by
  have hr : Kn.Vk .root := trivial
  have h0 := ok1 hr
  obtain ⟨N', h1, h2⟩ := fresh N hN ν
  have := hN.mar
  have := h1.mar
  have := h0.prob
  have := (ok1 (sta_vk hr ν)).prob
  have hE : MeasurableSet {q : Om × HField | q.1 ∈ Tr0.ex ν} := measurable_fst (h0.mex ν)
  have hF : Measurable fun q : Om × HField => (cut ν q.1, (sb ν q.1, pr (Tr0.ch ν q.1) q.2)) :=
    ((meas_cut ν).comp measurable_fst).prodMk
      (((meas_sb ν).comp measurable_fst).prodMk (P468.measurable_nodeField h0 ν))
  have ht : Measurable (lt ν φ) := (meas_lt ν).comp (measurable_id.prodMk measurable_const)
  have h3 := ae_indep h (μ := (Tr0.P.restrict (Tr0.ex ν)).map (cut ν)) ht
    ((P211.meas_shift (-cv s e)).comp measurable_snd)
    (centered_marginal (sta_vk hr ν) h1 (disk_val hd))
  rw [← h2] at h3
  refine (ae_restrict_iff' hE).1 ((ae_of_ae_map hF.aemeasurable h3).mono fun q hq => ?_)
  have hq' : (lt ν φ (cut ν q.1), shift (pr (Tr0.ch ν q.1) q.2) (-cv s e)) ∈ Ev := hq
  rwa [lt_cut] at hq'

/-- **Random dilation covariance in the occupied disks.** -/
theorem Gap1_of : P988.Gap1 := by
  intro h N hN
  have h0 := ok1 (show Kn.Vk .root from trivial)
  have := hN.mar
  have := h0.prob
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun e => ae_all_iff.2 fun ν => ?_
  by_cases hd : IsDisk s e ν
  swap
  · exact ae_of_all _ fun z hz => absurd hz hd
  have hm : Measurable fun z : HField × (Om × HField) =>
      (lt ν z.1 z.2.1, shift (pr (Tr0.ch ν z.2.1) z.2.2) (-cv s e)) :=
    ((meas_lt ν).comp (measurable_snd.fst.prodMk measurable_fst)).prodMk
      ((P211.meas_shift (-cv s e)).comp ((P468.measurable_nodeField h0 ν).comp measurable_snd))
  have hE : MeasurableSet {z : HField × (Om × HField) | z.2.1 ∈ Tr0.ex ν} :=
    measurable_snd.fst (h0.mex ν)
  have hS : MeasurableSet {z : HField × (Om × HField) | z.2.1 ∈ Tr0.ex ν →
      (lt ν z.1 z.2.1, shift (pr (Tr0.ch ν z.2.1) z.2.2) (-cv s e)) ∈ Ev} :=
    hE.imp (hm (meas_Ev h))
  have H := (Measure.ae_prod_iff_ae_ae (μ := S41.D2) (ν := Tr0.P ⊗ₘ N) hS).2
    (ae_of_all _ fun φ => node_dil h hN hd φ)
  exact H.mono fun z hz _ hx => hz hx

end CriticalFK.P1034

#print axioms CriticalFK.P1034.Gap1_of

import CriticalFK.P568Plan
import CriticalFK.P348Transfer
import CriticalFK.P519Fields
import CriticalFK.P356Zoom

/-! P1455: a vanishing bad probability passes from the gauge law to every law which is locally absolutely
continuous with respect to it, by one density in one enclosing window; the coins are kept. No hypotheses. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1455
open I01 P568

/-! ### Measurability of the record and of the bad event -/

theorem radius_pos (c : S15.GridCode) : 0 < (actualShell c).radius := by
  change 0 < ((2 : ℕ) : ℝ) ^ (-(c.1 : ℤ)); positivity

theorem coinRecord_measurable {Ψ : P568.Profile} (hΨ : ∀ i, Measurable (Ψ i)) :
    Measurable (coinRecord Ψ) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun c => measurable_to_bool ?_)
  have hz : Measurable (zoom c) := P519.zoomPair_measurable shellWindow _ (radius_pos c) _
  have h : MeasurableSet {v : FieldPair × Coins | safe c ∧
      ENNReal.ofReal (v.2 c) < min (Ψ (actualShell c).label (zoom c v.1)) 1} :=
    (MeasurableSet.const (safe c)).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp ((measurable_pi_apply c).comp measurable_snd))
        ((((hΨ _).comp hz).comp measurable_fst).min measurable_const))
  convert h using 1
  ext v; simp

theorem alignedAt_measurable (g : S15.ShellGeometry) (H : ℝ) (s : S15.Shell) :
    MeasurableSet {F : FieldPair | S15.Aligned g (fun z r => quantumCircle F.1 z r) H s} := by
  have hq : Measurable fun F : FieldPair => quantumCircle F.1 s.center (g.outerCircle * s.radius) :=
    (P356.measurable_quantumCircle _ _).comp measurable_fst
  exact (MeasurableSet.const _).inter (measurableSet_le
    (continuous_abs.measurable.comp ((hq.add_const _).add_const _)) measurable_const)

theorem aligned_measurable (p : Parameters) (c : S15.GridCode) : MeasurableSet (aligned p c) := by
  have e : aligned p c = {F | candidate p c} ∩
      ({F | S15.Aligned wideGeometry (fun z r => quantumCircle F.1 z r) p.height (actualShell c)} ∩
      ⋂ d : S15.GridCode, {F | (candidate p d ∧ (actualShell d).label = (actualShell c).label ∧
        d.1 + p.stride * p.delay < c.1 ∧ (S15.enlargedDisk shellGeometry (actualShell d) ∩
          S15.enlargedDisk shellGeometry (actualShell c)).Nonempty)}ᶜ ∪
        {F | S15.Aligned wideGeometry (fun z r => quantumCircle F.1 z r) p.height (actualShell d)}ᶜ) := by
    ext F
    simp only [aligned, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun d => ?_
    tauto
  rw [e]
  exact (MeasurableSet.const _).inter ((alignedAt_measurable _ _ _).inter
    (MeasurableSet.iInter fun d => (MeasurableSet.const _).compl.union (alignedAt_measurable _ _ _).compl))

/-- The witnesses are finite sets of codes, so the bad event is a countable operation. -/
theorem bad_measurable (p : Parameters) (K : Set ℂ) (N : ℕ) : MeasurableSet (bad p K N) := by
  have e : bad p K N = (⋃ S : Finset S15.GridCode,
      (⋂ c ∈ S, {v : Record | admissible p N c} ∩ (Prod.fst ⁻¹' aligned p c ∩ (fun v : Record => v.2 c) ⁻¹' {true})) ∩
      {v : Record | ∀ z ∈ K, p.density * N ≤
        ((S.filter (fun c => z ∈ S15.shellHole shellGeometry (actualShell c))).card : ℝ)})ᶜ := by
    ext v
    simp only [bad, covered, mem_ofPred_eq, mem_compl_iff, mem_iUnion, mem_inter_iff, mem_iInter, mem_preimage,
      mem_singleton_iff]
  rw [e]
  refine (MeasurableSet.iUnion fun S => MeasurableSet.inter (MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ =>
    (MeasurableSet.const _).inter ((measurable_fst (aligned_measurable p c)).inter ?_)) (MeasurableSet.const _)).compl
  exact ((measurable_pi_apply c).comp measurable_snd) (measurableSet_singleton true)

/-! ### The local laws -/

theorem localFields_measurable (W : Window) : Measurable (S16.localFields W) :=
  ((Lib.N2_3R.measurable_restrictField le_top).comp measurable_fst).prodMk
    ((P200.Aux.measurable_part W).comp measurable_snd)

theorem localRead_measurable (W : Window) : Measurable (localRead W) :=
  ((localFields_measurable W).comp measurable_fst).prodMk measurable_snd

theorem gaugeMap_measurable :
    Measurable (fun ω : S15.GaugeSample => ((S15.gaugeField ω, ω.2) : FieldPair)) :=
  P342.measurable_gaugeField.prodMk measurable_snd

instance coin_prob : IsProbabilityMeasure coinLaw := by unfold coinLaw; infer_instance

theorem gaugeLaw_prob (R : ℝ) : IsProbabilityMeasure (gaugeLaw R) := by
  have := P342.exterior_prob R
  exact (Measure.isProbabilityMeasure_map_iff gaugeMap_measurable.aemeasurable).2 inferInstance

theorem gauge_local (W : Window) (R : ℝ) :
    (gaugeLaw R).map (S16.localFields W) = S15.prototypePairLaw W R := by
  unfold gaugeLaw S15.prototypePairLaw
  rw [Measure.map_map (localFields_measurable W) gaugeMap_measurable]
  rfl

theorem map_localRead (μ : Measure FieldPair) [IsProbabilityMeasure μ] (W : Window) :
    (μ.prod coinLaw).map (localRead W) = (μ.map (S16.localFields W)).prod coinLaw := by
  have h := Measure.map_prod_map μ coinLaw (localFields_measurable W) measurable_id
  rw [Measure.map_id] at h
  exact h.symm

/-- The bad probability is read from the local fields and the coins. -/
theorem model_bad (μ : Measure FieldPair) [IsProbabilityMeasure μ] {p : Parameters} {Ψ : P568.Profile}
    (hΨ : ∀ i, Measurable (Ψ i)) {K : Set ℂ} {N : ℕ} {W : Window} {B : Set (S15.LocalPair W × Coins)}
    (hB : MeasurableSet B) (h : coinRecord Ψ ⁻¹' bad p K N = localRead W ⁻¹' B) :
    modelLaw μ Ψ (bad p K N) = ((μ.map (S16.localFields W)).prod coinLaw) B := by
  rw [modelLaw, Measure.map_apply (coinRecord_measurable hΨ) (bad_measurable p K N), h, ← map_localRead,
    Measure.map_apply (localRead_measurable W) hB]

theorem Gap6_of : CriticalFK.P568.Gap6 := by
  intro p Ψ hΨ hloc μ hμ hac href K hK
  obtain ⟨W, R, hR, hKW, hW, hWR, B, mB, hB⟩ := hloc Ψ hΨ K hK
  have hg := gaugeLaw_prob R
  have h1 := href R hR K hK ((hKW.trans subset_closure).trans hWR)
  have hlac : (μ.map (S16.localFields W)).prod coinLaw ≪
      ((gaugeLaw R).map (S16.localFields W)).prod coinLaw := by
    rw [gauge_local]
    have : IsProbabilityMeasure (S15.prototypePairLaw W R) := by
      rw [← gauge_local]; exact (Measure.isProbabilityMeasure_map_iff (localFields_measurable W).aemeasurable).2 inferInstance
    exact (hac W R hR hW hWR).prod Measure.AbsolutelyContinuous.rfl
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨δ, hδ, H⟩ := P348.ac_eps hlac hη.ne'
  filter_upwards [hB, h1.eventually (gt_mem_nhds hδ)] with N hN hlt
  rw [model_bad _ hΨ (mB N) hN] at hlt ⊢
  exact (H _ (mB N) hlt).le

end CriticalFK.P1455

#print axioms CriticalFK.P1455.Gap6_of

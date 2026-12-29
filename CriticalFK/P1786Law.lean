import CriticalFK.P1786Convert
import CriticalFK.P1294Numbers
import CriticalFK.P887Twins
import CriticalFK.P968Space
import IGBlueprint.Lib.N36_3NullAnalytic

/-! P1786: from almost sure facts on the joint record of a chart to almost sure facts on the record of one block,
also when the facts are not Borel; the source of the root of an entry which is not fresh is zero. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1786
open I01 P559 P1294 P887

/-- An almost sure property of R x is an almost sure property of the law of R, measurable or not. -/
theorem ae_map_of_ae {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] (μ : Measure X) [IsFiniteMeasure μ] {R : X → Y} (hR : Measurable R) {Q : Y → Prop}
    (h : ∀ᵐ x ∂μ, Q (R x)) : ∀ᵐ y ∂μ.map R, Q y := by
  let := upgradeStandardBorel Y
  obtain ⟨E, hE, hEm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hf : IsFiniteMeasure (μ.map R) := inferInstance
  have ha : NullMeasurableSet (R '' Eᶜ) (μ.map R) :=
    IGBlueprint.Lib.N36_3.nullMeasurableSet_of_analytic _ (hEm.compl.analyticSet_image hR)
  refine ae_iff.2 (measure_mono_null (t := (R '' Eᶜ)ᶜ) ?_ ?_)
  · rintro y hy ⟨x, hx, rfl⟩
    exact hx (hE hy)
  · rw [Measure.map_apply₀ hR.aemeasurable ha.compl]
    refine measure_mono_null (fun x hx => ?_) h0
    by_contra hn
    exact hx ⟨x, hn, rfl⟩

/-- The record of block b, read from the joint record. -/
def readRecord (c : FiniteChartCode) (b : Fin c.blocks) (r : ℝ) (x : BlockJoint c) : BlockRecord :=
  ((convertPayload r (localInput c b x).1, fun i => normalMode ((localInput c b x).2 i)),
    fun i => moved r ((localInput c b x).2 i) (continuation c b i x))

theorem measurable_readRecord (c : FiniteChartCode) (b : Fin c.blocks) {r : ℝ} (hr : 0 < r) :
    Measurable (readRecord c b r) := by
  have h1 := measurable_localInput c b
  have hm (i : ℕ) : Measurable fun x : BlockJoint c => (localInput c b x).2 i :=
    (measurable_pi_apply i).comp h1.snd
  refine (((P597.measurable_convertPayload r hr).comp h1.fst).prodMk
    (measurable_pi_iff.2 fun i => P599.normalMode_measurable.comp (hm i))).prodMk (measurable_pi_iff.2 fun i => ?_)
  exact (P597.measurable_convertTree r hr).comp
    (P599.normalTree_measurable.comp ((hm i).prodMk (measurable_continuation c b i)))

section Transfer
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}

theorem ae_record (hp : IsBlockExtraction p F L) (c : FiniteChartCode) (b : Fin c.blocks) {r : ℝ} (hr : 0 < r)
    {Q : BlockRecord → Prop} (h : ∀ᵐ x ∂jointEnvelope p L c, Q (readRecord c b r x)) :
    ∀ᵐ w ∂recordLaw p L c b r, Q w := by
  refine Measure.ae_sum_iff.2 fun bound => ?_
  have hb := Measure.ae_sum_iff.1 h bound
  have hj := measurable_limitJointAt p F L hp c
  have hfin : IsFiniteMeasure (limitChartMeasure p c bound) := (hp.2.2.2.2.2 c bound).2.1
  have he : (limitChartMeasure p c bound).map (recordAt L c b r) =
      (limitChartJoint p L c bound).map (readRecord c b r) :=
    (Measure.map_map (measurable_readRecord c b hr) hj).symm
  have : IsFiniteMeasure (limitChartJoint p L c bound) := (hp.2.2.2.2.2 c bound).2.2.2.1.2.1
  rw [he]
  exact ae_map_of_ae _ (measurable_readRecord c b hr) hb

/-! ### The source of the root -/

def rootZero (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) : Set (BlockJoint c) :=
  {x | ((localInput c b x).2 i).1 = false → I01.nodeSource (continuation c b i x []) = 0}

theorem continuous_nodeSource : Continuous I01.nodeSource := by
  refine continuous_sum_dom.2 ⟨continuous_const, ?_⟩
  exact continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))

theorem continuous_flag (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) :
    Continuous fun x : BlockJoint c => ((localInput c b x).2 i).1 := by
  unfold localInput
  exact continuous_fst.comp ((continuous_apply i).comp ((continuous_apply (some b)).comp
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))

theorem rootZero_finite (c : FiniteChartCode) (b : Fin c.blocks) (i j : ℕ) (z : Ω × MosaicMarks) :
    finiteJointAt p F c j z ∈ rootZero c b i := by
  intro h
  change (((cutEntry c (p.finite j z.1) (p.scale j) z.2 (some b) i).map
    (callerMode (p.finite j z.1).2.1)).getD freshMode).1 = false at h
  change I01.nodeSource ((((cutEntry c (p.finite j z.1) (p.scale j) z.2 (some b) i).map
    (fun d => callerTree (p.finite j z.1).2.1 d (p.scale j)
      (pairAreaUnit (p.scale j)))).getD S12.emptyPrimary) []) = 0
  cases hd : cutEntry c (p.finite j z.1) (p.scale j) z.2 (some b) i with
  | none => simp [hd, freshMode] at h
  | some d =>
    rw [hd] at h
    have hf : d.fresh = false := by
      cases hq : d.fresh with
      | false => rfl
      | true => simp [callerMode, hq] at h
    simp [callerTree, descendCaller, I01.nodeSource, callerNode, hf]

/-- A closed property of the joint record which holds at every finite size holds almost surely in the limit. -/
theorem ae_closed (hread : I01.BlockReadoutBorel) (hcut : I01.ChartCutBorel) (hf : I01.FiniteFanRealization)
    (hp : IsBlockExtraction p F L) (c : FiniteChartCode) (hc : c.Separable) {C : Set (BlockJoint c)}
    (hC : IsClosed C) (h : ∀ j z, finiteJointAt p F c j z ∈ C) : ∀ᵐ x ∂jointEnvelope p L c, x ∈ C := by
  refine Measure.ae_sum_iff.2 fun bound => ?_
  have hm : MeasurableSet C := hC.measurableSet
  refine ae_iff.2 ((P1290.Gap2_of c).2 _ _ _ (hp.2.2.2.2.2 c bound).2.2.2.1 hC hm fun j => ?_)
  change ((finiteChartMeasure p c bound j).map (finiteJointAt p F c j)) Cᶜ = 0
  rw [Measure.map_apply (P1289.FiniteReaders_of hread hcut hf Ω p F L hp c hc j) hm.compl]
  rw [show finiteJointAt p F c j ⁻¹' Cᶜ = ∅ from
    Set.eq_empty_of_forall_notMem fun z hz => hz (h j z), measure_empty]

theorem flag_split (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) {C : Set (BlockJoint c)} (hC : IsClosed C) :
    IsClosed {x | ((localInput c b x).2 i).1 = false → x ∈ C} := by
  have he : {x | ((localInput c b x).2 i).1 = false → x ∈ C} = {x | ((localInput c b x).2 i).1 = true} ∪ C := by
    ext x
    cases h : ((localInput c b x).2 i).1 <;> simp [h]
  rw [he]
  exact (isClosed_eq (continuous_flag c b i) continuous_const).union hC

theorem root_zero (hread : I01.BlockReadoutBorel) (hcut : I01.ChartCutBorel) (hf : I01.FiniteFanRealization)
    (hp : IsBlockExtraction p F L) (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) (i : ℕ) :
    ∀ᵐ x ∂jointEnvelope p L c, x ∈ rootZero c b i :=
  ae_closed hread hcut hf hp c hc (flag_split c b i (C := {x | I01.nodeSource (continuation c b i x []) = 0})
    (isClosed_eq (continuous_nodeSource.comp ((continuous_apply []).comp (continuous_continuation c b i)))
      continuous_const)) fun j z => rootZero_finite c b i j z

/-! ### Labels and order of the root -/

def anyLabels : Unit ⊕ S12.PrimaryNode → Labels := Sum.elim (fun _ _ => .inl ()) nodeLabels
def anyOrder : Unit ⊕ S12.PrimaryNode → Order := Sum.elim (fun _ _ => .inl ()) fun v => (nodeMarks v).2.2.2

theorem continuous_anyLabels : Continuous anyLabels :=
  continuous_sum_dom.2 ⟨continuous_const, by change Continuous nodeLabels; unfold nodeLabels; fun_prop⟩
theorem continuous_anyOrder : Continuous anyOrder :=
  continuous_sum_dom.2 ⟨continuous_const, by
    change Continuous fun v : S12.PrimaryNode => (nodeMarks v).2.2.2; unfold nodeMarks; fun_prop⟩

/-- The root of an entry which is not fresh is present, with the labels and the order of the mode. -/
def rootMarks (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) : Set (BlockJoint c) :=
  {x | continuation c b i x [] ∈ range Sum.inr ∧
    anyLabels (continuation c b i x []) = ((localInput c b x).2 i).2.2.1 ∧
    anyOrder (continuation c b i x []) = ((localInput c b x).2 i).2.2.2}

theorem closed_rootMarks (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) : IsClosed (rootMarks c b i) := by
  have h1 : Continuous fun x : BlockJoint c => continuation c b i x [] :=
    (continuous_apply []).comp (continuous_continuation c b i)
  have h2 : Continuous fun x : BlockJoint c => (localInput c b x).2 i := by
    unfold localInput
    exact (continuous_apply i).comp ((continuous_apply (some b)).comp
      (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have h3 : Continuous fun e : EntryMode => e.2.2.1 := by fun_prop
  have h4 : Continuous fun e : EntryMode => e.2.2.2 := by fun_prop
  exact (isClosed_range_inr.preimage h1).inter ((isClosed_eq (continuous_anyLabels.comp h1) (h3.comp h2)).inter
    (isClosed_eq (continuous_anyOrder.comp h1) (h4.comp h2)))

theorem rootMarks_finite (c : FiniteChartCode) (b : Fin c.blocks) (i j : ℕ) (z : Ω × MosaicMarks) :
    ((localInput c b (finiteJointAt p F c j z)).2 i).1 = false → finiteJointAt p F c j z ∈ rootMarks c b i := by
  intro h
  let E := cutEntry c (p.finite j z.1) (p.scale j) z.2 (some b) i
  let K : S12.PrimaryInput := (E.map (fun d => callerTree (p.finite j z.1).2.1 d (p.scale j)
      (pairAreaUnit (p.scale j)))).getD S12.emptyPrimary
  let m : EntryMode := (E.map (callerMode (p.finite j z.1).2.1)).getD freshMode
  change m.1 = false at h
  change K [] ∈ range Sum.inr ∧ anyLabels (K []) = m.2.2.1 ∧ anyOrder (K []) = m.2.2.2
  cases hd : E with
  | none => simp [m, hd, freshMode] at h
  | some d =>
    have hf : d.fresh = false := by
      cases hq : d.fresh with
      | false => rfl
      | true => simp [m, hd, callerMode, hq] at h
    have hK : K [] = .inr (callerNode (p.finite j z.1).2.1 d (Encodable.encode ([] : S12.Address)) (p.scale j)
        (pairAreaUnit (p.scale j))) := by simp only [K, hd]; rfl
    have hm : m.2.2 = (callerNode (p.finite j z.1).2.1 d 0 1 1).2.2.2.2.2.2.2 := by
      simp only [m, hd, Option.map_some, Option.getD_some, callerMode, hf]; rfl
    rw [hK, hm]
    exact ⟨⟨_, rfl⟩, rfl, rfl⟩

theorem root_marks (hread : I01.BlockReadoutBorel) (hcut : I01.ChartCutBorel) (hf : I01.FiniteFanRealization)
    (hp : IsBlockExtraction p F L) (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) (i : ℕ) :
    ∀ᵐ x ∂jointEnvelope p L c, ((localInput c b x).2 i).1 = false → ∃ v, continuation c b i x [] = .inr v ∧
      nodeLabels v = ((localInput c b x).2 i).2.2.1 ∧ (nodeMarks v).2.2.2 = ((localInput c b x).2 i).2.2.2 := by
  filter_upwards [ae_closed hread hcut hf hp c hc (flag_split c b i (closed_rootMarks c b i))
    fun j z => rootMarks_finite c b i j z] with x hx h
  obtain ⟨⟨v, hv⟩, h1, h2⟩ := hx h
  rw [← hv] at h1 h2
  exact ⟨v, hv.symm, h1, h2⟩

end Transfer
#print axioms ae_record
#print axioms root_zero
#print axioms root_marks
end CriticalFK.P1786

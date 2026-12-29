import CriticalFK.P204Complement
import CriticalFK.P206Coding
import CriticalFK.P39Trace
import MoT.Pf.S18_WalkSets
import IGBlueprint.Lib.N29_16FinSelect

/-! A Borel version of the uniquely specified complementary arm. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open IGBlueprint hiding Wall
namespace CriticalFK.P204
open S10

def pairTrace (p : RawCurve × RawCurve) : P39.TraceSpace :=
  ⟨⟨range p.1 ∪ range p.2,
    (isCompact_range p.1.continuous).union (isCompact_range p.2.continuous)⟩,
    (range_nonempty p.1).mono subset_union_left⟩

theorem pairTrace_lipschitz : LipschitzWith 1 pairTrace := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simp only [NNReal.coe_one, one_mul]
  change hausdorffDist (range a.1 ∪ range a.2) (range b.1 ∪ range b.2) ≤ dist a b
  apply hausdorffDist_le_of_mem_dist dist_nonneg
  · rintro z (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨b.1 t, Or.inl ⟨t, rfl⟩,
        (ContinuousMap.dist_apply_le_dist t).trans (le_max_left _ _)⟩
    · exact ⟨b.2 t, Or.inr ⟨t, rfl⟩,
        (ContinuousMap.dist_apply_le_dist t).trans (le_max_right _ _)⟩
  · rintro z (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨a.1 t, Or.inl ⟨t, rfl⟩, by
        rw [dist_comm]
        exact (ContinuousMap.dist_apply_le_dist t).trans (le_max_left _ _)⟩
    · exact ⟨a.2 t, Or.inr ⟨t, rfl⟩, by
        rw [dist_comm]
        exact (ContinuousMap.dist_apply_le_dist t).trans (le_max_right _ _)⟩

theorem range_rep (a : Curve) : range a.rep = a.trace := by
  ext z
  exact (MoT.Pf.S18_WalkSets.mem_trace_iff a z).symm

theorem measurableSet_trace_union :
    MeasurableSet {q : (Wall × Curve) × Curve |
      q.2.trace ∪ q.1.2.trace = q.1.1.loop.trace} := by
  have hm : Measurable fun q : (Wall × Curve) × Curve =>
      pairTrace (q.2.rep, q.1.2.rep) :=
    pairTrace_lipschitz.continuous.measurable.comp
      ((Lib.CurveRepMeasurable.measurable_rep.comp measurable_snd).prodMk
        (Lib.CurveRepMeasurable.measurable_rep.comp measurable_fst.snd))
  have hn : Measurable fun q : (Wall × Curve) × Curve =>
      P39.traceCompact q.1.1.loop :=
    P39.trace_measurable.comp (P206.measurable_wallCode.fst.comp measurable_fst.fst)
  have he : {q : (Wall × Curve) × Curve |
      q.2.trace ∪ q.1.2.trace = q.1.1.loop.trace} =
      {q | pairTrace (q.2.rep, q.1.2.rep) = P39.traceCompact q.1.1.loop} := by
    ext q
    simp only [mem_ofPred_eq]
    rw [TopologicalSpace.NonemptyCompacts.ext_iff]
    change _ ↔ range q.2.rep ∪ range q.1.2.rep = q.1.1.loop.trace
    rw [range_rep, range_rep]
  rw [he]
  exact measurableSet_eq_fun hm hn

def ArmRelation : Set ((Wall × Curve) × Curve) :=
  {q | q.1.2.Simple ∧ q.2.Simple ∧
    q.2.start = q.1.2.finish ∧ q.2.finish = q.1.2.start ∧
    q.2.trace ∪ q.1.2.trace = q.1.1.loop.trace ∧
    Disjoint q.1.2.openTrace q.2.openTrace}

theorem measurableSet_armRelation : MeasurableSet ArmRelation := by
  have h0 : Measurable (fun c : Curve => c.start) := Lib.N1_1.measurable_run 0
  have h1 : Measurable (fun c : Curve => c.finish) := Lib.N1_1.measurable_run 1
  exact (MoT.Pf.S18_WalkSets.measurableSet_simple.preimage measurable_fst.snd).inter
    ((MoT.Pf.S18_WalkSets.measurableSet_simple.preimage measurable_snd).inter
    ((measurableSet_eq_fun (h0.comp measurable_snd) (h1.comp measurable_fst.snd)).inter
    ((measurableSet_eq_fun (h1.comp measurable_snd) (h0.comp measurable_fst.snd)).inter
    (measurableSet_trace_union.inter
      (MoT.Pf.S18_WalkSets.measurableSet_disjOpen.preimage
        (measurable_fst.snd.prodMk measurable_snd))))))

theorem armRelation_unique {x : Wall × Curve} {b c : Curve}
    (hb : (x, b) ∈ ArmRelation) (hc : (x, c) ∈ ArmRelation) : b = c :=
  complementary_unique hb.1 hb.2.1 hc.2.1 hb.2.2.1 hb.2.2.2.1
    hc.2.2.1 hc.2.2.2.1 (hb.2.2.2.2.1.trans hc.2.2.2.2.1.symm)
    hb.2.2.2.2.2 hc.2.2.2.2.2

theorem complementaryArm_relation {W : Wall} (hW : W.Valid) {a : Curve}
    (ha : DirectedOn W a) : ((W, a), complementaryArm W a) ∈ ArmRelation :=
  ⟨directedOn_simple hW ha, complementaryArm_simple hW ha,
    (complementaryArm_spec hW ha).2⟩

theorem exists_measurable_complementaryArm :
    ∃ F : Wall × Curve → Curve, Measurable F ∧
      ∀ (W : Wall) (a : Curve), W.Valid → DirectedOn W a →
        F (W, a) = complementaryArm W a := by
  let := P206.wall_standardBorel
  let := upgradeStandardBorel Wall
  let curveUpgrade := upgradeStandardBorel Curve
  let : TopologicalSpace Curve := curveUpgrade.toTopologicalSpace
  let : BorelSpace Curve := curveUpgrade.toBorelSpace
  let : PolishSpace Curve := curveUpgrade.toPolishSpace
  have hR := measurableSet_armRelation.analyticSet
  obtain ⟨F, hF, hRF⟩ := Lib.N29_16Fin.exists_borel_of_unique hR
    (hR.image_of_continuous continuous_fst)
    (fun x hx => by obtain ⟨⟨x', b⟩, hb, rfl⟩ := hx; exact ⟨b, hb⟩)
    (fun _ _ _ _ hb hc => armRelation_unique hb hc)
  refine ⟨F, hF, fun W a hW ha => ?_⟩
  have hc := complementaryArm_relation hW ha
  exact armRelation_unique (hRF (W, a) ⟨((W, a), complementaryArm W a), hc, rfl⟩) hc

theorem complementaryArm_aemeasurable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {W : X → Wall} {a : X → Curve}
    (hW : Measurable W) (ha : Measurable a)
    (hvalid : ∀ᵐ x ∂μ, (W x).Valid ∧ DirectedOn (W x) (a x)) :
    AEMeasurable (fun x => complementaryArm (W x) (a x)) μ := by
  obtain ⟨F, hF, heq⟩ := exists_measurable_complementaryArm
  apply (hF.comp (hW.prodMk ha)).aemeasurable.congr
  filter_upwards [hvalid] with x hx
  exact heq _ _ hx.1 hx.2

end CriticalFK.P204

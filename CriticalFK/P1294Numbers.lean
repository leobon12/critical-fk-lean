import CriticalFK.P1294Defs
import CriticalFK.P1290Gap2
import CriticalFK.P1289Readers

/-! The numbers of the nodes: an exact finite identity, which passes to the limit
as a closed support. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1294
open I01 P559

def numberSet (a : S12.Address) : Set (Unit ⊕ S12.PrimaryNode) :=
  {y | ∀ v, y = .inr v → v.1 = Encodable.encode a}

theorem numberSet_inl (a : S12.Address) : Sum.inl ⁻¹' numberSet a = univ := by
  ext y; simp [numberSet]

theorem numberSet_inr (a : S12.Address) :
    Sum.inr ⁻¹' numberSet a = Prod.fst ⁻¹' {Encodable.encode a} := by
  ext y
  exact ⟨fun h => h y rfl, fun h v hv => Sum.inr.inj hv ▸ h⟩

theorem isClosed_numberSet (a : S12.Address) : IsClosed (numberSet a) := by
  rw [isClosed_sum_iff, numberSet_inl, numberSet_inr]
  exact ⟨isClosed_univ, (isClosed_discrete _).preimage continuous_fst⟩

theorem measurableSet_numberSet (a : S12.Address) : MeasurableSet (numberSet a) := by
  rw [measurableSet_sum_iff, numberSet_inl, numberSet_inr]
  exact ⟨MeasurableSet.univ, measurable_fst (measurableSet_singleton _)⟩

theorem continuous_continuation (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) :
    Continuous (continuation c b i) := by
  unfold continuation
  exact (continuous_apply i).comp ((continuous_apply (some b)).comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))

theorem numbered_iff (T : S12.PrimaryInput) : Numbered T ↔ ∀ a, T a ∈ numberSet a := Iff.rfl

theorem numbered_callerTree {k : ℕ} (x : FiniteSample k)
    (d : FanCaller (ST1.representative x.1.1)) (P unit : ℝ) :
    Numbered (callerTree x d P unit) := by
  intro a v h
  unfold callerTree at h
  split at h
  · simp at h
  · rw [← Sum.inr.inj h]; rfl

theorem numbered_finite {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (c : FiniteChartCode) (b : Fin c.blocks) (i j : ℕ) (z : Ω × MosaicMarks) :
    Numbered (continuation c b i (finiteJointAt p F c j z)) := by
  change Numbered (((cutEntry c (p.finite j z.1) (p.scale j) z.2 (some b) i).map
    (fun d => callerTree (p.finite j z.1).2.1 d (p.scale j)
      (pairAreaUnit (p.scale j)))).getD S12.emptyPrimary)
  cases cutEntry c (p.finite j z.1) (p.scale j) z.2 (some b) i with
  | none => intro a v h; simp [S12.emptyPrimary] at h
  | some d => exact numbered_callerTree _ _ _ _

theorem numbered_joint (hread : I01.BlockReadoutBorel) (hcut : I01.ChartCutBorel)
    (hf : I01.FiniteFanRealization) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    {F : LocalReaders} {L : BlockLimits Ω} (hp : IsBlockExtraction p F L) (c : FiniteChartCode)
    (hc : c.Separable) (b : Fin c.blocks) (i : ℕ) :
    ∀ᵐ x ∂jointEnvelope p L c, Numbered (continuation c b i x) := by
  refine Measure.ae_sum_iff.2 fun bound => ?_
  have hset : {x : BlockJoint c | Numbered (continuation c b i x)} =
      ⋂ a, (fun x => continuation c b i x a) ⁻¹' numberSet a := by
    ext x; simp [numbered_iff]
  have hC : IsClosed {x : BlockJoint c | Numbered (continuation c b i x)} := by
    rw [hset]
    exact isClosed_iInter fun a => (isClosed_numberSet a).preimage
      ((continuous_apply a).comp (continuous_continuation c b i))
  have hm : MeasurableSet {x : BlockJoint c | Numbered (continuation c b i x)} := by
    rw [hset]
    exact MeasurableSet.iInter fun a =>
      ((measurable_pi_apply a).comp (measurable_continuation c b i)) (measurableSet_numberSet a)
  refine ae_iff.2 ((P1290.Gap2_of c).2 _ _ _ (hp.2.2.2.2.2 c bound).2.2.2.1 hC hm fun j => ?_)
  change ((finiteChartMeasure p c bound j).map (finiteJointAt p F c j))
    {x : BlockJoint c | Numbered (continuation c b i x)}ᶜ = 0
  rw [Measure.map_apply (P1289.FiniteReaders_of hread hcut hf Ω p F L hp c hc j) hm.compl]
  have he : finiteJointAt p F c j ⁻¹'
      {x : BlockJoint c | Numbered (continuation c b i x)}ᶜ = ∅ :=
    Set.eq_empty_of_forall_notMem fun z hz => hz (numbered_finite p F c b i j z)
  rw [he, measure_empty]

/-- The density statement for fresh entries, on the joint law. -/
theorem fresh_joint (hd : I01.L7_15_dense_actual) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} (hp : IsBlockExtraction p F L)
    (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) (i : ℕ) :
    ∀ᵐ x ∂jointEnvelope p L c, ((localInput c b x).2 i).1 = true → ∀ a, a ≠ [] →
      payloadTree (localInput c b x).1 i 0 a = continuation c b i x a := by
  refine Measure.ae_sum_iff.2 fun bound => ?_
  have hz := (ae_allCharts p c _).1 (hd Ω p F L hp c hc b) bound
  have hu : Measurable fun x : BlockJoint c => (localInput c b x).1 :=
    measurable_fst.comp (measurable_localInput c b)
  have he : Measurable fun x : BlockJoint c => ((localInput c b x).2 i).1 :=
    measurable_fst.comp ((measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_localInput c b)))
  have hm : MeasurableSet {x : BlockJoint c | ((localInput c b x).2 i).1 = true → ∀ a, a ≠ [] →
      payloadTree (localInput c b x).1 i 0 a = continuation c b i x a} := by
    have h1 : MeasurableSet {x : BlockJoint c | ((localInput c b x).2 i).1 = true} :=
      he (measurableSet_singleton true)
    have h2 : MeasurableSet {x : BlockJoint c | ∀ a, a ≠ [] →
        payloadTree (localInput c b x).1 i 0 a = continuation c b i x a} := by
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun a => ?_
      by_cases ha : a = []
      · simp [ha]
      · simp only [ne_eq, ha, not_false_eq_true, true_implies]
        exact measurableSet_eq_fun
          ((measurable_pi_apply a).comp ((measurable_pi_apply (Nat.pair i 0)).comp
            (measurable_snd.comp hu)))
          ((measurable_pi_apply a).comp (measurable_continuation c b i))
    exact h1.imp h2
  change ∀ᵐ x ∂(limitChartMeasure p c bound).map (limitJointAt p L c), _
  rw [ae_map_iff (measurable_limitJointAt p F L hp c).aemeasurable hm]
  filter_upwards [hz] with z h
  exact (h i).2

#print axioms numbered_joint
#print axioms fresh_joint
end CriticalFK.P1294

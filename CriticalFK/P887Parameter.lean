import CriticalFK.P563Axes
import CriticalFK.P1298Weak
import CriticalFK.P511Topology

/-! P887. The parameter S_b of an actual block is absolutely continuous with respect to the parameter of the
reference law: from the density of Lemma 7.16 in the limit. Paper pp. 123-125. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P887
open I01

/-- The parameter of block b under the completed reference is that of the reference sampler. -/
theorem completed_parameter (hB : BlockReadoutBorel) (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    (completedRecordLaw c P r).map (fun e => (e.2 b).1) = (referencePairLaw c b P (r b)).map Prod.fst := by
  have := fun b => P1298.blockLaw_probability c b P
  have := P562.blockSeedsLaw_probability
  have h1 := P1298.record_params hB c P r hr
  have hp : Measurable fun t : BlockAtoms c × (Fin c.blocks → BlockSeeds) => P1298.paramsOf c P t.1 :=
    (P1298.blocksOf_measurable hB c P r hr).fst
  have h2 := congrArg (fun m => m.map fun v : Fin c.blocks → BlockParameter => v b) h1
  rw [Measure.map_map (measurable_pi_apply b) (P1298.recordParams_continuous c).measurable,
    Measure.map_map (measurable_pi_apply b) hp] at h2
  refine Eq.trans h2 ?_
  have hm : Measurable fun a : BlockAtom c b => blockParameter a P := measurable_of_countable _
  have e1 : (P1298.blockTapeLaw c P).map (fun t => blockParameter (t.1 b) P) =
      (referenceBlockLaw c b P).map fun a => blockParameter a P := by
    have : (fun t : BlockAtoms c × (Fin c.blocks → BlockSeeds) => blockParameter (t.1 b) P) =
        (fun a => blockParameter a P) ∘ (fun a : BlockAtoms c => a b) ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map hm ((measurable_pi_apply b).comp measurable_fst),
      ← Measure.map_map (measurable_pi_apply b) measurable_fst]
    congr 1
    unfold P1298.blockTapeLaw
    rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact (measurePreserving_eval _ b).map_eq
  have e2 : (referencePairLaw c b P (r b)).map Prod.fst =
      (referenceBlockLaw c b P).map fun a => blockParameter a P := by
    unfold referencePairLaw augmentedReferenceLaw
    rw [Measure.map_map measurable_fst (hB.1 c b P (r b) (hr b))]
    have : (Prod.fst ∘ fun z : BlockAtom c b × BlockSeeds => (blockParameter z.1 P,blockPayload z.1 z.2 P (r b))) =
        (fun a => blockParameter a P) ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map hm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  rw [e2]
  exact e1

theorem parameter_ac (hB : BlockReadoutBorel) (h16 : L7_16_actual) (hcomplete : CompletionLimitExists)
    {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
    (hex : IsBlockExtraction p F L) {c : FiniteChartCode} (hc : c.Separable) (b : Fin c.blocks) (bound : ℕ) :
    (limitChartMeasure p c bound).map (fun z => scaleParameter c b (L.cut c z).1) ≪ (L.reference c b).map Prod.fst := by
  have hlarge : ∀ᶠ j in atTop, 1 < p.scale j :=
    (tendsto_atTop.1 hex.1.1.1 2).mono fun j hj => lt_of_lt_of_le (by norm_num) hj
  obtain ⟨n, hn⟩ := eventually_atTop.1 hlarge
  let q := P563.padPrimary p n
  let G : LocalReaders := fun j => F (max n j)
  have hq : IsBlockExtraction q G L := P563.blockExtraction_pad p F L n hex
  obtain ⟨N, hN⟩ := hcomplete Ω q G L hq c hc bound
  have hD := h16 Ω q G L hq c hc bound N hN (fun j => hn _ (le_max_left n j))
  obtain ⟨hs, -, -⟩ := hN.2.2.2.2.2
  have hcut : Measurable fun z => (L.cut c z).1 := (hex.2.2.2.2.1 c).fst
  have hz : Measurable fun z => ((L.cut c z).1, fun b => L.actual c b z) :=
    hcut.prodMk (measurable_pi_iff.2 (hex.2.2.2.1 c))
  -- the actual law, through the record
  have h1 := congrArg (fun m => m.map fun v : ChartScales × (Fin c.blocks → BlockParameter × BlockPayload) =>
    scaleParameter c b v.1) hN.2.2.2.1
  have hsc : Measurable fun v : ChartScales × (Fin c.blocks → BlockParameter × BlockPayload) =>
    scaleParameter c b v.1 := (hs b).comp measurable_fst
  rw [Measure.map_map hsc (measurable_fst.fst.prodMk measurable_snd), Measure.map_map hsc hz, P563.limitChartMeasure_pad] at h1
  have h1' : (limitChartMeasure p c bound).map (fun z => scaleParameter c b (L.cut c z).1) =
      N.actual.map fun e => scaleParameter c b e.1.1 := h1.symm
  have hac : N.actual ≪ N.reference := by
    rw [P563.completion_density q G c bound N hD]
    exact withDensity_absolutelyContinuous _ _
  have hb : Measurable fun e : ChartRecord c => (e.2 b).1 :=
    ((measurable_pi_apply b).comp measurable_snd).fst
  have hcb : Continuous fun e : ChartRecord c => (e.2 b).1 :=
    ((continuous_apply b).comp continuous_snd).fst
  have h2 : N.reference.map (fun e => scaleParameter c b e.1.1) = N.reference.map fun e => (e.2 b).1 := by
    refine Measure.map_congr ?_
    filter_upwards [hN.2.2.2.2.1] with e he using (he b).symm
  have h3 : N.reference.map (fun e => (e.2 b).1) = (L.reference c b).map Prod.fst := by
    have w1 := P1298.weak_map hN.2.1 _ hcb hb
    have w2 := P1298.weak_map (hq.2.2.1 c b).2 Prod.fst continuous_fst measurable_fst
    have e : (fun j => (completedRecordLaw c (q.scale j) (G j c)).map fun e => (e.2 b).1) =
        fun j => (referencePairLaw c b (q.scale j) (G j c b)).map Prod.fst :=
      funext fun j => completed_parameter hB c b _ _ fun b => hq.2.1.1 j c b
    rw [e] at w1
    exact P511.weak_unique w1 w2
  rw [h1', ← h3, ← h2]
  exact hac.map ((hs b).comp measurable_fst.fst)

end CriticalFK.P887

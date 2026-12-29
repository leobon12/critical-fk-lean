import CriticalFK.P967Query
import CriticalFK.P963
import CriticalFK.P551Finite

/-! P967: the trees of the kept disks from the query statement, the laws of the disks and the
tightness of the base (which bounds the perimeters). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P967
open I01

/-- The disk with number `i` of a reference block is critical given the perimeters, with a fresh tape. -/
def ReferenceDisks : Prop :=
  ∀ (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ), 0 < P → ∀ (i K : ℕ)
    (A : Set S48.FanInput), MeasurableSet A → ∀ t : ℝ≥0∞, (∀ n ≤ K, S48.fanLaw n A ≤ t) →
      augmentedReferenceLaw c b P {z | (blockDiskAt z.1 i).1.1 ≤ K ∧
        ((blockDiskAt z.1 i).1,z.2 i) ∈ A} ≤ t

/-- The disk with number `i` of an actual block, with the seeds of the map inside of it, is
dominated by critical disks of its perimeter with fresh tapes. -/
def PayloadDisks : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    ∀ (c : FiniteChartCode) (bound : ℕ) (b : Fin c.blocks) (i : ℕ) (K : ℝ) (η : ℝ≥0∞), 0 < η →
      ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ᶠ j in atTop, ∀ A : Set S48.FanInput, MeasurableSet A →
        ∀ t : ℝ≥0∞, (∀ n : ℕ, (n:ℝ) ≤ K * p.scale j → S48.fanLaw n A ≤ t) →
        finiteChartMeasure p c bound j {z |
          ((blockDiskAt (actualBlockAtom c b (p.finite j z.1) (p.scale j) z.2) i).1.1 : ℝ) ≤
            K * p.scale j ∧
          ((blockDiskAt (actualBlockAtom c b (p.finite j z.1) (p.scale j) z.2) i).1,
            actualBlockSeeds c b (p.finite j z.1) (p.scale j) z.2 i) ∈ A} ≤ η + C * t

theorem fan_borel : P551.SeededFanBorel := P962.Gap1_of
theorem readout_borel : I01.BlockReadoutBorel := P551.blockReadout_of_core fan_borel P963.Gap2_of
theorem cut_borel : I01.ChartCutBorel := P551.chartCut_of_core fan_borel P963.Gap2_of

theorem diskTree_measurable (P unit : ℝ) (k : ℕ) :
    Measurable fun x : S48.FanInput => diskTree x.1 x.2 P unit k := by
  refine measurable_from_prod_countable_right fun D => ?_
  cases k with
  | zero => exact P551.diskFreshTree_measurable fan_borel D.2 P unit
  | succ j => exact P551.diskQueryTree_measurable fan_borel D.2 P unit _

theorem badPath_measurable (P unit : ℝ) (k : ℕ) (a : S12.Address) {S : Set S12.SidePath}
    (hS : IsCompact S) :
    MeasurableSet {x : S48.FanInput | nodePath (diskTree x.1 x.2 P unit k a) ∉ S} :=
  (nodePath_continuous.measurable.comp ((measurable_pi_apply a).comp
    (diskTree_measurable P unit k))) hS.isClosed.isOpen_compl.measurableSet

/-- A tight image has a bounded continuous coordinate. -/
theorem coordinate_bounded {X E : Type} [MeasurableSpace X] [TopologicalSpace E]
    [MeasurableSpace E] (μ : ℕ → Measure X) (g : ℕ → X → E) (hg : ∀ j, Measurable (g j))
    (h : IsTightMeasureSet (range fun j => (μ j).map (g j))) (f : E → ℝ) (hf : Continuous f)
    (η : ℝ≥0∞) (hη : 0 < η) : ∃ K : ℕ, ∀ j, μ j {x | ¬ f (g j x) ≤ K} ≤ η := by
  obtain ⟨S, hS, h1⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h η hη
  obtain ⟨B, hB⟩ := (hS.image hf).bddAbove
  obtain ⟨K, hK⟩ := exists_nat_ge B
  refine ⟨K, fun j => ?_⟩
  refine (measure_mono fun x hx => ?_).trans
    ((Measure.le_map_apply (hg j).aemeasurable Sᶜ).trans (h1 _ ⟨j, rfl⟩))
  exact fun hs => hx ((hB ⟨_, hs, rfl⟩).trans hK)

/-- The readers which read nothing. -/
def zeroReaders : LocalReaders := fun _ _ _ _ _ => 0
theorem zeroReaders_borel : zeroReaders.Borel := fun _ _ _ => measurable_const

theorem referenceBase_measurable : Measurable P551.referenceBase :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

theorem ReferencePaths_of (hq : QueryPaths) (hd : ReferenceDisks) (hb : P551.ReferenceBaseTight) :
    ReferencePaths := by
  intro P hP hl c b i k a η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have hm : ∀ j, Measurable fun z : BlockAtom c b × BlockSeeds =>
      (blockParameter z.1 (P j),blockPayload z.1 z.2 (P j) (zeroReaders j c b)) := fun j =>
    P551.referenceReadout_measurable fan_borel c b (P j) _ (zeroReaders_borel j c b)
  have ht := hb P hP hl zeroReaders zeroReaders_borel c b
  simp only [referencePairLaw, Measure.map_map referenceBase_measurable (hm _)] at ht
  obtain ⟨K, hK⟩ := coordinate_bounded _ _ (fun j => referenceBase_measurable.comp (hm j)) ht
    (fun e => (e.2 i).2.2.1 3) (by fun_prop) (η/2) hη2
  obtain ⟨S, hS, h1⟩ := hq P hP hl K k a (η/2) hη2
  refine ⟨S, hS, h1.mono fun j hj => ?_⟩
  have h2 := hd c b (P j) (hP j) i ⌊K * P j⌋₊ _
    (badPath_measurable (P j) (pairAreaUnit (P j)) k a hS) (η/2) fun n hn =>
      hj n ((Nat.le_floor_iff (by have := hP j; positivity)).1 hn)
  refine (measure_mono (t := _ ∪ _) fun z hz => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (hK j) h2).trans (ENNReal.add_halves η).le))
  by_cases hs : ((blockDiskAt z.1 i).1.1 : ℝ) / P j ≤ K
  · exact Or.inr ⟨Nat.le_floor ((div_le_iff₀ (hP j)).1 hs), hz⟩
  · exact Or.inl hs

theorem PayloadPaths_of (hq : QueryPaths) (hd : PayloadDisks) (hb : P551.ActualBaseTight) :
    PayloadPaths := by
  intro Ω _ p hp c bound b i k a η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have hη4 : 0 < η / 2 / 2 := ENNReal.half_pos hη2.ne'
  have hP : ∀ j, 0 < p.scale j := fun j => (hp.1.2.1 j).1
  have hm := fun j => P551.finiteJointAt_measurable P505.FiniteFanRealization_of readout_borel
    cut_borel p hp zeroReaders zeroReaders_borel c j
  have hbm : Measurable (P551.actualBase c) := (actualBase_continuous c).measurable
  have ht := hb Ω p zeroReaders zeroReaders_borel hp c bound
  have e : ∀ j, (finiteChartJoint p zeroReaders c bound j).map (P551.actualBase c) =
      (finiteChartMeasure p c bound j).map (P551.actualBase c ∘ finiteJointAt p zeroReaders c j) :=
    fun j => Measure.map_map hbm (hm j)
  simp only [e] at ht
  obtain ⟨K, hK⟩ := coordinate_bounded _ _ (fun j => hbm.comp (hm j)) ht
    (fun e => ((e.1 b).2 i).2.2.1 3) (by fun_prop) (η/2) hη2
  obtain ⟨C, hC, h2⟩ := hd Ω p hp c bound b i K (η/2/2) hη4
  have hθ : 0 < η / 2 / 2 / (C+1) := ENNReal.div_pos hη4.ne' (by finiteness)
  obtain ⟨S, hS, h1⟩ := hq p.scale hP hp.1.1 K k a _ hθ
  refine ⟨S, hS, ?_⟩
  filter_upwards [h1, h2] with j g1 g2
  have g3 := g2 _ (badPath_measurable (p.scale j) (pairAreaUnit (p.scale j)) k a hS) _ g1
  have g4 : C * (η / 2 / 2 / (C+1)) ≤ η / 2 / 2 := by
    calc _ ≤ (C+1) * (η / 2 / 2 / (C+1)) := by gcongr; exact le_self_add
      _ = _ := ENNReal.mul_div_cancel (by positivity) (by finiteness)
  have g5 := g3.trans ((add_le_add le_rfl g4).trans (ENNReal.add_halves (η/2)).le)
  refine (measure_mono (t := _ ∪ _) fun z hz => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add (hK j) g5).trans (ENNReal.add_halves η).le))
  by_cases hs : ((blockDiskAt (actualBlockAtom c b (p.finite j z.1) (p.scale j) z.2) i).1.1 : ℝ) /
      p.scale j ≤ K
  · exact Or.inr ⟨(div_le_iff₀ (hP j)).1 hs, hz⟩
  · exact Or.inl hs

end CriticalFK.P967

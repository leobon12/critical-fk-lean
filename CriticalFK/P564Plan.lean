import CriticalFK.P564Joint
import CriticalFK.P564Keys
import CriticalFK.P564Tapes
import CriticalFK.P564Tests
import CriticalFK.P562Scales

/-! U7.4 nuisance, `I01.U7_4_nuisance_actual`, from four Borel statements of the map and five
independent facts about the finite maps. Proved here and in the files `P564*`: the raw key,
the tapes of all disks and the canonical trees are Borel; header law and canonical kernel give the limit law of the
rest along valid keys (`along`); fresh tapes give the independence of the payloads; the kernel of
the scales and the disintegration (`disintegrate`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P564
open I01

/-- TYPICAL KEYS. They carry almost all mass. For given perimeter k the other side of an exposed
ring is k plus a sum with exponential tails, so a discrepancy above P^(3/4) has probability at
most exp(-c sqrt P); there are at most C P log P steps and C P edges up to small mass, because
the limit scales are finite; the central ring lies in `S03.centralWindow`. Use the kernels
`S03.L3_2`, `S03.E3_3`, `S08.E5_1` and the geometric runs of `P529*.lean` and `P309*.lean`. -/
def Gap1 : Prop :=
  OnBlockCharts fun p _ _ c => ∀ bound, Tendsto (fun j => finiteChartMeasure p c bound j
    {z | ¬ KeyTypical c (p.scale j) (finiteKey p c j z)}) atTop (𝓝 0)

/-- TRANSPORT. The interpreter `callerTree`, started in the original map at the entry of a disk,
makes the same steps as in the sphere of `joinedDisk` with the localized tape: `callerTrace`,
`detachedCaller` and `callerNode` read only darts of the disk, births inside of it and loops
inside of it (`localizedDiskSeeds`, `translatedBirth`, `translatedLoop`); signs, direction and
labels at the entry are in the mode (`entryCaller`, `entryTape`). This is an identity unless the
disk has perimeter 0, two births have one key, or an entry is a survivor behind its target; each
exception has vanishing probability for a supported s. Compare `P551*.lean`. -/
def Gap2 : Prop :=
  OnBlockCharts fun p _ L c => ∀ bound, ∃ supported : Set ChartScales,
    (∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), s ∈ supported) ∧
    ∀ s ∈ supported, Transport p c bound s

/-- FRESH TAPES. Spatial Markov property at one raw key. Key and chart event read the peeled steps,
the kept fillings as unlabelled data and the marks. By the exact weights (`S03.L3_2`, `S03.E3_3`,
`S08.E5_1`) the unexplored fillings of the nuisance entries are independent critical disks given
their perimeters; `PiecesDisjoint` says that no two pieces own one dart or one triangle, so births
and loops inside of different disks have different names and the seeds are independent of each
other and of the modes. The error is the mass where two names agree or a seed is 0. Use the tape
lemmas `P562Records.lean`, `P563*.lean`. -/
def Gap3 : Prop :=
  OnBlockCharts fun p _ L c => ∀ bound, ∃ supported : Set ChartScales,
    (∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), s ∈ supported) ∧
    ∀ s ∈ supported, FreshTapes p c bound s

/-- ENTRY DATA. Modes, perimeters over P and label arcs of all entries have one limit law q, which
depends on the limit scales s only and has regular values. Supported: the jumps of each sweep
path are distinct and no designated jump is at its cutoff. Then ranks, perimeters and positions of
the entries converge because the paths converge (`KeyTypical` makes the two sides of a ring equal in
the limit). The labels of an inherited pool are uniform points of the old rim given the route,
moved by the step maps, so they are dense in one arc; the directions are fair coins of loops. No
tree is read here. Use `S09.P5_17`, `S03.U3_fresh` and `P309*.lean`. -/
def Gap4 : Prop :=
  OnBlockCharts fun p _ L c => ∀ bound, ∃ supported : Set ChartScales,
    (∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), s ∈ supported) ∧
    ∀ s ∈ supported, ∃ q : Measure ScaledHeader, IsProbabilityMeasure q ∧
      (∀ᵐ h ∂q, RegularHeader h) ∧ ∀ a, AlongKeys p c bound s a → HeaderLimit p c bound a q

/-- CANONICAL TREES. Only fresh critical disks with a fresh tape: no map, no chart, no
conditioning. If P goes to infinity and the scaled entry data converge to regular data h, the trees
of finitely many entries converge in law to Θ h. The entries are independent, so one disk suffices:
its perimeter over P converges to a positive number and its labels converge. Use `S08.P5_11` (routes
to several targets), `S09.P5_17` (labels and detached disks), `S03.E3_7` (areas). A child has a label
as soon as it meets the arc, and none if it does not, hence the arc ends in `EntryExtra`. At data
which are not regular choose Θ at a nearby regular point. -/
def Gap5 : Prop :=
  ∃ Θ : Kernel ScaledHeader TreeArray, IsMarkovKernel Θ ∧ CanonicalLimit Θ

/-- FAIR KEYS. They carry almost all mass. Proved in `P2120Fair.lean` (`P2120.Gap6_of`). -/
def Gap6 : Prop :=
  OnBlockCharts fun p _ _ c => ∀ bound, Tendsto (fun j => finiteChartMeasure p c bound j
    {z | ¬ FairKey p c bound j (finiteKey p c j z)}) atTop (𝓝 0)

theorem U7_4_nuisance_actual_of_gaps (hf : CriticalFK.I01.FiniteFanRealization)
    (hr : CriticalFK.I01.BlockReadoutBorel) (hcb : CriticalFK.I01.ChartCutBorel)
    (hmf : CriticalFK.I01.ChartMarkingFinite)
    (g1 : CriticalFK.P564.Gap1) (g2 : CriticalFK.P564.Gap2) (g3 : CriticalFK.P564.Gap3)
    (g4 : CriticalFK.P564.Gap4) (g5 : CriticalFK.P564.Gap5) (g6 : CriticalFK.P564.Gap6) :
    CriticalFK.I01.U7_4_nuisance_actual := by
  intro Ω _ p F L h c hc bound
  obtain ⟨_, _, _⟩ := good_scales
  obtain ⟨_, _, _⟩ := good_rest
  obtain ⟨_, _, _⟩ := good_payloads c.blocks
  obtain ⟨s3, hs3, ht⟩ := g2 Ω p F L h c hc bound
  obtain ⟨s4, hs4, hF⟩ := g3 Ω p F L h c hc bound
  obtain ⟨s5, hs5, hq⟩ := g4 Ω p F L h c hc bound
  obtain ⟨Θ, hΘp, hΘl⟩ := g5
  have hb : ∀ j, Measurable (blockTapes p c j) ∧ Measurable (headerAt p c j) ∧
      Measurable (tapeOfEntry p c j) := fun j =>
    ⟨blockTapes_measurable (h.1.1.2.1 j).2.1 c, headerAt_measurable hcb (h.1.1.2.1 j).2.1 c,
      tapeOfEntry_measurable (h.1.1.2.1 j).2.1 c⟩
  have hjoint : ∀ j, Measurable (finiteJointAt p F c j) := fun j =>
    finiteJoint_measurable (h.1.1.2.1 j).2.1 (h.1.1.2.1 j).1 hf hr hcb h.2.1.1
  have hkey : ∀ j, Measurable (finiteKey p c j) := fun j =>
    finiteKey_measurable (h.1.1.2.1 j).2.1
  obtain ⟨-, hfinL, hfin, hweak, -⟩ := h.2.2.2.2.2 c bound
  let μ := finiteChartMeasure p c bound
  let ν := limitChartMeasure p c bound
  have hcut := h.2.2.2.2.1 c
  have hact := h.2.2.2.1 c
  have hread : ∀ j, Measurable fun z => (finiteRead p F c j z, finiteRest p c j z) := fun j =>
    (splitJoint_measurable c).comp (hjoint j)
  have hrest : ∀ j, Measurable (finiteRest p c j) := fun j =>
    (measurable_snd.comp (splitJoint_measurable c)).comp (hjoint j)
  have hlimM : Measurable fun z => (((L.cut c z).1, fun b => (L.actual c b z).2),
      (outsideOf c (L.cut c z)).2) :=
    ((measurable_fst.comp hcut).prodMk (measurable_pi_iff.2 fun b =>
      measurable_snd.comp (hact b))).prodMk (measurable_snd.comp ((measurable_outsideOf c).comp hcut))
  let J := ν.map fun z => (((L.cut c z).1, fun b => (L.actual c b z).2),
      (outsideOf c (L.cut c z)).2)
  have hJfin : IsFiniteMeasure J := Measure.isFiniteMeasure_map _ _
  have hJ : S03.WeakLimit (fun j => (μ j).map fun z =>
      (finiteRead p F c j z, finiteRest p c j z)) J := by
    refine ⟨fun j => have := hfin j; Measure.isFiniteMeasure_map _ _, hJfin, fun f => ?_⟩
    have hsc := splitJoint_continuous c
    have hsm := splitJoint_measurable c
    have ht := hweak.2.2 (f.compContinuous ⟨splitJoint c, hsc⟩)
    have htree : Measurable fun ω => (p.limit ω).tree := h.1.1.2.2.1.2.1
    have hjL : Measurable fun z : Ω × MosaicMarks =>
        ((p.limit z.1).tree, (fun b => L.actual c b z), L.cut c z) :=
      (htree.comp measurable_fst).prodMk ((measurable_pi_iff.2 hact).prodMk hcut)
    have mfs : Measurable fun e : BlockJoint c => f (splitJoint c e) :=
      f.continuous.measurable.comp hsm
    have e1 : ∫ e, f e ∂J = ∫ e, f (splitJoint c e) ∂limitChartJoint p L c bound :=
      (integral_map hlimM.aemeasurable f.continuous.measurable.aestronglyMeasurable).trans
        (integral_map hjL.aemeasurable mfs.aestronglyMeasurable).symm
    have e2 : ∀ j, ∫ e, f e ∂((μ j).map fun z => (finiteRead p F c j z, finiteRest p c j z)) =
        ∫ e, f (splitJoint c e) ∂finiteChartJoint p F c bound j := by
      intro j
      rw [integral_map (hread j).aemeasurable f.continuous.measurable.aestronglyMeasurable]
      exact (integral_map (hjoint j).aemeasurable mfs.aestronglyMeasurable).symm
    rw [e1]
    exact ht.congr fun j => (e2 j).symm
  have hmap : J.fst.fst = ν.map fun z => (L.cut c z).1 := by
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst measurable_fst,
      Measure.map_map (measurable_fst.comp measurable_fst) hlimM]
    rfl
  have hσ : ∀ j, ∀ᵐ z ∂μ j, (finiteRead p F c j z).1 =
      keyScales c (p.scale j) (finiteKey p c j z) := fun j =>
    (ae_restrict_mem₀ (hmf Ω p h.1 c bound j).1).mono fun z hz =>
      (P562.KeyScalesExact_of c _ _ _ hc hz.2).symm
  have hzero : ∀ j, ∀ᵐ z ∂μ j, μ j {w | finiteKey p c j w = finiteKey p c j z} ≠ 0 := by
    intro j
    have hall : ∀ k : RawChartKey c, ∀ᵐ z ∂μ j, finiteKey p c j z = k →
        μ j {w | finiteKey p c j w = k} ≠ 0 := by
      intro k
      by_cases hk : μ j {w | finiteKey p c j w = k} = 0
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hk] with z hz hz'
        exact absurd hz' hz
      · exact .of_forall fun _ _ => hk
    exact (ae_all_iff.2 hall).mono fun z hz => hz _ rfl
  have hV : Tendsto (fun j => μ j {z | ¬ ValidKey p c bound j (finiteKey p c j z)}) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (g1 Ω p F L h c hc bound).add (g6 Ω p F L h c hc bound)) (fun _ => zero_le) fun j => ?_
    refine (measure_mono_ae ?_).trans (measure_union_le _ _)
    filter_upwards [hzero j] with z hz hv
    by_contra hn
    rw [mem_union, not_or] at hn
    exact hv ⟨hz, not_not.1 hn.1, not_not.1 hn.2⟩
  have hlaw : ∀ j k, finiteRestLaw p c bound j k univ ≤ 1 := by
    intro j k
    have := hfin j
    rw [finiteRestLaw, Measure.map_apply (hrest j) .univ, preimage_univ]
    by_cases hk : μ j {z | finiteKey p c j z = k} = 0
    · rw [cond_eq_zero_of_meas_eq_zero hk]
      simp
    · have := cond_isProbabilityMeasure hk
      exact prob_le_one
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric ChartScales
  have : MeasurableSingletonClass (BlockAtoms c) := Pi.instMeasurableSingletonClass
  have : MeasurableSingletonClass (RawChartKey c) := Prod.instMeasurableSingletonClass
  have : DiscreteMeasurableSpace (RawChartKey c) :=
    MeasurableSingletonClass.toDiscreteMeasurableSpace
  have hreadM : ∀ j, Measurable (finiteRead p F c j) := fun j => measurable_fst.comp (hread j)
  let supp : Set ChartScales := s3 ∩ s4 ∩ s5
  have hsupp : ∀ᵐ s ∂J.fst.fst, s ∈ supp := by
    rw [hmap]
    filter_upwards [hs3, hs4, hs5] with s a b d
    exact ⟨⟨a,b⟩,d⟩
  have hlim : ∀ s ∈ supp, ∃ q : Measure OutsideRest, IsProbabilityMeasure q ∧
      ∀ a : ℕ → RawChartKey c, (∀ᶠ j in atTop, ValidKey p c bound j (a j)) →
        Tendsto (fun j => keyScales c (p.scale j) (a j)) atTop (𝓝 s) →
        ∀ ψ : OutsideRest →ᵇ ℝ,
          Tendsto (fun j => ∫ n, ψ n ∂finiteRestLaw p c bound j (a j)) atTop (𝓝 (∫ n, ψ n ∂q)) := by
    rintro s ⟨⟨a3,a4⟩,a5⟩
    obtain ⟨q, hqp, hreg, hql⟩ := hq s a5
    refine ⟨(q ⊗ₘ Θ).map rebuild, ⟨by
      rw [Measure.map_apply rebuild_measurable .univ, preimage_univ]; exact measure_univ⟩, ?_⟩
    intro a hv hs ψ
    refine ((along h.1.1.1 hfin (fun j => (hb j).1) (fun j => (hb j).2.1) (fun j => (hb j).2.2) hrest
      (ht s a3) (hF s a4) hqp hreg hΘp hΘl ⟨hv,hs⟩ (hql a ⟨hv,hs⟩) ψ).1).congr fun j => ?_
    exact (integral_map (hrest j).aemeasurable
      ψ.continuous.measurable.aestronglyMeasurable).symm
  have hind : ∀ (φ : (ChartScales × (Fin c.blocks → BlockPayload)) →ᵇ ℝ) (ψ : OutsideRest →ᵇ ℝ),
      Tendsto (fun j => ∫ z, φ (finiteRead p F c j z) *
        (ψ (finiteRest p c j z) - ∫ n, ψ n ∂finiteRestLaw p c bound j (finiteKey p c j z)) ∂μ j)
          atTop (𝓝 0) := by
    intro φ ψ
    refine independent (μ := μ) (key := finiteKey p c)
      (σ := fun j k => keyScales c (p.scale j) k) (V := ValidKey p c bound)
      (read := finiteRead p F c) (rest := finiteRest p c) (J := J) hfin hkey hreadM hrest
      hJ hσ hV φ ψ ?_
    filter_upwards [hsupp] with s hs a hv has
    obtain ⟨⟨a3,a4⟩,a5⟩ := hs
    obtain ⟨q, hqp, hreg, hql⟩ := hq s a5
    have h1 := (along h.1.1.1 hfin (fun j => (hb j).1) (fun j => (hb j).2.1) (fun j => (hb j).2.2) hrest
      (ht s a3) (hF s a4) hqp hreg hΘp hΘl ⟨hv,has⟩ (hql a ⟨hv,has⟩) ψ).2
      (fun j w => φ (keptRead c (p.scale j) (F j c) (a j) w)) ‖φ‖
      (fun j => φ.continuous.measurable.comp
        (keptRead_measurable hr c (p.scale j) (F j c) (h.2.1.1 j c) (a j)))
      (fun j w => φ.norm_coe_le_norm _)
    refine h1.congr fun j => ?_
    have hae : ∀ᵐ z ∂givenKey p c bound j (a j),
        φ (keptRead c (p.scale j) (F j c) (a j) (blockTapes p c j z)) =
          φ (finiteRead p F c j z) := by
      have e1 : ∀ᵐ z ∂givenKey p c bound j (a j), finiteKey p c j z = a j :=
        ae_cond_mem (hkey j (measurableSet_singleton _))
      have e2 : ∀ᵐ z ∂givenKey p c bound j (a j), (finiteRead p F c j z).1 =
          keyScales c (p.scale j) (finiteKey p c j z) :=
        cond_absolutelyContinuous.ae_le (hσ j)
      filter_upwards [e1, e2] with z h1 h2
      refine congrArg φ (Prod.ext ?_ ?_)
      · rw [h2, h1]; rfl
      · rw [← h1]; rfl
    have e3 := integral_congr_ae hae
    have e4 : ∫ z, φ (keptRead c (p.scale j) (F j c) (a j) (blockTapes p c j z)) *
        ψ (finiteRest p c j z) ∂givenKey p c bound j (a j) =
        ∫ z, φ (finiteRead p F c j z) * ψ (finiteRest p c j z) ∂givenKey p c bound j (a j) :=
      integral_congr_ae (hae.mono fun z hz => by simp only [hz])
    rw [e3, e4]
    rfl
  obtain ⟨B, hB, Q, hQ, hQl, hdis⟩ := disintegrate (μ := μ) (key := finiteKey p c)
    (σ := fun j k => keyScales c (p.scale j) k) (V := ValidKey p c bound)
    (read := finiteRead p F c) (rest := finiteRest p c) (J := J) hfin hkey
    (fun j => (hread j).aemeasurable) hJ hσ hV (finiteRestLaw p c bound) hlaw
    (supp := supp) hsupp hlim hind
  rw [hmap] at hB
  refine ⟨B, ae_of_ae_map (measurable_fst.comp hcut).aemeasurable hB, Q, hQ, ?_, hdis⟩
  intro a u s hs hv ha
  exact ⟨fun j => ⟨(hlaw j (a j)).trans_lt ENNReal.one_lt_top⟩, inferInstance,
    hQl s hs a (.of_forall hv) ha⟩

#print axioms U7_4_nuisance_actual_of_gaps
end CriticalFK.P564

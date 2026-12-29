import CriticalFK.P559PlanDefs

/-! Eight independent obligations for actual continuation projections.
The gap statements are closed. Their named inputs are earlier skeleton steps;
none assumes the conclusion it is intended to prove. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P559
open I01

/-- Localize the finite
entry to its disk and its two targets using I01DefsDiskQueries/ChartCuts.
Apply S08.P5_11's finite route couplings and I01.L7_2_joint_of_extraction;
strict stack comparisons give the eventual Boolean test. Birth keys align
fresh sources. Only compatible queries are tested: nothing is said about two
different sources in one map (pp. 74, 122). Include the finite Borel reader lemmas. -/
def Gap1 : Prop :=
  S08.P5_11 → I01.L7_15_birth_keys_actual → I01.FiniteFanRealization →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L →
    ∀ c, c.Separable → (∀ j, Measurable (finiteJointAt p F c j)) ∧
      ∀ (b : Fin c.blocks) bound n,
        TestCouplings (emptyJoint c) (finiteChartJoint p F c bound)
          (limitChartJoint p L c bound)
          (fun x => jointCompatible c b n x ∧ jointStrict c b n x) (jointPrefix c b n)

/-- Establish the Polish
product topology and its Borel sigma algebra (I01StandardPaths; do not
replace J1 by an arbitrary standard-Borel topology). For the first clause,
compact inner approximation and the coupling give open neighbourhoods with
small bad mass; a subsequence contradiction makes the estimate eventual.
For the second use FiniteMeasure Portmanteau on the open complement. -/
def Gap2 : Prop :=
  ∀ c : FiniteChartCode,
    (∀ (μ : ℕ → Measure (BlockJoint c)) (ν : Measure (BlockJoint c))
      (S : BlockJoint c → Prop) (B : BlockJoint c → Bool),
      S03.WeakLimit μ ν → TestCouplings (emptyJoint c) μ ν S B →
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ G : Set (BlockJoint c),
        IsOpen G ∧ MeasurableSet G ∧ ν {x | S x ∧ x ∉ G} ≤ ε ∧
          ∀ᶠ j in atTop, μ j {x | x ∈ G ∧ B x = false} ≤ ε) ∧
    (∀ (μ : ℕ → Measure (BlockJoint c)) (ν : Measure (BlockJoint c))
      (C : Set (BlockJoint c)), S03.WeakLimit μ ν →
      IsClosed C → MeasurableSet C → (∀ j, μ j Cᶜ = 0) → ν Cᶜ = 0)

/-- P5.11 strict
swallowing gives room around the actual target up to a preterminal horizon.
All rational subinterval queries from active slot zero then share a longer
prefix, not merely one selected query. Pass finite matched histories to
ActualBlockLimits using S09.P5_17; avoid thresholds and empty-interval
endpoints. The final rational choice is already rational_query_window. -/
def Gap3 : Prop :=
  S08.P5_11 → S09.P5_17 → I01.L7_15_birth_keys_actual → I01.FiniteFanRealization →
  OnBlockCharts fun p _ L c => ∀ b, ∀ᵐ z ∂allChartMeasure p c, ∀ i,
    ((L.cut c z).2.1 (some b) i).1 = false →
    ∀ t : ℚ, ENNReal.ofReal t < rootDuration ((L.cut c z).2.2 (some b) i) →
      ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧
        ∀ l r : ℚ, u < (l : ℝ) → l < r → (r : ℝ) < v →
          strictPrefix L c b z
            (Encodable.encode ((i, windowsCode [(l,r)] + 1,t) : PrefixTest))

/-- Transport
localizedDiskSeeds through joinedDisk, then induct through descendCaller.
Physical birth keys and ranked children agree; discard only the root's
outside sign bits. Prove the closed, measurable equalizer below and its
finite-law support. The limit transfer is supplied separately by Gap2,
so this task requires no limiting selector or target-density theorem. -/
def Gap4 : Prop :=
  I01.FiniteFanRealization → I01.L7_15_birth_keys_actual →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ c, c.Separable → ∀ b,
    let C : Set (BlockJoint c) := {x | ∀ i, (x.2.2.2.1 (some b) i).1 = true →
      ∀ a, a ≠ [] → payloadTree (x.2.1 b).2 i 0 a = continuation c b i x a}
    IsClosed C ∧ MeasurableSet C ∧
      ∀ bound j, finiteChartJoint p F c bound j Cᶜ = 0

/-- Root determination in two locally identical copies, estimated 350--550
lines. Use the open-prefix tests and entry labels to identify the root path,
source, terminal time and label order. Fresh roots use query zero with the
outside sign correction. I01DefsFan.callerNode lists every coordinate;
nodeShape deliberately retains duration and absence. Apply the result to
arbitrary local joinings, not just the diagonal or a product joining. -/
def Gap5 : Prop :=
  I01.L7_15_stabilization_actual → I01.L7_15_dense_actual → S09.P5_17 →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ c, c.Separable → ∀ b i,
    ∀ μ : Measure (BlockJoint c), IsProbabilityMeasure μ → μ ≪ jointEnvelope p L c →
      ∀ ρ, LocalJoining μ (localInput c b) ρ →
        ∀ᵐ v ∂ρ, nodeShape (continuation c b i v.1 []) =
          nodeShape (continuation c b i v.2 [])

/-- Induct over a finite
address, using matched jumps and the transmitted-interval/fresh restart rule
in I01DefsFan. Rank macroscopic children only after matching their births;
strict prefixes determine the same children and inherited labels in both
copies. This is the nonroot shape assertion, independent of Gap5 and of
volume reconstruction; no conditional independence of fillings is used. -/
def Gap6 : Prop :=
  I01.L7_15_stabilization_actual → I01.L7_15_dense_actual → S09.P5_17 →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ c, c.Separable → ∀ b i,
    ∀ μ : Measure (BlockJoint c), IsProbabilityMeasure μ → μ ≪ jointEnvelope p L c →
      ∀ ρ, LocalJoining μ (localInput c b) ρ →
        ∀ᵐ v ∂ρ, ∀ a, a ≠ [] → nodeShape (continuation c b i v.1 a) =
          nodeShape (continuation c b i v.2 a)

/-- Match the positive-margin
fresh cells seen by compatible queries (S09.P5_17, P186Area/P186Joint).
Their areas are in the common payload. L7_15_volume_actual removes the
unseen remainder by countable additivity. Localize finite total area before
taking tails. Prove this for every address, including the root and absent
nodes; it is independent of the shape equality in Gap5/Gap6. -/
def Gap7 : Prop :=
  I01.L7_15_stabilization_actual → I01.L7_15_dense_actual →
  I01.L7_15_volume_actual → S09.P5_17 →
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L → ∀ c, c.Separable → ∀ b i,
    ∀ μ : Measure (BlockJoint c), IsProbabilityMeasure μ → μ ≪ jointEnvelope p L c →
      ∀ ρ, LocalJoining μ (localInput c b) ρ →
        ∀ᵐ v ∂ρ, ∀ a, nodeArea (continuation c b i v.1 a) =
          nodeArea (continuation c b i v.2 a)

/-- Replace the sum of finite measures by an equivalent probability measure.
Disintegrate given obs and form two conditionally independent copies; the
hypothesis makes the output kernel Dirac. Read its atom measurably, with a
Borel fallback. Use Mathlib.Probability.Kernel.Disintegration and the factor
machinery of IGBlueprint.Lib.N7_4PrefixTower / P207MeasurableRecovery.
Equivalence of measures gives the SAME map for every bound. -/
def Gap8 : Prop :=
  ∀ (X Y Z : Type) [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [StandardBorelSpace X] [StandardBorelSpace Y] [StandardBorelSpace Z] [Nonempty Z]
    (μ : ℕ → Measure X) (obs : X → Y) (out : X → Z),
    (∀ n, IsFiniteMeasure (μ n)) → Measurable obs → Measurable out →
    (∀ ν : Measure X, IsProbabilityMeasure ν → ν ≪ Measure.sum μ →
      ∀ ρ, LocalJoining ν obs ρ → ∀ᵐ v ∂ρ, out v.1 = out v.2) →
    ∃ g : Y → Z, Measurable g ∧ ∀ n, ∀ᵐ x ∂μ n, g (obs x) = out x

theorem L7_15_stabilization_actual_plan (h1 : Gap1) (h2 : Gap2)
    (hr : S08.P5_11) (hb : I01.L7_15_birth_keys_actual)
    (hf : I01.FiniteFanRealization) : I01.L7_15_stabilization_actual := by
  intro Ω _ p F L hp c hc b bound n ε hε
  obtain ⟨hm, ht⟩ := h1 hr hb hf Ω p F L hp c hc
  have hs := ht b bound n
  obtain ⟨G,hG,hGm,hlim,hfin⟩ := (h2 c).1 _ _ _ _
    (hp.2.2.2.2.2 c bound).2.2.2.1 hs ε hε
  refine ⟨G,hG,?_,?_⟩
  · have hset : MeasurableSet {x | (jointCompatible c b n x ∧ jointStrict c b n x) ∧ x ∉ G} :=
      hs.1.inter hGm.compl
    change ((limitChartMeasure p c bound).map (limitJointAt p L c))
      {x | (jointCompatible c b n x ∧ jointStrict c b n x) ∧ x ∉ G} ≤ ε at hlim
    rw [Measure.map_apply (measurable_limitJointAt p F L hp c) hset] at hlim
    refine le_trans (measure_mono ?_) hlim
    rintro z ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩
  · have hset : MeasurableSet {x | x ∈ G ∧ jointPrefix c b n x = false} :=
      hGm.inter (hs.2.1 (measurableSet_singleton false))
    filter_upwards [hfin] with j hj
    change ((finiteChartMeasure p c bound j).map (finiteJointAt p F c j))
      {x | x ∈ G ∧ jointPrefix c b n x = false} ≤ ε at hj
    rw [Measure.map_apply (hm j) hset] at hj
    exact hj

theorem L7_15_dense_actual_plan (h2 : Gap2) (h3 : Gap3) (h4 : Gap4)
    (hr : S08.P5_11) (ha : S09.P5_17) (hb : I01.L7_15_birth_keys_actual)
    (hf : I01.FiniteFanRealization) : I01.L7_15_dense_actual := by
  intro Ω _ p F L hp c hc b
  have hd := h3 hr ha hb hf Ω p F L hp c hc b
  obtain ⟨hC,hCm,hfin⟩ := h4 hf hb Ω p F L hp c hc b
  have hfr : ∀ᵐ z ∂allChartMeasure p c, ∀ i,
      ((L.cut c z).2.1 (some b) i).1 = true → ∀ a, a ≠ [] →
        payloadTree (L.actual c b z).2 i 0 a = (L.cut c z).2.2 (some b) i a := by
    apply (ae_allCharts p c _).2
    intro bound
    have hz := (h2 c).2 _ _ _ (hp.2.2.2.2.2 c bound).2.2.2.1 hC hCm (hfin bound)
    have he := ae_of_ae_map (measurable_limitJointAt p F L hp c).aemeasurable
      (ae_iff.mpr hz)
    exact he
  filter_upwards [hd,hfr] with z hz hfresh
  intro i
  refine ⟨?_,hfresh i⟩
  intro hmode t ht
  obtain ⟨u,v,_,huv,_,hw⟩ := hz i hmode t ht
  obtain ⟨l,r,hul,hlr,hrv⟩ := rational_query_window huv
  exact ⟨windowsCode [(l,r)], by rw [diskEntryQuery_windowsCode],
    hw l r hul hlr hrv⟩

theorem L7_15_projector_exists_actual_plan (h5 : Gap5) (h6 : Gap6)
    (h7 : Gap7) (h8 : Gap8)
    (hs : I01.L7_15_stabilization_actual) (hd : I01.L7_15_dense_actual)
    (hv : I01.L7_15_volume_actual) (ha : S09.P5_17) :
    I01.L7_15_projector_exists_actual := by
  intro Ω _ p F L hp c hc b i
  let : Nonempty S12.PrimaryInput := ⟨S12.emptyPrimary⟩
  have hfinite : ∀ n, IsFiniteMeasure (limitChartJoint p L c n) :=
    fun n => (hp.2.2.2.2.2 c n).2.2.2.1.2.1
  obtain ⟨g,hg,he⟩ := h8 (BlockJoint c) (BlockPayload × (ℕ → EntryMode)) S12.PrimaryInput
    (limitChartJoint p L c) (localInput c b) (continuation c b i) hfinite
    (measurable_localInput c b) (measurable_continuation c b i) (by
      intro μ hμ hac ρ hρ
      filter_upwards [h5 hs hd ha Ω p F L hp c hc b i μ hμ hac ρ hρ,
        h6 hs hd ha Ω p F L hp c hc b i μ hμ hac ρ hρ,
        h7 hs hd hv ha Ω p F L hp c hc b i μ hμ hac ρ hρ] with v hroot hdesc harea
      funext a
      apply node_eq_of_shape_area _ (harea a)
      by_cases he : a = []
      · simpa only [he] using hroot
      · exact hdesc a he)
  refine ⟨g,hg,(ae_allCharts p c _).2 ?_⟩
  intro bound
  exact ae_of_ae_map (measurable_limitJointAt p F L hp c).aemeasurable (he bound)

#print axioms L7_15_stabilization_actual_plan
#print axioms L7_15_dense_actual_plan
#print axioms L7_15_projector_exists_actual_plan
end CriticalFK.P559

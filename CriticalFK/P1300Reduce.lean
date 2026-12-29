import CriticalFK.P1300Joint
import CriticalFK.P563Plan
import CriticalFK.P562Records
import CriticalFK.P1115

/-! P1300. `P563.Gap4` from two closed statements about raw keys: the likelihood of the key is
locally close to a continuous function of the scales, and the tapes of the retained disks are
fresh given the key. WARNING: with the present readers `inputs` and
`ownedDarts` the statement `FreshKeys`, and `P563.Gap4` itself, are false; both repairs change
definitions only, so this file keeps its text. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P1300
open I01

/-- Closeness on every slice gives closeness for the products with one probability law. -/
theorem prod_close {K T : Type} [MeasurableSpace K] [MeasurableSpace T] (κ Q : Measure K)
    [IsFiniteMeasure κ] [IsFiniteMeasure Q] (τ : Measure T) [IsProbabilityMeasure τ] {G : K → ℝ}
    (hG : Measurable G) {W : Set K} {C : ℝ} (hC : ∀ k ∈ W, |G k| ≤ C) {η : ℝ}
    (h : ∀ B, MeasurableSet B → B ⊆ W → |κ.real B - ∫ k in B, G k ∂Q| ≤ η)
    {S : Set (K × T)} (hS : MeasurableSet S) (hSW : ∀ z ∈ S, z.1 ∈ W) :
    |(κ.prod τ).real S - ∫ z in S, G z.1 ∂(Q.prod τ)| ≤ η := by
  have hsl : ∀ u, MeasurableSet {k | (k, u) ∈ S} := fun u =>
    hS.preimage (measurable_id.prodMk measurable_const)
  have i1 : Integrable (S.indicator (fun _ => (1 : ℝ))) (κ.prod τ) :=
    (integrable_const 1).indicator hS
  have i2 : Integrable (S.indicator fun z => G z.1) (Q.prod τ) := by
    refine Integrable.mono' (integrable_const |C|)
      ((hG.comp measurable_fst).indicator hS).aestronglyMeasurable (.of_forall fun z => ?_)
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact (hC _ (hSW z hz)).trans (le_abs_self C)
    · rw [indicator_of_notMem hz, norm_zero]; exact abs_nonneg C
  have e1 : (κ.prod τ).real S = ∫ u, κ.real {k | (k, u) ∈ S} ∂τ := by
    rw [← integral_indicator_one hS]
    refine (integral_prod_symm _ i1).trans (integral_congr_ae (.of_forall fun u => ?_))
    exact integral_indicator_one (μ := κ) (hsl u)
  have e2 : ∫ z in S, G z.1 ∂(Q.prod τ) = ∫ u, ∫ k in {k | (k, u) ∈ S}, G k ∂Q ∂τ := by
    rw [← integral_indicator hS]
    refine (integral_prod_symm _ i2).trans (integral_congr_ae (.of_forall fun u => ?_))
    exact integral_indicator (hsl u)
  have j1 : Integrable (fun u => κ.real {k | (k, u) ∈ S}) τ :=
    i1.integral_prod_right.congr (.of_forall fun u => integral_indicator_one (μ := κ) (hsl u))
  have j2 : Integrable (fun u => ∫ k in {k | (k, u) ∈ S}, G k ∂Q) τ :=
    i2.integral_prod_right.congr (.of_forall fun u => integral_indicator (hsl u))
  rw [e1, e2, ← integral_sub j1 j2]
  have := norm_integral_le_of_norm_le_const (μ := τ) (C := η)
    (f := fun u => κ.real {k | (k, u) ∈ S} - ∫ k in {k | (k, u) ∈ S}, G k ∂Q)
    (.of_forall fun u => h _ (hsl u) fun k hk => hSW _ hk)
  simpa using this

section Defs
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ)

/-- (S,Z) of one raw key. -/
def keyMacro (P : ℝ) (k : RawChartKey c) : ChartScales × (ℕ → ℝ) :=
  (keyScales c P k, keyNuisance c P k)

/-- The tapes of all retained disks of one marked map. -/
def keptTapes (j : ℕ) (z : Ω × MosaicMarks) : Fin c.blocks → BlockSeeds := fun b =>
  actualBlockSeeds c b (p.finite j z.1) (p.scale j) z.2

/-- The actual law of the raw key. -/
def keyLaw (j : ℕ) : Measure (RawChartKey c) := (finiteChartMeasure p c bound j).map (finiteKey p c j)

end Defs

/-- KEY LIKELIHOOD. Near almost every limit point s of the macro reference the actual key law is
g(S,Z) times the completed reference law, up to a vanishing total variation error, with one
continuous g. This is the peeling calculation of pp.123--124, without tapes and payloads. -/
def KeyLikelihood : Prop :=
  OnComparisons fun p _ c bound N => (∀ j, 1 < p.scale j) →
    ∃ (g : ChartScales × (ℕ → ℝ) → ℝ) (U : Set (ChartScales × (ℕ → ℝ))),
      Measurable g ∧ (∀ s, 0 ≤ g s) ∧ IsOpen U ∧ ContinuousOn g U ∧
      N.reference.map Prod.fst Uᶜ = 0 ∧ ∀ s ∈ U, ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ η : ℕ → ℝ,
        Tendsto η atTop (𝓝 0) ∧ ∀ᶠ j in atTop, ∀ B : Set (RawChartKey c), MeasurableSet B →
          (∀ k ∈ B, keyMacro c (p.scale j) k ∈ V) →
          |(keyLaw p c bound j).real B -
            ∫ k in B, g (keyMacro c (p.scale j) k) ∂completedReferenceLaw c (p.scale j)| ≤ η j

/-- FRESH KEYS. Up to a vanishing total variation error the tapes of the retained disks are
independent of the raw key, with the law of the reference tapes. -/
def FreshKeys : Prop :=
  OnBlockCharts fun p _ _ c => ∀ bound, ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ j in atTop, ∀ B : Set (RawChartKey c × (Fin c.blocks → BlockSeeds)), MeasurableSet B →
      |((finiteChartMeasure p c bound j).map fun z => (finiteKey p c j z, keptTapes p c j z)).real B -
        ((keyLaw p c bound j).prod (Measure.pi fun _ => blockSeedsLaw)).real B| ≤ δ j

theorem weakLimit_map {E M : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] {μ : ℕ → Measure E} {ν : Measure E}
    (h : S03.WeakLimit μ ν) {f : E → M} (hf : Continuous f) (hm : Measurable f) :
    S03.WeakLimit (fun j => (μ j).map f) (ν.map f) := by
  have := h.1
  have := h.2.1
  refine ⟨fun j => inferInstance, inferInstance, fun φ => ?_⟩
  have e : ∀ κ : Measure E, ∫ x, φ x ∂κ.map f = ∫ x, φ.compContinuous ⟨f, hf⟩ x ∂κ := fun κ =>
    integral_map hm.aemeasurable φ.continuous.measurable.aestronglyMeasurable
  simp only [e]
  exact h.2.2 _

/-- The whole of `P563.Gap4` from the two key statements and one named Borel statement. -/
theorem Gap4_of_keys (hB : I01.BlockReadoutBorel) (hK : KeyLikelihood) (hF : FreshKeys) :
    P563.Gap4 := by
  intro Ω _ p F L hex c hc bound N hN hP m
  obtain ⟨g, U, hg, hg0, hU, hgc, hRU, hloc⟩ := hK Ω p F L hex c hc bound N hN hP
  obtain ⟨δ, hδ, hfresh⟩ := hF Ω p F L hex c hc bound
  obtain ⟨hp, hRw, hAw, -⟩ := hN
  have hτ : IsProbabilityMeasure blockSeedsLaw := P562.blockSeedsLaw_probability
  have hfA := hAw.1
  have hfR := hRw.1
  have hκ : ∀ j, IsFiniteMeasure (finiteChartMeasure p c bound j) :=
    (hex.2.2.2.2.2 c bound).2.2.1
  have hG1 := fun j => P1115.Gap1_of Ω p hex.1 c bound j
  have hkey : ∀ j, Measurable (finiteKey p c j) := fun j => (hG1 j).1
  have htape : ∀ j, Measurable (keptTapes p c j) := fun j => P564.blockTapes_measurable (hex.1.1.2.1 j).2.1 c
  have hrec : ∀ j, Measurable (recordOf c (p.scale j) (F j c)) := fun j =>
    P562.recordOf_measurable hB c (p.scale j) (F j c) (hex.2.1.1 j c)
  have hQ : ∀ j, IsProbabilityMeasure (completedReferenceLaw c (p.scale j)) := fun j =>
    (P562.CompletedReferenceProbability_of c hc (p.scale j) (hP j)).1
  have hR : ∀ j, IsProbabilityMeasure (completedRecordLaw c (p.scale j) (F j c)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hrec j).aemeasurable).2 inferInstance
  have hmac : ∀ j, Measurable (keyMacro c (p.scale j)) := fun j => measurable_of_countable _
  have hfst : Measurable (Prod.fst : ChartRecord c → ChartScales × (ℕ → ℝ)) := measurable_fst
  have hA : ∀ j, actualRecordLaw p F c bound j = ((finiteChartMeasure p c bound j).map
      fun z => (finiteKey p c j z, keptTapes p c j z)).map (recordOf c (p.scale j) (F j c)) :=
    fun j => (Measure.map_map (hrec j) ((hkey j).prodMk (htape j))).symm
  have : IsProbabilityMeasure (N.reference.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff hfst.aemeasurable).2 hp
  have hlim : N.reference.map (fun e => (e.1, clip m (limitDensity N e.1))) =
      (N.reference.map Prod.fst).map fun s => (s, clip m (limitDensity N s)) :=
    (Measure.map_map (measurable_id.prodMk ((measurable_clip m).comp
      (Measure.measurable_rnDeriv _ _))) hfst).symm
  change S03.WeakLimit (fun j => (completedRecordLaw c (p.scale j) (F j c)).map
    fun e => (e.1, clip m (stageDensity p F c bound j e)))
      (N.reference.map fun e => (e.1, clip m (limitDensity N e.1)))
  rw [hlim]
  refine graph_limit (A := actualRecordLaw p F c bound)
    (R := fun j => completedRecordLaw c (p.scale j) (F j c)) (π := Prod.fst) (g := g) (U := U)
    hfst hg hg0 hU hgc (fun s hs => ?_) (weakLimit_map hAw continuous_fst hfst)
    (weakLimit_map hRw continuous_fst hfst) hRU m
  obtain ⟨V, hV, hsV, η, hη, hclose⟩ := hloc s hs
  have hn : {r | |g r| < |g s| + 1} ∈ 𝓝 s :=
    (hgc.continuousAt (hU.mem_nhds hs)).abs (Iio_mem_nhds (lt_add_one _))
  obtain ⟨T, hT, hTo, hsT⟩ := mem_nhds_iff.1 hn
  refine ⟨V ∩ T, hV.inter hTo, ⟨hsV, hsT⟩, fun j => δ j + η j, by simpa using hδ.add hη, ?_⟩
  filter_upwards [hfresh, hclose] with j h1 h2 B hBm hBV
  let S := recordOf c (p.scale j) (F j c) ⁻¹' B
  have hS : MeasurableSet S := hrec j hBm
  have hκf : IsFiniteMeasure (keyLaw p c bound j) := Measure.isFiniteMeasure_map _ _
  have h3 := prod_close (keyLaw p c bound j) (completedReferenceLaw c (p.scale j))
    (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) (hg.comp (hmac j))
    (W := {k | keyMacro c (p.scale j) k ∈ V ∩ T}) (C := |g s| + 1) (fun k hk => (hT hk.2).le)
    (fun B' hB' hs' => h2 B' hB' fun k hk => (hs' hk).1) hS fun z hz => hBV hz
  have e1 : (actualRecordLaw p F c bound j).real B = ((finiteChartMeasure p c bound j).map
      fun z => (finiteKey p c j z, keptTapes p c j z)).real S := by
    rw [hA j, measureReal_def, Measure.map_apply (hrec j) hBm]; rfl
  have e2 : ∫ e in B, g e.1 ∂completedRecordLaw c (p.scale j) (F j c) =
      ∫ z in S, g (keyMacro c (p.scale j) z.1) ∂((completedReferenceLaw c (p.scale j)).prod
        (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw)) :=
    setIntegral_map hBm (hg.comp hfst).aestronglyMeasurable (hrec j).aemeasurable
  rw [e1, e2]
  exact (abs_sub_le _ _ _).trans (add_le_add (h1 S hS) h3)

#print axioms Gap4_of_keys
end CriticalFK.P1300

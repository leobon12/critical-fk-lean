import CriticalFK.P593Free
import CriticalFK.P1784Close
import CriticalFK.P701Measure

/-! P593: the product rule for (tree, axes) with the kernels N, for the maps of random size and for those with n edges.
For n edges: a free companion on the same scales (as in P1784), P7.19 with its readers, and absolute continuity of what
the blocks read. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P593
open I01 P594

/-- The kernels of all blocks at the entries of a cut. -/
def cutRule (h : ℕ → Sight → TreeArray) (ρ : (c : FiniteChartCode) → Fin c.blocks → Measure (BlockParameter × BlockPayload))
    (c : FiniteChartCode) (s : ChartCut c) : Measure (Fin c.blocks → BlockPayload) :=
  Measure.pi fun b => kernels h ρ c b (entryData c b s)

/-- Product rule for (tree, axes) with the kernels N. -/
def Rule {Ω : Type} [MeasurableSpace Ω] (h : ℕ → Sight → TreeArray) (p : PrimaryData Ω) (L : BlockLimits Ω)
    (c : FiniteChartCode) (bound : ℕ) : Prop :=
  ∃ K : Kernel ChartInput (Fin c.blocks → BlockPayload), IsMarkovKernel K ∧
    treeChartLaw p L c bound = (treeChartLaw p L c bound).fst ⊗ₘ K ∧
    ∀ᵐ z ∂limitChartMeasure p c bound, K (inputOf p L c z) = cutRule h L.reference c (L.cut c z)

/-- The raw trees of a block are a Borel function of the raw modes and the normalised trees. -/
def Restorable : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders) (L : BlockLimits Ω), IsBlockExtraction p F L →
    ∀ c : FiniteChartCode, c.Separable → ∃ k, Restores p L c k

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode}
  {h : ℕ → Sight → TreeArray} {bound : ℕ}

theorem free_kernel (hx : IsBlockExtraction p F L) {R : ChartReaders} (hR : IsChartReaders p L R) (hc : c.Separable)
    (hh : ∀ n, Measurable (h n)) (hf : Finds h) (hk : Restorable) (hff : I01.U7_4_factorization_actual) (bound : ℕ) :
    Rule h p L c bound := by
  obtain ⟨k, hk⟩ := hk Ω p F L hx c hc
  refine ⟨(normalExperiment p L R c (fun b => h (terminals c b)) k bound).productKernel, inferInstance,
    normal_rule hx hR hc (fun b => hh _) hk hff fun b => hf Ω p F L hx c hc b, ?_⟩
  filter_upwards [(hR c hc).2.2.2.2 bound] with z hz
  exact normal_kernel hx hR hc (fun b => hh _) hk.1 hz.2.2.2

end

/-- The free companion of the surfaces with exactly n edges, along one subsequence. -/
theorem companion (t : S48.TreeExists) (f : S48.FanTheorem) (hfam : SurfaceFamilyExists) (hblk : SurfaceBlockExtractionExists)
    {n : ℕ → ℕ} {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {N : BlockLimits Ω}
    (hy : IsSurfaceBlocks (.unit n) y T F N) :
    ∃ (s : ℕ → ℕ) (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (x : RawSurfaceData Ω₁) (L : BlockLimits Ω₁),
      IsSurfaceBlocks .free x (T.restrict s) (fun j => F (s j)) L ∧
      IsSurfaceBlocks (.unit (n ∘ s)) (y.restrict s) (T.restrict s) (fun j => F (s j)) N ∧
      x.primary.scale = (y.restrict s).primary.scale ∧ L.reference = N.reference ∧
      (∀ c bound, limitChartMeasure (y.restrict s).primary c bound = limitChartMeasure y.primary c bound) ∧
      ∀ c : FiniteChartCode, c.Separable → c.HasReservoir → ∀ bound,
        (limitChartMeasure y.primary c bound).map (limLocal N c) ≪ (limitChartMeasure x.primary c bound).map (limLocal L c) := by
  obtain ⟨sp, st⟩ := P1386.scale_spec hy.1
  obtain ⟨Ω₀, _, -, x, r, hr, hx, hsc⟩ := hfam (fun _ => y.primary.scale) (fun _ => T) fun _ => ⟨sp, st, hy.2.1⟩
  obtain ⟨r', Ω₁, m₁, x₁, L, hr', hst, -, hL⟩ := hblk .free Ω₀ (x 0) (T.restrict r) (fun j => F (r j))
    (hx 0).1 (hx 0).2.1 (hx 0).2.2.1 fun j => hy.2.2.2.1 (r j)
  have hs : StrictMono (r ∘ r') := hr.comp hr'
  have hN : IsSurfaceBlocks (.unit (n ∘ (r ∘ r'))) (y.restrict (r ∘ r')) (T.restrict (r ∘ r'))
    (fun j => F ((r ∘ r') j)) N := P1620.blocks_restrict t f hy hs
  replace hL : IsSurfaceBlocks .free x₁ (T.restrict (r ∘ r')) (fun j => F ((r ∘ r') j)) L := hL
  have hscale : x₁.primary.scale = (y.restrict (r ∘ r')).primary.scale := by
    rw [hst.1, (hsc 0).1]; rfl
  refine ⟨r ∘ r', Ω₁, m₁, x₁, L, hL, hN, hscale, ?_, P1620.limitMeasure_restrict hy hs, fun c hc hres bound => ?_⟩
  · funext c b
    have h1 := (hL.2.2.2.2.1 c b).2
    rw [hscale] at h1
    exact P596.weak_congr h1 (hN.2.2.2.2.1 c b).2
  · have h := P1162.local_ac (P1157.Gap1_of P967.readout_borel P967.cut_borel)
      (P1784.freshHole_of P1617.Gap6_of P1618.Gap7_of P1619.Gap8_of) (P1159.Gap3_of t f P967.cut_borel P967.readout_borel)
      (P1160.Gap4_of t f) P1161.Gap5_of P445.U7_4_reservoir_of hL hN hscale hc (noOverlap c) hres bound
    rwa [P1620.limitMeasure_restrict hy hs] at h

/-- The kernels of all blocks as one kernel of what the blocks read. -/
def localRule (h : ℕ → Sight → TreeArray) (ρ : (c : FiniteChartCode) → Fin c.blocks → Measure (BlockParameter × BlockPayload))
    (c : FiniteChartCode) : Kernel (LocalPart c) (Fin c.blocks → BlockPayload) :=
  F08.piKernel fun b => (kernels h ρ c b).comap (P1784.entryOf c b) (P1784.entryOf_measurable c b)

theorem localRule_apply {Ω : Type} (h ρ) (L : BlockLimits Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) :
    localRule h ρ c (limLocal L c z) = cutRule h ρ c (L.cut c z) := rfl

instance (h ρ c) : IsMarkovKernel (localRule h ρ c) := by unfold localRule; infer_instance

/-- A property of the tree and the axes which holds under the law of (tree, axes) holds almost surely. -/
theorem ae_of_law {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {F : LocalReaders} {L : BlockLimits Ω}
    (fx : Facts x F L) {c : FiniteChartCode} {bound : ℕ} {P : ChartInput → Prop}
    (hP : ∀ᵐ v ∂(treeChartLaw x.primary L c bound).fst, P v) :
    ∀ᵐ z ∂limitChartMeasure x.primary c bound, P (inputOf x.primary L c z) :=
  ae_of_ae_map ((aemeasurable_input fx).prodMk (measurable_pi_iff.2 fun b => (fx.blocks.1 c b).snd).aemeasurable)
    (ae_of_ae_map measurable_fst.aemeasurable hP)

theorem unit_rule (t : S48.TreeExists) (f : S48.FanTheorem) (hfam : SurfaceFamilyExists) (hblk : SurfaceBlockExtractionExists)
    (hU : UnitReaders) (hP : P7_19_actual) (hff : I01.U7_4_factorization_actual)
    {h : ℕ → Sight → TreeArray} (hh : ∀ n, Measurable (h n)) (hf : Finds h) (hk : Restorable)
    {n : ℕ → ℕ} {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {N : BlockLimits Ω}
    (hy : IsSurfaceBlocks (.unit n) y T F N) {c : FiniteChartCode} (hc : c.Separable) (hres : c.HasReservoir) (bound : ℕ) :
    Rule h y.primary N c bound := by
  obtain ⟨s, Ω₁, m₁, x, L, hL, hN, hscale, href, hlim, hac⟩ := companion t f hfam hblk hy
  obtain ⟨R, hR, hR'⟩ := hU _ _ _ x (y.restrict s) _ _ _ L N hL hN hscale
  have hx := extraction_of hL
  have fx := facts_of hL
  have fy := facts_of hN
  obtain ⟨K, mK, e1, e2⟩ := free_kernel hx hR hc hh hf hk hff bound
  have := (fx.blocks.2.2 c bound).2.1
  have : IsFiniteMeasure (treeChartLaw x.primary L c bound) := Measure.isFiniteMeasure_map _ _
  have k1 := (T7_17_actual_of hff Ω₁ x.primary _ L hx R hR c hc bound).2
  rw [ChartExperimentActual_of Ω₁ x.primary _ L hx R hR c hc bound] at k1
  have k2 := ae_of_law fx (Kernel.ae_eq_of_compProd_eq (e1.symm.trans k1))
  have hD := (data_of hx hR hc bound).1
  have : IsMarkovKernel (cutKernel (chartExperiment x.primary L R c bound) hD) := by
    have := hD.1
    unfold cutKernel; infer_instance
  have hm : MeasurableSet {v : LocalPart c | cutKernel (chartExperiment x.primary L R c bound) hD v.1 = localRule h L.reference c v} :=
    (measurable_fst.prodMk measurable_id) (P701.kernel_eq_measurable _ _)
  have k3 : ∀ᵐ v ∂(limitChartMeasure x.primary c bound).map (limLocal L c),
      cutKernel (chartExperiment x.primary L R c bound) hD v.1 = localRule h L.reference c v := by
    refine (ae_map_iff (measurable_limLocal fx.blocks).aemeasurable hm).2 ?_
    filter_upwards [e2, k2, (hR c hc).2.2.2.2 bound] with z z1 z2 z3
    rw [localRule_apply, ← z1, z2]
    exact (kernel_eq hD z3.2.2.2).symm
  have k4 := ae_of_ae_map (measurable_limLocal fy.blocks).aemeasurable ((hac c hc hres bound).ae_le k3)
  have k5 := hP _ _ _ x (y.restrict s) _ _ _ L N hL hN hscale R hR hR' c hc hres bound
  have e : treeChartLaw (y.restrict s).primary N c bound = treeChartLaw y.primary N c bound := by
    unfold treeChartLaw
    rw [hlim]
    rfl
  refine ⟨(chartExperiment x.primary L R c bound).productKernel, inferInstance, by rw [← e]; exact k5.1, ?_⟩
  rw [← hlim]
  rw [← hlim] at k4
  filter_upwards [k4, (hR' c hc hres).2.2.2.2 bound] with z z1 z2
  rw [← href, ← localRule_apply, ← z1]
  exact kernel_eq hD z2.2.2.2

end CriticalFK.P593

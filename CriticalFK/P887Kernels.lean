import CriticalFK.P887Core

/-! P887. Kernels of the second scale from `Rescaled`, and the two everywhere covariant
profile kernels of Lemma 7.21. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P887
open I01

/-- The readings of pairs (chart, block) of one local type are the same. -/
def LocalFamily (F : LocalReaders) : Prop :=
  ∀ j c b c' b', SameLocal ⟨c,b⟩ ⟨c',b'⟩ → HEq (F j c b) (F j c' b')

theorem reference_same {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} (hF : LocalFamily F)
    (hx : IsSurfaceBlocks κ x T F L) {c c' : FiniteChartCode} {b : Fin c.blocks}
    {b' : Fin c'.blocks} (h : SameLocal ⟨c,b⟩ ⟨c',b'⟩) : L.reference c b = L.reference c' b' := by
  have h1 := (hx.2.2.2.2.1 c b).2
  have h2 := (hx.2.2.2.2.1 c' b').2
  have : (fun j => referencePairLaw c b (x.primary.scale j) (F j c b)) =
      fun j => referencePairLaw c' b' (x.primary.scale j) (F j c' b') :=
    funext fun j => P596.pairLaw_same h (hF j c b c' b' h) _
  rw [this] at h1
  exact P596.weak_congr h1 h2

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
  {y : RawSurfaceData Ω'} {T T' : CostUnits} {F F' : LocalReaders} {L : BlockLimits Ω}
  {N : BlockLimits Ω'} {r : ℝ}

/-- On the entries of y the kernel of y is the converted kernel of x. -/
theorem kernel_rescaled (hr : 0 < r) (hF : LocalFamily F)
    (hx : IsSurfaceBlocks .free x T F L) (hy : IsSurfaceBlocks .free y T' F' N)
    (hR : Rescaled x y L N r)
    (M M' : (c : FiniteChartCode) → Fin c.blocks → Kernel EntryData BlockPayload)
    [hMm : ∀ c b, IsMarkovKernel (M c b)] [hMm' : ∀ c b, IsMarkovKernel (M' c b)]
    (hMs : ∀ c b c' b', SameLocal ⟨c,b⟩ ⟨c',b'⟩ → L.reference c b = L.reference c' b' →
      M c b = M c' b')
    (hM : ∀ c : FiniteChartCode, c.Separable → P596.ProductRule x L c (M c))
    (hM' : ∀ c : FiniteChartCode, c.Separable → P596.ProductRule y N c (M' c))
    {c : FiniteChartCode} (hc : c.Separable) (b : Fin c.blocks) (bound : ℕ) :
    ∀ᵐ e ∂(limitChartMeasure y.primary c bound).map (fun z => entryData c b (N.cut c z)),
      M' c b e = (M c b (convertEntry r⁻¹ e)).map (convertPayload r) := by
  obtain ⟨q, bd, h, hq, heq⟩ := hR c hc b bound
  have hfin : IsFiniteMeasure (limitChartMeasure y.primary c bound) :=
    (hy.2.2.2.2.2.1.2.2 c bound).2.1
  -- the law of y by its own rule
  have h1 := block_rule hy (M' c) (hM' c hc) b bound (h := fun _ => 1) measurable_const
  simp only [show (fun _ : Ω' × MosaicMarks => (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one] at h1
  -- the law of y through the charts of x
  let α : ℕ → Measure EntryData := fun k =>
    ((limitChartMeasure x.primary (q k).1 (bd k)).withDensity fun z => h k (markedInput x z)).map
      fun z => entryData (q k).1 (q k).2 (L.cut (q k).1 z)
  have hfx : ∀ k, IsFiniteMeasure (limitChartMeasure x.primary (q k).1 (bd k)) := fun k =>
    (hx.2.2.2.2.2.1.2.2 (q k).1 (bd k)).2.1
  have hin : AEMeasurable (surfaceInput x) x.primary.law :=
    (P589.SurfaceInputMeasurable_of .free Ω x hx.1).2
  have hw : ∀ k, AEMeasurable (markedInput x) (limitChartMeasure x.primary (q k).1 (bd k)) :=
    fun k => ((hin.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable).mono_measure Measure.restrict_le_self
  have hs : ∀ k, SFinite (α k) := fun k => by
    have : SFinite ((limitChartMeasure x.primary (q k).1 (bd k)).withDensity
        fun z => h k (markedInput x z)) := inferInstance
    infer_instance
  have hread : ∀ k, Measurable (limitRead L (q k)) := fun k =>
    (((hM _ (hq k).1).1 _).comp (hx.2.2.2.2.2.1.2.1 _)).prodMk (hx.2.2.2.2.2.1.1 _ _).snd
  have hconv : Measurable (convertRead r) :=
    ((P597.measurable_convertEntry r hr).comp measurable_fst).prodMk
      ((P597.measurable_convertPayload r hr).comp measurable_snd)
  have h2 : ∀ k, ((limitChartMeasure x.primary (q k).1 (bd k)).withDensity
      fun z => h k (markedInput x z)).map (fun z => convertRead r (limitRead L (q k) z)) =
      ((α k) ⊗ₘ M c b).map (convertRead r) := by
    intro k
    have e1 := block_rule hx (M (q k).1) (hM _ (hq k).1) (q k).2 (bd k) (hq k).2.2
    have e2 : M (q k).1 (q k).2 = M c b :=
      hMs _ _ _ _ (hq k).2.1 (reference_same hF hx (hq k).2.1)
    rw [e2] at e1
    rw [← e1, Measure.map_map hconv (hread k)]
    rfl
  let β := (Measure.sum α).map (entryEquiv r hr)
  let K : Kernel EntryData BlockPayload :=
    ((M c b).comap (entryEquiv r hr).symm (entryEquiv r hr).symm.measurable).map
      (P597.payloadEquiv r hr)
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ (P597.payloadEquiv r hr).measurable
  have h3 : (limitChartMeasure y.primary c bound).map (limitRead N ⟨c,b⟩) = β ⊗ₘ K := by
    rw [heq]
    simp only [h2]
    rw [← Measure.map_sum hconv.aemeasurable, ← Measure.compProd_sum_left]
    exact P314.transport_compProd (Measure.sum α) (M c b) (entryEquiv r hr) (P597.payloadEquiv r hr)
  rw [h1] at h3
  have hfst := congrArg Measure.fst h3
  rw [Measure.fst_compProd, Measure.fst_compProd] at hfst
  rw [← hfst] at h3
  have hent : Measurable fun z => entryData c b (N.cut c z) :=
    ((hM' c hc).1 b).comp (hy.2.2.2.2.2.1.2.1 c)
  have h4 := Kernel.ae_eq_of_compProd_eq h3
  filter_upwards [h4] with e he
  rw [he]
  simp only [K, Kernel.map_apply _ (P597.payloadEquiv r hr).measurable, Kernel.comap_apply]
  rfl

end CriticalFK.P887

import CriticalFK.P596Kernels
import CriticalFK.P597Assembly

/-! P887. Lemma 7.21 for the profile kernels without a common projector: the maps on the
second scale are read again on the first one. In converted units the law of (entry, payload)
of a chart is then a sum of laws of charts of the same local type on the first scale, with
densities which read the marked input only (`Rescaled`). (7.2) and the uniqueness of
conditional laws give the kernels of the second scale. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P887
open I01

/-- Entry data and payload of one block: what the rule (7.2) connects. -/
abbrev LocalRead := EntryData × BlockPayload

def limitRead {Ω : Type} (L : BlockLimits Ω) (q : LocalChartType) (z : Ω × MosaicMarks) :
    LocalRead := (entryData q.1 q.2 (L.cut q.1 z),(L.actual q.1 q.2 z).2)

/-- Entry and payload in the units of the scale r times larger. -/
def convertRead (r : ℝ) (v : LocalRead) : LocalRead := (convertEntry r v.1,convertPayload r v.2)

def entryEquiv (r : ℝ) (hr : 0 < r) : EntryData ≃ᵐ EntryData where
  toFun := convertEntry r
  invFun := convertEntry r⁻¹
  left_inv := P597.convertEntry_inv r hr
  right_inv := fun v => by simpa using P597.convertEntry_inv r⁻¹ (inv_pos.mpr hr) v
  measurable_toFun := P597.measurable_convertEntry r hr
  measurable_invFun := P597.measurable_convertEntry r⁻¹ (inv_pos.mpr hr)

/-- The charts of y are, in the units of x, charts of x of the same local type, with
densities which read the marked input. -/
def Rescaled {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (L : BlockLimits Ω) (N : BlockLimits Ω') (r : ℝ) : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ (b : Fin c.blocks) (bound : ℕ),
    ∃ (q : ℕ → LocalChartType) (bd : ℕ → ℕ) (h : ℕ → SurfaceInput × MosaicMarks → ℝ≥0∞),
      (∀ k, (q k).1.Separable ∧ SameLocal (q k) ⟨c,b⟩ ∧ Measurable (h k)) ∧
      (limitChartMeasure y.primary c bound).map (limitRead N ⟨c,b⟩) =
        Measure.sum fun k => ((limitChartMeasure x.primary (q k).1 (bd k)).withDensity
          fun z => h k (markedInput x z)).map fun z => convertRead r (limitRead L (q k) z)

/-- A payload with kernel κ given X keeps this kernel under a density which reads X. -/
theorem density_rule {Z X E U : Type} [MeasurableSpace Z] [MeasurableSpace X]
    [MeasurableSpace E] [MeasurableSpace U] {μ : Measure Z} [IsFiniteMeasure μ]
    {X' : Z → X} (hX : AEMeasurable X' μ) {Y : Z → U} (hY : AEMeasurable Y μ)
    {e : X → E} (he : Measurable e) (κ : Kernel E U) [IsMarkovKernel κ]
    (hr : ∀ A : Set X, MeasurableSet A → ∀ V : Set U, MeasurableSet V →
      μ {z | X' z ∈ A ∧ Y z ∈ V} = ∫⁻ z in {z | X' z ∈ A}, κ (e (X' z)) V ∂μ)
    {h : X → ℝ≥0∞} (hh : Measurable h) :
    (μ.withDensity fun z => h (X' z)).map (fun z => (e (X' z),Y z)) =
      ((μ.withDensity fun z => h (X' z)).map fun z => e (X' z)) ⊗ₘ κ := by
  have hac := withDensity_absolutelyContinuous μ fun z => h (X' z)
  have h1 : μ.map (fun z => (X' z,Y z)) = (μ.map X') ⊗ₘ κ.comap e he := by
    refine Measure.ext_prod_iff.2 fun {A} {V} hA hV => ?_
    rw [Measure.map_apply_of_aemeasurable (hX.prodMk hY) (hA.prod hV),
      Measure.compProd_apply_prod hA hV, Measure.restrict_map_of_aemeasurable hX hA,
      lintegral_map' ((κ.comap e he).measurable_coe hV).aemeasurable
        (hX.mono_measure Measure.restrict_le_self)]
    exact hr A hA V hV
  have h2 : (μ.withDensity fun z => h (X' z)).map (fun z => (X' z,Y z)) =
      ((μ.map X').withDensity h) ⊗ₘ κ.comap e he := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hf' : Measurable fun v : X × U => h v.1 * f v := (hh.comp measurable_fst).mul hf
    have hfz : AEMeasurable (fun z => f (X' z,Y z)) μ := hf.comp_aemeasurable (hX.prodMk hY)
    have e1 : ∫⁻ z, f (X' z,Y z) ∂(μ.withDensity fun z => h (X' z)) =
        ∫⁻ z, h (X' z) * f (X' z,Y z) ∂μ :=
      lintegral_withDensity_eq_lintegral_mul₀ (hh.comp_aemeasurable hX) hfz
    have e2 := lintegral_map' hf'.aemeasurable (hX.prodMk hY)
    have e3 : ∫⁻ a, ∫⁻ u, f (a,u) ∂(κ.comap e he) a ∂((μ.map X').withDensity h) =
        ∫⁻ a, h a * ∫⁻ u, f (a,u) ∂(κ.comap e he) a ∂(μ.map X') :=
      lintegral_withDensity_eq_lintegral_mul _ hh hf.lintegral_kernel_prod_right'
    rw [lintegral_map' hf.aemeasurable ((hX.prodMk hY).mono_ac hac), e1,
      Measure.lintegral_compProd hf, e3, ← e2, h1, Measure.lintegral_compProd hf']
    refine lintegral_congr fun a => ?_
    have hfa : Measurable fun u => f (a,u) := hf.comp measurable_prodMk_left
    exact lintegral_const_mul (h a) hfa
  have h3 := congrArg (fun m => m.map fun v : X × U => (e v.1,v.2)) h2
  have hm : Measurable fun v : X × U => (e v.1,v.2) := by fun_prop
  rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable ((hX.prodMk hY).mono_ac hac)] at h3
  refine h3.trans ?_
  have h4 : (μ.withDensity fun z => h (X' z)).map X' = (μ.map X').withDensity h := by
    have := congrArg Measure.fst h2
    rwa [Measure.fst_map_prodMk₀ (hX.mono_ac hac) (hY.mono_ac hac), Measure.fst_compProd] at this
  have h5 := F08.map_condition ((μ.map X').withDensity h) (κ.comap e he) e he κ
    (ae_of_all _ fun _ => rfl)
  rw [h5, ← h4, AEMeasurable.map_map_of_aemeasurable he.aemeasurable (hX.mono_ac hac)]
  rfl

/-- (7.2) for one block, with a density which reads the marked input. -/
theorem block_rule {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} (hx : IsSurfaceBlocks κ x T F L)
    {c : FiniteChartCode} (M : Fin c.blocks → Kernel EntryData BlockPayload)
    [∀ b, IsMarkovKernel (M b)] (hM : P596.ProductRule x L c M) (b : Fin c.blocks) (bound : ℕ)
    {h : SurfaceInput × MosaicMarks → ℝ≥0∞} (hh : Measurable h) :
    ((limitChartMeasure x.primary c bound).withDensity fun z => h (markedInput x z)).map
        (limitRead L ⟨c,b⟩) =
      (((limitChartMeasure x.primary c bound).withDensity fun z => h (markedInput x z)).map
        fun z => entryData c b (L.cut c z)) ⊗ₘ M b := by
  have hX := (P589.SurfaceInputMeasurable_of κ Ω x hx.1).2
  have hfin : IsFiniteMeasure (limitChartMeasure x.primary c bound) :=
    (hx.2.2.2.2.2.1.2.2 c bound).2.1
  have hcut : Measurable (L.cut c) := hx.2.2.2.2.2.1.2.1 c
  have hw : AEMeasurable (markedInput x) (limitChartMeasure x.primary c bound) :=
    ((hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable).mono_measure Measure.restrict_le_self
  refine density_rule (X' := fun z => (markedInput x z,L.cut c z)) (hw.prodMk hcut.aemeasurable)
    (Y := fun z => (L.actual c b z).2) (hx.2.2.2.2.2.1.1 c b).snd.aemeasurable
    (e := fun v => entryData c b v.2) ((hM.1 b).comp measurable_snd) (M b) ?_
    (h := fun v => h v.1) (hh.comp measurable_fst)
  intro A hA V hV
  have := hM.2 bound A hA (fun b' => if b' = b then V else univ)
    (fun b' => by split_ifs; exacts [hV, .univ])
  convert this using 2
  · ext z
    simp only [mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨fun hz b' => ?_, fun hz => by simpa using hz b⟩
    by_cases hb : b' = b
    · subst hb; simpa using hz
    · simp [hb]
  · funext z
    rw [Finset.prod_eq_single b]
    · simp
    · intro b' _ hb; simp [hb]
    · simp

end CriticalFK.P887

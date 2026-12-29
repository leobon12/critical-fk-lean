import CriticalFK.P556Plan
import CriticalFK.P1761Explored

/-! P1761: the user of `P556.Gap1` goes through with the repaired text: L8.2 for the surfaces with the clause `FromExplored`. The proofs are those of
P556 (`fixed_value`, `one_value`, `L8_2_similarity_actual_plan`), with the zero-one law at the one surface x as hypothesis. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1761
open I01 P556

variable {Ω : Type} [MeasurableSpace Ω]

theorem fixed_value_at (h2 : P1432.Gap2) (hb : SurfaceBlockExtractionExists) (hr : L7_20_readout_actual)
    (hk : L7_20_kernels_actual) (hp : L7_20_product_actual) (hc : ChartsFromInput) {x : RawSurfaceData Ω}
    (hx : IsSurface .free x) (h0 : ∀ᵐ z ∂(volume : Measure ℂ), ZeroOneAt (inputLaw x) z) {T : CostUnits} (hT : T.Positive) (hl : HasSurfaceLimits x T)
    {Φ : GermSample PalmSample → ℝ} (hΦ : Measurable Φ) (hB : ∃ B : ℝ, ∀ s, |Φ s| ≤ B)
    (hloc : ∀ n, @Measurable (GermSample PalmSample) ℝ
      ((germDataOf (rawGermLaw x) (T.length 0)).localProfileSigma 0 n) inferInstance Φ) {a : ℂ} (ha : a ≠ 0) :
    ∀ᵐ z ∂(volume : Measure ℂ), ∃ c, IsValue x Φ a z c := by
  have := (P589.surface_core _ x hx).1
  have hV := (P589.SurfaceInputMeasurable_of .free Ω x hx).2
  have hS := chartSample_measurable x hx
  have hprof : Measurable (surfaceProfiles .marks x T) := (hl .marks).2.1
  have := rawGermSample_standardBorel
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure x.primary.law
  have : Nonempty (GermSample PalmSample) := ⟨chartSample .marks x ω₀⟩
  have hR : Measurable fun p : ℂ × GermSample PalmSample => Φ (regauge (recentering a p.1) p.2) :=
    hΦ.comp ((P555.GaugeMeasurable_of PalmSample).comp
      (measurable_snd.prodMk (measurable_const.prodMk (measurable_const.mul measurable_fst).neg)))
  let M : ℂ × SurfaceInput → ℝ := meanOf x.primary.law (chartSample .marks x) (surfaceInput x)
    fun p => Φ (regauge (recentering a p.1) p.2)
  have hM : Measurable M := meanOf_measurable _ _ _ hR
  have hdet := determined x.primary.law hS hV hR (hB.imp fun B h p => h _)
    (Z := fun ω i => restrictProfiles (protectedBall i) (surfaceProfiles .marks x T ω))
    (Measurable.of_eval fun i => (P599.restrictProfiles_measurable _).comp hprof)
    (hp .free Ω x T hx hT hl .marks (by decide)) fun z w hzw => by
      obtain ⟨i, j, δ, hδ, hij, hs, h1, h2⟩ := two_balls hzw
      obtain ⟨g, hg, e1⟩ := local_read (rawGermLaw x) T hloc ha z hδ h1
      obtain ⟨g', hg', e2⟩ := local_read (rawGermLaw x) T hloc ha w hδ h2
      exact ⟨i, j, hij, hs, g, g', hg, hg', fun ω => e1 .marks Ω x ω, fun ω => e2 .marks Ω x ω⟩
  filter_upwards [hdet, h0] with z hz h01
  have hMz : Measurable fun v => M (z,v) := hM.comp measurable_prodMk_left
  -- two inputs which share a disk around z have the same mean
  have small (m : ℕ) : ∃ S : Set SurfaceInput, (∀ᵐ v ∂x.primary.law.map (surfaceInput x), v ∈ S) ∧
      ∀ v ∈ S, ∀ w ∈ S, P1432.SharedChild (Metric.closedBall z (1 / ((m:ℝ) + 1))) ⊤ v w → M (z,v) = M (z,w) := by
    have hK := isCompact_closedBall z (1 / ((m:ℝ) + 1))
    obtain ⟨S, hS, h⟩ := kernels_same h2 hb hr hk hc hx hT hl hK ⊤
    obtain ⟨g, hg, e1⟩ := local_read (rawGermLaw x) T hloc ha z (δ := 1 / ((m:ℝ) + 1)) (by positivity) subset_rfl
    have hval := kernel_value x.primary.law hV
      ((P599.restrictProfiles_measurable (Metric.closedBall z (1 / ((m:ℝ) + 1)))).comp hprof).aemeasurable hg hMz
      (hz.mono fun ω hω => (e1 .marks Ω x ω).symm.trans hω)
    refine ⟨_, hS.and hval, fun v hv w hw hs => ?_⟩
    have ek := h v hv.1 w hw.1 hs
    have h3 : ∀ᵐ p ∂P599.profileKernel x .marks T (Metric.closedBall z (1 / ((m:ℝ) + 1))) v, g p = M (z,v) := hv.2
    have h4 : ∀ᵐ p ∂P599.profileKernel x .marks T (Metric.closedBall z (1 / ((m:ℝ) + 1))) w, g p = M (z,w) := hw.2
    rw [ek] at h3
    obtain ⟨p, p1, p2⟩ := (h3.and h4).exists
    exact p1.symm.trans p2
  choose S hS h using small
  have : IsProbabilityMeasure (x.primary.law.map (surfaceInput x)) :=
    (Measure.isProbabilityMeasure_map_iff hV).2 inferInstance
  have hprob : IsProbabilityMeasure ((x.primary.law.map (surfaceInput x)).map fun v => M (z,v)) :=
    (Measure.isProbabilityMeasure_map_iff hMz.aemeasurable).2 inferInstance
  have : IsZeroOneMeasure ((x.primary.law.map (surfaceInput x)).map fun v => M (z,v)) := ⟨fun s hs => by
    rw [Measure.map_apply hMz hs]
    have := h01 ((fun v => M (z,v)) ⁻¹' s) (⋂ m, S m) (hMz hs) ((ae_all_iff.2 hS).mono fun v hv => mem_iInter.2 hv)
      fun v hv w hw ρ hρ hsh => by
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hρ
        have hsh' : P1432.SharedChild (Metric.closedBall z (1 / ((m:ℝ) + 1))) ⊤ v w := by
          obtain ⟨c, d, hc, hd, hs⟩ := hsh
          have mono {v : SurfaceInput} {c : S12.Address} (h : P1432.DiskAround (Metric.closedBall z ρ) ⊤ v c) :
              P1432.DiskAround (Metric.closedBall z (1 / ((m:ℝ) + 1))) ⊤ v c := by
            obtain ⟨h1, h2, p, h3, h4, h5, h6, h7, δ, h8, h9⟩ := h
            exact ⟨h1, h2, p, h3, h4, h5, h6, h7, δ, h8, fun u hu => h9 u (Metric.closedBall_subset_closedBall hm.le hu)⟩
          exact ⟨c, d, mono hc, mono hd, hs⟩
        have := h m v (mem_iInter.1 hv m) w (mem_iInter.1 hw m) hsh'
        simp only [mem_preimage, this]
    exact this.imp id fun h => (prob_compl_eq_zero_iff (hMz hs)).1 h⟩
  obtain ⟨c, hc⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := (x.primary.law.map (surfaceInput x)).map fun v => M (z,v))
  refine ⟨c, ?_⟩
  have h1 : ∀ᵐ y ∂((x.primary.law.map (surfaceInput x)).map fun v => M (z,v)), y = c := by
    rw [hc]
    exact (ae_dirac_iff (p := fun y : ℝ => y = c) (measurableSet_singleton c)).2 rfl
  have h3 := ae_of_ae_map hV (ae_of_ae_map hMz.aemeasurable h1)
  filter_upwards [hz, h3] with ω u v
  exact u.trans v

theorem one_value_at (h2 : P1432.Gap2) (hb : SurfaceBlockExtractionExists) (hr : L7_20_readout_actual)
    (hk : L7_20_kernels_actual) (hp : L7_20_product_actual) (hc : ChartsFromInput) (hU : U8_2_conversion_actual)
    (hF : FieldInputMeasurable) {x : RawSurfaceData Ω} (hx : IsSurface .free x) (h0 : ∀ᵐ z ∂(volume : Measure ℂ), ZeroOneAt (inputLaw x) z) {T : CostUnits} (hT : T.Positive)
    (hl : HasSurfaceLimits x T) {Φ : GermSample PalmSample → ℝ} (hΦ : Measurable Φ) (hB : ∃ B : ℝ, ∀ s, |Φ s| ≤ B)
    (hloc : ∀ n, @Measurable (GermSample PalmSample) ℝ
      ((germDataOf (rawGermLaw x) (T.length 0)).localProfileSigma 0 n) inferInstance Φ) :
    ∃ c, ∀ a : ℂ, a ≠ 0 → ∀ᵐ z ∂(volume : Measure ℂ), IsValue x Φ a z c := by
  have hfix := fun a (ha : a ≠ (0:ℂ)) => fixed_value_at h2 hb hr hk hp hc hx h0 hT hl hΦ hB hloc ha
  have hfree : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 ∧ z ≠ 1 :=
    (Measure.ae_ne volume (0:ℂ)).and (Measure.ae_ne volume (1:ℂ))
  obtain ⟨p, ⟨c, hpc⟩, hp'⟩ := ((hfix 1 one_ne_zero).and hfree).exists
  refine ⟨c, fun a ha => ?_⟩
  refine ((hfix a ha).and hfree).mono fun z hz => ?_
  obtain ⟨⟨c', h1⟩, h2⟩ := hz
  have e : c = c' := value_eq hU hF hx hT hl hloc (a := 1) (a' := a) (p := p) (q := z) one_ne_zero ha hp' h2 hpc h1
  exact e ▸ h1

/-- `I01.L8_2_similarity_actual` with the clause `FromExplored` on the input. -/
def L8_2_similarity_repaired : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x → IsSharedInput (inputLaw x) → FromExplored (inputLaw x) →
    ∀ T : CostUnits, T.Positive → HasSurfaceLimits x T →
    ∀ Φ : GermSample PalmSample → ℝ, Measurable Φ → (∃ B : ℝ, ∀ s, |Φ s| ≤ B) →
      (∀ n, @Measurable (GermSample PalmSample) ℝ
        ((germDataOf (rawGermLaw x) (T.length 0)).localProfileSigma 0 n) inferInstance Φ) →
      ∃ c : ℝ, ∀ a : ℂ, a ≠ 0 → ∀ᵐ z ∂(volume : Measure ℂ), ∀ᵐ s ∂rawGermLaw x, Φ (regauge (recentering a z) s) = c

theorem L8_2_repaired_plan (h1 : CriticalFK.P1761.GermZeroOne_repaired) (h2 : CriticalFK.P556.Gap2) (h3 : CriticalFK.P556.Gap3)
    (hb : CriticalFK.I01.SurfaceBlockExtractionExists) (hr : CriticalFK.I01.L7_20_readout_actual)
    (hk : CriticalFK.I01.L7_20_kernels_actual) (hp : CriticalFK.I01.L7_20_product_actual)
    (hc : CriticalFK.I01.ChartsFromInput) (hU : CriticalFK.I01.U8_2_conversion_actual)
    (hf : CriticalFK.I01.FieldCompanionExtension) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1761.L8_2_similarity_repaired := by
  intro Ω _ x hx he hE' T hT hl Φ hΦ hB hloc
  obtain ⟨c, h⟩ := one_value_at h2 hb hr hk hp hc hU (P589.FieldInputMeasurable_of hf) hx (h1 Ω x hx hE') hT hl hΦ hB hloc
  refine ⟨c, fun a ha => (h a ha).mono fun z hz => ?_⟩
  obtain ⟨G, hG, e⟩ := germ_read (rawGermLaw x) T hloc one_pos
  let E : Set SurfaceProfiles := {v | G (movedProfiles z a⁻¹ (Metric.closedBall 0 1) v) = c}
  have hE : MeasurableSet E := (hG.comp (P701.movedProfiles_measurable _ _ _)) (measurableSet_singleton c)
  have hs : ∀ᵐ ω ∂x.primary.law, surfaceProfiles .sphere x T ω ∈ E :=
    P1602.to_sphere h3 h9 (x := x) hx hT hl he.2.1 hE (hz.mono fun ω hω _ =>
      (e .marks Ω x ω _ (fun _ _ => rfl) a z ha).symm.trans hω)
  have hF : MeasurableSet {s : GermSample PalmSample | Φ (regauge (recentering a z) s) = c} :=
    (hΦ.comp ((P555.GaugeMeasurable_of PalmSample).comp (measurable_id.prodMk measurable_const)))
      (measurableSet_singleton c)
  refine ae_rawGermLaw hf x hx hF (hs.mono fun ω hω w => ?_)
  refine (e .sphere Ω x ω (P543.sampleOf x ω w) (fun j p => ?_) a z ha).trans hω
  simp [P543.sampleOf, P556.chartAt, P589.forwardStage, gaugeMap]

end CriticalFK.P1761
#print axioms CriticalFK.P1761.L8_2_repaired_plan

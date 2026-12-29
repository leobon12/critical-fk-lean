import CriticalFK.P1816Chance
import CriticalFK.P1758Assemble
import CriticalFK.P1758Moved
import CriticalFK.P1758Few

/-! P1817: the repaired colour (`P1816.FairColour`) is enough for its users: law of the fields with the central loop, for ONE surface.
The proofs are those of `P1758Limit` and `P1758Laws`, with the fair colour of the surface x alone. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1817
open CriticalFK.I01 CriticalFK.P701 CriticalFK.P1602 CriticalFK.P1761 CriticalFK.S15 CriticalFK.P1758
open S10 (WallSample ValidSystem unmarked)
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

/-- The fair colour for one surface. -/
def FairAt (x : RawSurfaceData Ω) : Prop :=
  ∀ B : Set (Place × Loop), MeasurableSet B →
    x.primary.law {ω | centred x ω ∈ B ∧ markBlue (x.sphere ω)} = 2⁻¹ * x.primary.law {ω | centred x ω ∈ B}

/-- **State, loops, height and central loop, and then the added field.** -/
theorem centred_law_at (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hB : FairAt x) (hx : IsSurface .free x) :
    haveI := (P513.FieldCompanionExtension_of hC h6).1
    (surfaceLaw .marks x).map (fun s => (centred x s.1,s.2)) =
      (x.primary.law.map (centred x)) ⊗ₘ (addedKernel.comap Prod.fst measurable_fst) := by
  have hK := (P513.FieldCompanionExtension_of hC h6).1
  have : IsProbabilityMeasure x.primary.law := (P589.surface_core .free x hx).1
  have hq := centred_measurable hx
  have := (Measure.isProbabilityMeasure_map_iff (μ := x.primary.law) hq.aemeasurable).2 inferInstance
  have hv : Measurable fun ω => markedTarget (x.sphere ω) (x.height ω) :=
    P705.markedTarget_measurable.comp (hx.1.2.1.prodMk hx.1.2.2.1)
  have hbit : MeasurableSet {ω | markBlue (x.sphere ω)} := hx.1.2.1 P589.Colours.markBlue_measurable
  -- half of the law on each colour
  have hT : (x.primary.law.restrict {ω | markBlue (x.sphere ω)}).map (centred x) = (2⁻¹ : ℝ≥0∞) • x.primary.law.map (centred x) := by
    refine Measure.ext fun B hBm => ?_
    rw [Measure.map_apply hq hBm, Measure.restrict_apply (hq hBm), Measure.smul_apply, Measure.map_apply hq hBm]
    exact hB B hBm
  have hF : (x.primary.law.restrict {ω | markBlue (x.sphere ω)}ᶜ).map (centred x) = (2⁻¹ : ℝ≥0∞) • x.primary.law.map (centred x) := by
    refine Measure.ext fun B hBm => ?_
    have h1 := congrArg (fun μ : Measure (Place × Loop) => μ B) hT
    simp only [Measure.map_apply hq hBm, Measure.restrict_apply (hq hBm), Measure.smul_apply, smul_eq_mul] at h1 ⊢
    have h2 := measure_inter_add_sdiff (μ := x.primary.law) (centred x ⁻¹' B) hbit
    rw [h1] at h2
    have h3 : (2⁻¹ : ℝ≥0∞) * x.primary.law (centred x ⁻¹' B) + 2⁻¹ * x.primary.law (centred x ⁻¹' B) = x.primary.law (centred x ⁻¹' B) := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    exact (ENNReal.add_right_inj (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))).1 (h2.trans h3.symm)
  have hm : Measurable fun s : Ω × S10.WallSample => (centred x s.1,s.2) := (hq.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext fun A hA => ?_
  let φ : (Place × Loop) → S10.WallSample → ℝ≥0∞ := fun q w => A.indicator 1 (q,w)
  have hφ : Measurable (Function.uncurry φ) := measurable_one.indicator hA
  have hs : ∀ q, Measurable (φ q) := fun q => hφ.comp measurable_prodMk_left
  let F : Bool → Place × Loop → ℝ≥0∞ := fun b q => ∫⁻ w, φ q (P705.paintTarget (q.1.1,(q.2,b),q.1.2) w) ∂fieldCompanionKernel q.1.1
  have hFm : ∀ b, Measurable (F b) := fun b => by
    have h1 : Measurable fun p : (Place × Loop) × S10.WallSample => ((p.1.1.1,(p.1.2,b),p.1.1.2) : MarkedTarget) := by fun_prop
    exact Measurable.lintegral_kernel_prod_right' (κ := fieldCompanionKernel.comap (fun q : Place × Loop => q.1.1) (by fun_prop))
      (f := fun p : (Place × Loop) × S10.WallSample => φ p.1 (P705.paintTarget (p.1.1.1,(p.1.2,b),p.1.1.2) p.2))
      (hφ.comp (measurable_fst.prodMk (P705.paintTarget_measurable.comp (h1.prodMk measurable_snd))))
  have hsum : ∀ q, 2⁻¹ * F true q + 2⁻¹ * F false q = ∫⁻ w, φ q w ∂addedKernel q.1 := fun q => by
    have e : F true q + F false q = ∫⁻ w, φ q (flipSample w) ∂fieldCompanionKernel q.1.1 + ∫⁻ w, φ q w ∂fieldCompanionKernel q.1.1 := by
      have mp : ∀ b, Measurable fun w => φ q (P705.paintTarget (q.1.1,(q.2,b),q.1.2) w) := fun b =>
        (hs q).comp (P705.paintTarget_measurable.comp measurable_prodMk_left)
      rw [← lintegral_add_left (mp true), ← lintegral_add_left (f := fun w => φ q (flipSample w)) ((hs q).comp P589.Colours.flipSample_measurable)]
      refine lintegral_congr fun w => ?_
      by_cases h : wallBlue q.2 (pt 0) w <;> simp [P705.paintTarget, h, add_comm]
    rw [added_lintegral q.1 (hs q), ← mul_add, ← mul_add, e]
  rw [Measure.map_apply hm hA, ← lintegral_indicator_one (hm hA), P705.surface_target_law hx, Measure.lintegral_compProd
    (measurable_one.indicator (hm hA)), Measure.compProd_apply hA]
  have e1 : ∀ ω, ∫⁻ w, ((fun s : Ω × S10.WallSample => (centred x s.1,s.2)) ⁻¹' A).indicator 1 (ω,w)
      ∂(P705.targetKernel.comap _ hv) ω = F (decide (markBlue (x.sphere ω))) (centred x ω) := fun ω => by
    rw [Kernel.comap_apply, P705.targetKernel_apply]
    exact lintegral_map (hs (centred x ω)) (P705.paintTarget_measurable.comp measurable_prodMk_left)
  simp_rw [e1]
  rw [← lintegral_add_compl _ hbit]
  have e2 : ∫⁻ ω in {ω | markBlue (x.sphere ω)}, F (decide (markBlue (x.sphere ω))) (centred x ω) ∂x.primary.law =
      ∫⁻ q, 2⁻¹ * F true q ∂x.primary.law.map (centred x) := by
    rw [lintegral_const_mul _ (hFm true), ← smul_eq_mul, ← lintegral_smul_measure, ← hT, lintegral_map (hFm true) hq]
    exact setLIntegral_congr_fun hbit fun ω hω => by
      have h : markBlue (x.sphere ω) := hω
      simp [h]
  have e3 : ∫⁻ ω in {ω | markBlue (x.sphere ω)}ᶜ, F (decide (markBlue (x.sphere ω))) (centred x ω) ∂x.primary.law =
      ∫⁻ q, 2⁻¹ * F false q ∂x.primary.law.map (centred x) := by
    rw [lintegral_const_mul _ (hFm false), ← smul_eq_mul, ← lintegral_smul_measure, ← hF, lintegral_map (hFm false) hq]
    exact setLIntegral_congr_fun hbit.compl fun ω hω => by
      have h : ¬ markBlue (x.sphere ω) := hω
      simp [h]
  rw [e2, e3, ← lintegral_add_left ((hFm true).const_mul _)]
  refine lintegral_congr fun q => ?_
  rw [hsum q, Kernel.comap_apply, ← lintegral_indicator_one (measurable_prodMk_left hA)]
  rfl

theorem view_full_at (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hB : FairAt x) (hx : IsSurface .free x) :
    viewLaw x = (fullLaw x).map P1758.viewOf := by
  have hK := P513.FieldCompanionExtension_of hC h6
  have hm : Measurable fun s : Ω × WallSample => (centred x s.1,s.2) :=
    ((centred_measurable hx).comp measurable_fst).prodMk measurable_snd
  rw [P1758.fullLaw, ← centred_law_at hC h6 hB hx, Measure.map_map viewOf_measurable hm]
  exact AEMeasurable.map_map_of_aemeasurable rootView_measurable.aemeasurable (P705.fieldInput_aemeasurable hK hx)

theorem view_fields_at (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hB : FairAt x) (hx : IsSurface .free x) :
    (viewLaw x).map Prod.fst = (sampleLaw x).map fieldsOf := by
  rw [view_full_at hC h6 hB hx, Measure.map_map measurable_fst viewOf_measurable, ← full_drop hC h6 hx,
    Measure.map_map fieldsOf_measurable dropLoop_measurable]; rfl

/-- An almost sure property of the full record holds for the fields and the central loop. -/
theorem view_ae_at (hC : S02.CLE4SphereLaw) (h6 : S10.U6_1b) (hB : FairAt x) (hx : IsSurface .free x) {q : RootView → Prop}
    (h : ∀ᵐ t ∂fullLaw x, q (P1758.viewOf t)) : ∀ᵐ u ∂viewLaw x, q u := by
  have hK : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6).1
  have := law_prob hx
  have := (Measure.isProbabilityMeasure_map_iff (μ := x.primary.law) (centred_measurable hx).aemeasurable).2 inferInstance
  have := P189.state_standard
  have := ST3.loop_polish
  have := ST3.collection_polish
  have := P206.auxiliary_standardBorel
  have : IsProbabilityMeasure (fullLaw x) := by unfold fullLaw; infer_instance
  have : Nonempty ((Place × Loop) × WallSample) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have : fullLaw x univ = 1 := measure_univ
    rw [univ_eq_empty_iff.2 hn, measure_empty] at this
    exact zero_ne_one this
  rw [view_full_at hC h6 hB hx]
  exact Lib.N22_1.ae_map_pred_source_sigmaFinite viewOf_measurable h

end CriticalFK.P1817

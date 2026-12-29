import CriticalFK.S07StatementsMain

/-! Transfer from a geometric limit to the prescribed cut. If the coupling is drawn as
"first the cut, then the approximations given the cut", then integrals and almost-sure
statements about the limiting cut are the same in the coupling and for the cut alone.
No measurability is used: the marked-law tests read charts at random times. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

section General
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
  (ν : Measure α) (κ : Kernel α β) [IsMarkovKernel κ]

theorem lintegral_compProd_fst [SFinite ν] (f : α → ℝ≥0∞) :
    ∫⁻ x, f x.1 ∂(ν ⊗ₘ κ) = ∫⁻ a, f a ∂ν := by
  apply le_antisymm
  · obtain ⟨g, hg, hgf, he⟩ := exists_measurable_le_lintegral_eq (ν ⊗ₘ κ) (fun x => f x.1)
    rw [he, Measure.lintegral_compProd hg]
    refine lintegral_mono fun a => ?_
    calc ∫⁻ b, g (a, b) ∂κ a ≤ ∫⁻ _, f a ∂κ a := lintegral_mono fun b => hgf (a, b)
      _ = f a := by simp
  · obtain ⟨g, hg, hgf, he⟩ := exists_measurable_le_lintegral_eq ν f
    rw [he]
    calc ∫⁻ a, g a ∂ν = ∫⁻ a, ∫⁻ _, g a ∂κ a ∂ν := by simp
      _ = ∫⁻ x, g x.1 ∂(ν ⊗ₘ κ) :=
        (Measure.lintegral_compProd (hg.comp measurable_fst)).symm
      _ ≤ _ := lintegral_mono fun x => hgf x.1

/-- Restriction to an arbitrary event of the first coordinate. -/
theorem restrict_compProd_fst [IsFiniteMeasure ν] (S : Set α) :
    (ν ⊗ₘ κ).restrict (Prod.fst ⁻¹' S) = (ν.restrict S) ⊗ₘ κ := by
  ext B hB
  rw [Measure.restrict_apply hB, Measure.compProd_apply hB]
  apply le_antisymm
  · set T := toMeasurable ν S
    have hT : MeasurableSet T := measurableSet_toMeasurable ν S
    calc (ν ⊗ₘ κ) (B ∩ Prod.fst ⁻¹' S) ≤ (ν ⊗ₘ κ) (B ∩ Prod.fst ⁻¹' T) :=
          measure_mono (inter_subset_inter_right _ (preimage_mono (subset_toMeasurable ν S)))
      _ = ∫⁻ a, T.indicator (fun a => κ a (Prod.mk a ⁻¹' B)) a ∂ν := by
          rw [Measure.compProd_apply (hB.inter (measurable_fst hT))]
          refine lintegral_congr fun a => ?_
          by_cases ha : a ∈ T <;> simp [ha, preimage_inter, preimage_preimage]
      _ = ∫⁻ a in S, κ a (Prod.mk a ⁻¹' B) ∂ν := by
          rw [lintegral_indicator hT, Measure.restrict_toMeasurable (measure_ne_top ν S)]
  · set M := toMeasurable (ν ⊗ₘ κ) (B ∩ Prod.fst ⁻¹' S)
    have hM : MeasurableSet M := measurableSet_toMeasurable _ _
    have hle : ∀ᵐ a ∂ν.restrict S, κ a (Prod.mk a ⁻¹' B) ≤ κ a (Prod.mk a ⁻¹' M) := by
      rw [ae_restrict_iff (measurableSet_le (Kernel.measurable_kernel_prodMk_left hB)
        (Kernel.measurable_kernel_prodMk_left hM))]
      exact ae_of_all _ fun a ha => measure_mono fun b hb =>
        subset_toMeasurable (ν ⊗ₘ κ) _ ⟨hb, ha⟩
    calc ∫⁻ a in S, κ a (Prod.mk a ⁻¹' B) ∂ν ≤ ∫⁻ a in S, κ a (Prod.mk a ⁻¹' M) ∂ν :=
          lintegral_mono_ae hle
      _ ≤ ∫⁻ a, κ a (Prod.mk a ⁻¹' M) ∂ν := setLIntegral_le_lintegral _ _
      _ = (ν ⊗ₘ κ) (B ∩ Prod.fst ⁻¹' S) := by
          rw [← Measure.compProd_apply hM, measure_toMeasurable]

end General

/-- The coupling drawn from the prescribed cut `ν` and the kernel of approximations. -/
def drawnCoupling (ν : Measure CutSample) (κ : Kernel CutSample (ℕ → CutSample)) :
    Measure LimitSample := (ν ⊗ₘ κ).map Prod.swap

variable {ν : Measure CutSample} {κ : Kernel CutSample (ℕ → CutSample)} [IsMarkovKernel κ]

theorem setLIntegral_drawn [IsFiniteMeasure ν] (S : Set CutSample) (f : CutSample → ℝ≥0∞) :
    ∫⁻ w in Prod.snd ⁻¹' S, f w.2 ∂drawnCoupling ν κ = ∫⁻ p in S, f p ∂ν := by
  have h : (drawnCoupling ν κ).restrict (Prod.snd ⁻¹' S) =
      ((ν.restrict S) ⊗ₘ κ).map Prod.swap := by
    rw [← restrict_compProd_fst ν κ S]
    exact MeasurableEquiv.prodComm.restrict_map (ν ⊗ₘ κ) (Prod.snd ⁻¹' S)
  rw [h]
  exact (lintegral_map_equiv (fun w : LimitSample => f w.2) MeasurableEquiv.prodComm).trans
    (lintegral_compProd_fst (ν.restrict S) κ f)

theorem ae_of_ae_drawn [SFinite ν] {R : CutSample → Prop}
    (h : ∀ᵐ w ∂drawnCoupling ν κ, R w.2) : ∀ᵐ p ∂ν, R p := by
  have h1 : ∀ᵐ x ∂(ν ⊗ₘ κ), R x.1 := ae_of_ae_map measurable_swap.aemeasurable h
  exact (Measure.ae_ae_of_ae_compProd h1).mono fun p hp => (hp.exists).elim fun _ hb => hb

theorem map_snd_drawn [SFinite ν] : (drawnCoupling ν κ).map Prod.snd = ν := by
  rw [drawnCoupling, Measure.map_map measurable_snd measurable_swap]
  exact Measure.fst_compProd ν κ

theorem ae_drawn_of_ae [SFinite ν] {R : CutSample → Prop} (h : ∀ᵐ p ∂ν, R p) :
    ∀ᵐ w ∂drawnCoupling ν κ, R w.2 :=
  ae_of_ae_map measurable_snd.aemeasurable (by rwa [map_snd_drawn])

omit [IsMarkovKernel κ] in
theorem sfinite_of_drawn [h : IsProbabilityMeasure (drawnCoupling ν κ)] : SFinite ν := by
  by_contra hν
  have h0 : drawnCoupling ν κ = 0 := by
    rw [drawnCoupling, Measure.compProd_of_not_sfinite ν κ hν, Measure.map_zero]
  have h1 := h.measure_univ
  simp [h0] at h1

theorem isProbabilityMeasure_of_drawn [IsProbabilityMeasure (drawnCoupling ν κ)] :
    IsProbabilityMeasure ν := by
  have : SFinite ν := sfinite_of_drawn (κ := κ)
  rw [← map_snd_drawn (ν := ν) (κ := κ)]
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 ‹_›

theorem FullMarkedLaw.of_drawn [IsFiniteMeasure ν]
    (h : FullMarkedLaw (drawnCoupling ν κ) limitBranch) : FullMarkedLaw ν (cutReadout 2) := by
  intro n pick hp hi f h1 h2 h3 A hA hJ
  have := h n pick hp hi f h1 h2 h3 A hA hJ
  exact (setLIntegral_drawn ((fun p => branchPath (cutReadout 2 p)) ⁻¹' A)
    (fun p => ∏ i, branchJumpPayload (cutReadout 2 p)
      (pick (branchPath (cutReadout 2 p)) i) (f i))).symm.trans (this.trans
    (setLIntegral_drawn ((fun p => branchPath (cutReadout 2 p)) ⁻¹' A)
      (fun p => ∏ i, branchJumpKernel (cutReadout 2 p)
        (pick (branchPath (cutReadout 2 p)) i) (f i))))

theorem markedFactorizationOn_of_drawn [IsFiniteMeasure ν] {X : CutSample → S05.E}
    {τ : S05.E → ℝ≥0} {past : MeasurableSpace S05.E}
    (h : S05.MarkedFactorizationOn 2 (drawnCoupling ν κ) (fun w => X w.2) τ past) :
    S05.MarkedFactorizationOn 2 ν X τ past := by
  intro n pick hp hi F h1 h2 h3 G h4 h5 h6 A hA hs
  have := h n pick hp hi F h1 h2 h3 G h4 h5 h6 A hA (ae_drawn_of_ae hs)
  exact (setLIntegral_drawn (X ⁻¹' A) (fun p => S05.postValue (X p) (τ (X p)) F *
      ∏ i, S05.jumpPayload (X p) (pick (X p) i) (G i))).symm.trans (this.trans
    (setLIntegral_drawn (X ⁻¹' A)
      (fun p => (∫⁻ d, F d ∂S05.J 2 ((X p).lengths.val (τ (X p)))) *
        ∏ i, S05.jumpKernel 2 (X p) (pick (X p) i) (G i))))

theorem MarkedPastLaw.of_drawn [IsFiniteMeasure ν]
    (h : MarkedPastLaw (drawnCoupling ν κ) limitBranch) : MarkedPastLaw ν (cutReadout 2) :=
  ⟨fun t => markedFactorizationOn_of_drawn (X := fun p => (cutReadout 2 p).exploration) (h.1 t),
    fun τ hτ hs => markedFactorizationOn_of_drawn (X := fun p => (cutReadout 2 p).exploration)
      (h.2 τ hτ (ae_drawn_of_ae hs))⟩

end CriticalFK.S07

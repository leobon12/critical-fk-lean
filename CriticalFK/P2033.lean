import CriticalFK.P2033List

/-! P2033: **`P1550.Gap1`**: private pools for the central loop in finitely many disjoint windows. The exact chances of the loops in the windows
(as `P1817.chances_one_at`, for any window) and the pools from `P2033Pool`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P2033
open CriticalFK.I01 CriticalFK.P701 CriticalFK.P1758 CriticalFK.P1817 CriticalFK.S15 CriticalFK.P1761
open CriticalFK.P1602 (RootView rootView)
open S10 (WallSample AuxiliaryField LocalAuxiliaryField auxiliaryLaw)
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

/-- The sum over the central loop of the event that it is the loop j of the list. -/
theorem one_loop {U : Window} {R : LocalAuxiliaryField U → AuxiliaryField} {Λ : Fld U × Loop → ℝ} {g : Shape} {ℓ : ST2.State × Loop → ℝ} {r : Place × WallSample}
    (h : Fits R Λ g ℓ r) (hs : Single r.1.1.2) (j : ℕ) (A : Set Both) {E : Set ((Place × Loop) × WallSample)}
    (hE : ∀ l, ((r.1,l),r.2) ∈ E ↔ fieldsOf r ∈ A ∧ wgt R Λ g (S16.localFields U (fieldsOf r)) j ≠ 0 ∧ l = loopIn R (S16.localFields U (fieldsOf r)) j)
    (hm : Measurable fun l => E.indicator (fun t => loopWeight g ℓ t.1.1 t.1.2) ((r.1,l),r.2)) :
    ∫⁻ l, E.indicator (fun t => loopWeight g ℓ t.1.1 t.1.2) ((r.1,l),r.2) ∂S08.loopCounting r.1.1.2 =
      A.indicator (fun F => wgt R Λ g (S16.localFields U F) j) (fieldsOf r) := by
  by_cases hA : fieldsOf r ∈ A
  · by_cases hj : wgt R Λ g (S16.localFields U (fieldsOf r)) j = 0
    · rw [indicator_of_mem hA, hj]
      refine (lintegral_congr fun l => ?_).trans lintegral_zero
      exact indicator_of_notMem (fun hc => ((hE l).1 hc).2.1 hj) _
    · obtain ⟨-, i, h1, h2⟩ := h.there j hj
      rw [counting_one hs i hm, indicator_of_mem hA, h2]
      · exact indicator_of_mem (show ((r.1,occurrenceLoop i),r.2) ∈ E from (hE _).2 ⟨hA, hj, h1⟩) _
      intro l hl
      exact indicator_of_notMem (fun hc => hl (((hE l).1 hc).2.2.trans h1.symm)) _
  · rw [indicator_of_notMem hA]
    refine (lintegral_congr fun l => ?_).trans lintegral_zero
    exact indicator_of_notMem (fun hc => hA ((hE l).1 hc).1) _

/-- **`P1550.Gap1`** from named steps. -/
theorem Gap1_from (hS2 : CriticalFK.S43.U6_1a_signs) (hC : CriticalFK.S02.CLE4SphereLaw) (hP6 : CriticalFK.S10.P6_1) (h9 : CriticalFK.S08.P5_9) :
    CriticalFK.P1550.Gap1 := by
  intro Ω _ x hx hP n U _ hU
  have H : P1761.WallInputs := ⟨P201.U6_1a_new, hS2, hC, P202.U6_1c_disk_of P201.U6_1a_new, P200.U6_1c_removal_of, hP6⟩
  have h6 := H.six.1
  have hh := H.six.2.1
  have hB : FairAt x := FairColour_of h9 Ω x hx hP
  obtain ⟨ℓ, hℓ, hpos⟩ := exists_length (P189.length_core h9.1 P192.intrinsic_version_closed)
  choose Λ mΛ hΛ using fun i => exists_reader hC h9 (U i)
  choose R mR hR using fun i => good_reader h6 hh (U i)
  obtain ⟨g, Z, hZ, hc⟩ := P1816.CentralChance_of ℓ hℓ Ω x hx hP
  have hK : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6).1
  have := placeLaw_prob hx
  have := law_prob hx
  have := (Measure.isProbabilityMeasure_map_iff (μ := x.primary.law) (centred_measurable hx).aemeasurable).2 inferInstance
  have hS : placeLaw x ≪ sphereLoops.prod (gaussianReal 0 1) := (target_law hC hx).2.1
  have hG : ∀ᵐ r ∂sampleLaw x, Single r.1.1.2 ∧ ∀ i, Fits (R i) (Λ i) g ℓ r :=
    fits_ae H hR hℓ.borel (fun i => hΛ i ℓ hℓ) hpos hS (total_ae hℓ.borel hZ hc hx)
  have ip : IsProbabilityMeasure (sampleLaw x) := by unfold sampleLaw; infer_instance
  let ν := (sampleLaw x).map fieldsOf
  have iν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff fieldsOf_measurable.aemeasurable).2 ip
  have hZ' : Measurable fun r : Place × WallSample => Z r.1 := hZ.comp measurable_fst
  let μ := ((sampleLaw x).withDensity fun r => Z r.1).map fieldsOf
  have hμ : μ ≪ ν := (withDensity_absolutelyContinuous _ _).map fieldsOf_measurable
  have hs : SFinite μ := by
    have : SFinite ((sampleLaw x).withDensity fun r => Z r.1) := inferInstance
    exact inferInstance
  have hfull : ∀ᵐ t ∂fullLaw x, Single (dropLoop t).1.1.2 ∧ ∀ i, Fits (R i) (Λ i) g ℓ (dropLoop t) := by
    have hG' := hG
    rw [← full_drop hC h6 hx] at hG'
    exact ae_of_ae_map dropLoop_measurable.aemeasurable hG'
  have hcount : ∀ᵐ t ∂fullLaw x, t.1 ∈ Counted := P599.ae_fst_compProd _ _ (centre_counted hx)
  have hf : ∀ i j, Measurable fun l => loopIn (R i) l j := fun i j => loopIn_measurable hh (mR i) j
  have hw : ∀ i j, Measurable fun l => wgt (R i) (Λ i) g l j := fun i j => wgt_measurable hh (mR i) (mΛ i) j
  have := viewLaw_prob (P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6)) hx
  refine ⟨_, pools_right (U := U) (f := fun i => loopIn (R i)) (w := fun i => wgt (R i) (Λ i) g) hU hf hw (fun i l => wgt_fin l)
    (Measure.measurable_rnDeriv μ ν) (fun i => ?_) (fun i => ?_) (fun i => ?_) fun i j A hA => ?_⟩
  · exact view_ae_at hC h6 hB hx (hfull.mono fun t ht j hj => ((ht.2 i).there j hj).1)
  · exact view_ae_at hC h6 hB hx (hfull.mono fun t ht j k hj hk => (ht.2 i).once j k hj.1 hk.1 (hj.2.symm.trans hk.2))
  · refine view_ae_at hC h6 hB hx ?_
    filter_upwards [hfull, hcount] with t ht hc' hl
    obtain ⟨k, hk⟩ : ∃ k : Occurrence t.1.1.1.2, occurrenceLoop k = t.1.2 := counted_iff.1 hc'
    have hl : t.1.2.trace ⊆ onSphere (U i) := hl
    obtain ⟨j, h1, h2⟩ := (ht.2 i).all k (hk.symm ▸ hl)
    exact ⟨j, h1, hk.symm.trans h2⟩
  · have hE : MeasurableSet (Prod.fst ⁻¹' A ∩ {u | Hit U (fun i => loopIn (R i)) (fun i => wgt (R i) (Λ i) g) u (i,j)}) :=
      (measurable_fst hA).inter (hit_measurable' (U := U) hf hw (i,j))
    have hφ : Measurable fun F : Both => wgt (R i) (Λ i) g (S16.localFields (U i) F) j := (hw i j).comp (P589.localFields_measurable _)
    have hφA := hφ.indicator hA
    have hlw := loopWeight_measurable g hℓ.borel
    rw [view_fields_at hC h6 hB hx, view_full_at hC h6 hB hx, Measure.map_apply viewOf_measurable hE,
      full_apply hC h6 hℓ.borel hZ hc hx (viewOf_measurable hE)]
    calc _ = ∫⁻ r, Z r.1 * A.indicator (fun F => wgt (R i) (Λ i) g (S16.localFields (U i) F) j) (fieldsOf r) ∂sampleLaw x := by
          refine lintegral_congr_ae (hG.mono fun r hr => ?_)
          refine congrArg (Z r.1 * ·) (one_loop (hr.2 i) hr.1 j A (fun l => Iff.rfl) ?_)
          exact ((hlw.comp measurable_fst).indicator (viewOf_measurable hE)).comp (by fun_prop)
      _ = ∫⁻ F, A.indicator (fun F => wgt (R i) (Λ i) g (S16.localFields (U i) F) j) F ∂μ := by
          rw [lintegral_map hφA fieldsOf_measurable]
          exact (lintegral_withDensity_eq_lintegral_mul _ hZ' (hφA.comp fieldsOf_measurable)).symm
      _ = ∫⁻ F, μ.rnDeriv ν F * A.indicator (fun F => wgt (R i) (Λ i) g (S16.localFields (U i) F) j) F ∂ν := by
          conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν hμ]
          exact lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) hφA
      _ = _ := by
          rw [← lintegral_indicator hA]
          refine lintegral_congr fun F => ?_
          by_cases hF : F ∈ A <;> simp [indicator, hF]

end CriticalFK.P2033

/-- **`P1550.Gap1`.** -/
theorem CriticalFK.P2033.Gap1_of (r2 : CriticalFK.S43.U6_1a_signs) (r3 : CriticalFK.S02.CLE4SphereLaw) (r6 : CriticalFK.S10.P6_1) (r7 : CriticalFK.S08.P5_9) :
    CriticalFK.P1550.Gap1 := CriticalFK.P2033.Gap1_from r2 r3 r6 r7
#print axioms CriticalFK.P2033.Gap1_of

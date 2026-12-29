import CriticalFK.P1942Defs

/-! P1965: every law of valid records with the right marginals gives `P1942.IsRec`. The proof is the one of `P1699.records`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1965
open ST3 S08 P495 P1699

theorem isRec_of (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw) {J : Measure CutRecord}
    (j₁ : J.map Prod.fst = criticalDecoratedPalm) (j₂ : J.map recordPair = pairsLaw) (jv : ∀ᵐ r ∂J, r.Valid 2) : P1942.IsRec J := by
  have hσ : SigmaFinite J := record_sigmaFinite j₂
  have := P189.record_standard
  have : PolishSpace LoopCollection := collection_polish
  have : PolishSpace Loop := loop_polish
  have hgood := good_of_law h9 hL hC j₁ j₂ jv
  have hpalm : ∀ᵐ r ∂J, PalmGood r.1 := ae_of_ae_map measurable_fst.aemeasurable (by rw [j₁]; exact palm_good hC h9)
  let Q : Measure (CutRecord × Marks) := J ⊗ₘ freeMarks
  have hQ : Q.map Prod.fst = J := Measure.fst_compProd J freeMarks
  have lift {p : CutRecord → Prop} (h : ∀ᵐ r ∂J, p r) : ∀ᵐ x ∂Q, p x.1 := by
    rw [← hQ] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have hmarks : ∀ᵐ x ∂Q, ST2.DistinctMarks x.2 ∧ x.2 2 ∉ x.1.1.2.2.1.trace := by
    have hm : MeasurableSet {x : CutRecord × Marks | ST2.DistinctMarks x.2 ∧ x.2 2 ∉ x.1.1.2.2.1.trace} := by
      have ht : Measurable (fun x : CutRecord × Marks => (x.1.1.2.2.1, x.2 2)) :=
        measurable_fst.fst.snd.snd.fst.prodMk ((measurable_pi_apply 2).comp measurable_snd)
      exact (measurable_snd P49.measurableSet_distinct).inter (ht P170.measurableSet_trace).compl
    exact (Measure.ae_compProd_iff hm).2 (hpalm.mono fun r hr => hr.distinct.and (third_off hr))
  have m1 : Measurable fun x : CutRecord × Marks => P623.movedPalm x.1.1 x.2 :=
    P782.measurable_movedPalm.comp (measurable_fst.fst.prodMk measurable_snd)
  have hlaw : Q.map (fun x => P623.movedPalm x.1.1 x.2) = criticalDecoratedPalm := by
    conv_rhs => rw [← palm_refresh hC h9]
    refine Measure.ext fun A hA => ?_
    have hk : Measurable (fun x => P623.palmRefresh x A) := (Measure.measurable_coe hA).comp P782.measurable_palmRefresh
    rw [Measure.map_apply m1 hA, Measure.bind_apply hA P782.measurable_palmRefresh.aemeasurable, ← j₁,
      lintegral_map hk measurable_fst]
    refine (Measure.compProd_apply (m1 hA)).trans (lintegral_congr fun r => ?_)
    exact (P782.palmRefresh_apply r.1 hA).symm
  have hvalid : ∀ᵐ x ∂Q, (P782.moveRecord x).Valid 2 := by
    filter_upwards [lift hpalm, lift jv, hmarks] with x h1 h2 h3
    exact P782.moved_valid h2 h1.simple h3.1 h3.2
  have mM := P782.measurable_moveRecord
  have hmv : ∀ᵐ r ∂Q.map P782.moveRecord, r.Valid 2 := by
    rcases (isEmpty_or_nonempty (CutRecord × Marks)).symm with h0 | h0
    · exact MoT.S15O3.ae_map_law mM.aemeasurable hvalid
    · have h1 : Q = 0 := Measure.eq_zero_of_isEmpty _
      simp [h1]
  have k1 : (Q.map P782.moveRecord).map Prod.fst = criticalDecoratedPalm := by
    rw [Measure.map_map measurable_fst mM]; exact hlaw
  have k2 : (Q.map P782.moveRecord).map recordPair = pairsLaw := by
    rw [Measure.map_map measurable_recordPair mM, ← j₂]
    conv_rhs => rw [← hQ, Measure.map_map measurable_recordPair measurable_fst]
    rfl
  exact ⟨hσ, j₁, j₂, hpalm.and hgood, hlaw, ae_of_ae_map mM.aemeasurable (good_of_law h9 hL hC k1 k2 hmv)⟩

end CriticalFK.P1965
#print axioms CriticalFK.P1965.isRec_of

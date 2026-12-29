import CriticalFK.P567TransportProof

/-! P567: `HasTransport` (reference measure, all transports, stability of the density). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P567
open I01

theorem transport_of (hs : ShiftFormula) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) {ξ : ℝ} (h : FieldStable x) (hK : RegionKernels x ξ) {L : Layout} (hL : L.Admissible) :
    HasTransport x ξ L := by
  have : IsProbabilityMeasure x.law := hx.2.1
  have : IsFiniteMeasure (ordinaryFieldLaw x) := P513.fieldLaw_finite x hx.2.2.2.1
  have hG := P513.OrdinaryGivenFields_of Ω x hx
  have hGm := hG.1
  have : IsFiniteMeasure (ordinaryProposalLaw x) := by
    rw [P565.proposalLaw_eq x hx.2.2.2.1 hx.2.2.2.2.1 hGm]; infer_instance
  have : IsFiniteMeasure (fieldLaw x) := by unfold fieldLaw; infer_instance
  have : Nonempty Ω := x.law.nonempty_of_neZero
  have : Nonempty (OrdinaryFieldSample Ω) :=
    ⟨(Classical.arbitrary Ω, (reduceField S10.commonPeriod 0, fun _ => none))⟩
  have hg := P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1
  obtain ⟨r0, r1, r2, r3⟩ := refLaw_facts hx h
  refine ⟨refLaw x, resample x hx ξ L, ⟨r0, r1, r2⟩, fun c a => ?_, fun M => ?_, fun c hc a => ?_, fun K hKf b hb => ?_⟩
  · unfold resample
    split_ifs <;> infer_instance
  · let l : Fin (L.count+1) → ℝ := fun a => Real.exp (M + S16.shiftEnergy (L.recipe a).shift / 2)
    have hl : 0 < ∑ a, l a := Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
    refine ⟨Real.toNNReal (∑ a, l a), Real.toNNReal_pos.2 hl, fun c hc a S hS hSM => ?_⟩
    refine (resample_le hx hs h hK hL M hc a hS hSM).trans ?_
    refine Measure.le_iff.2 fun B _ => ?_
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (Finset.single_le_sum (f := l) (fun a _ => (Real.exp_pos _).le) (Finset.mem_univ a))) _
  · filter_upwards [resample_reading hx hs h hK hL hc a] with ω hω
    filter_upwards [hω] with ω' h'
    exact ⟨congrArg Prod.fst h', congrArg (fun v => v.2.1) h', congrArg (fun v => v.2.2) h'⟩
  · choose G hGme hGt hGs using fun a => h.2.2.2 (L.recipe a) (hL a).1 K hKf b hb
    refine ⟨fun N => ⋂ a, (fun ω : OrdinaryProposalSample Ω => ordinaryFields x ω.1) ⁻¹' G a N,
      fun N => MeasurableSet.iInter fun a => (hg.comp measurable_fst) (hGme a N), ?_, fun N c h1 h2 a => ?_⟩
    · have hsum : Tendsto (fun N => ∑ a, fieldLaw x (G a N)ᶜ) atTop (𝓝 0) := by
        have := tendsto_finsetSum Finset.univ fun a (_ : a ∈ Finset.univ) => hGt a
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun N => ?_
      change ordinaryProposalLaw x (⋂ a, _)ᶜ ≤ _
      rw [compl_iInter]
      refine (measure_iUnion_le _).trans ((tsum_fintype _).trans_le (Finset.sum_le_sum fun a _ => le_of_eq ?_))
      have e : (ordinaryProposalLaw x).map Prod.fst = ordinaryFieldLaw x := by
        rw [P565.proposalLaw_eq x hx.2.2.2.1 hx.2.2.2.2.1 hGm]
        exact Measure.fst_compProd _ _
      unfold fieldLaw
      rw [← e, Measure.map_map hg measurable_fst, Measure.map_apply (hg.comp measurable_fst) (hGme a N).compl]
      rfl
    · have hm : MeasurableSet (⋂ a, (fun ω : OrdinaryProposalSample Ω => ordinaryFields x ω.1) ⁻¹' G a N) :=
        MeasurableSet.iInter fun a => (hg.comp measurable_fst) (hGme a N)
      have h3 := lift_ae hx ((ae_restrict_iff' (hGme a N)).1 (hGs a N c h1 h2))
      refine (ae_restrict_iff' hm).2 ?_
      by_cases hc : Safe c
      · filter_upwards [h3, r3, resample_ae hx hs h hK hL hc a r3, resample_reading hx hs h hK hL hc a] with ω a1 a2 a3 a4 hω
        filter_upwards [a3, a4] with ω' b1 b2
        have b3 : ordinaryFields x ω'.1 = S16.changedFields ((L.recipe a).placed (actualShell c)) (ordinaryFields x ω.1) :=
          congrArg Prod.fst b2
        rw [a2, b1, b3]
        exact (a1 (mem_iInter.1 hω a)).2
      · exact h3.mono fun ω a1 hω => absurd (a1 (mem_iInter.1 hω a)).1 hc

end CriticalFK.P567

#print axioms CriticalFK.P567.transport_of

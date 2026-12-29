import CriticalFK.P567TransportMain
import CriticalFK.P567Choice

/-! P567: `HasTransport` from the shift formula, the stability of the density and the region kernels. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P567
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- Density of `refFields` against the field law. -/
def wt (x : OrdinaryData Ω) (F : FieldPair) : ℝ≥0∞ := ((fieldLaw x).rnDeriv refFields F)⁻¹

theorem wt_measurable (x : OrdinaryData Ω) : Measurable (wt x) := (Measure.measurable_rnDeriv _ _).inv

/-- The reference measure on the samples with pools. -/
def refLaw (x : OrdinaryData Ω) : Measure (OrdinaryProposalSample Ω) :=
  (ordinaryProposalLaw x).withDensity fun ω => wt x (ordinaryFields x ω.1)

theorem fieldLaw_wt {x : OrdinaryData Ω} [IsFiniteMeasure (fieldLaw x)] (h : FieldStable x) :
    (fieldLaw x).withDensity (wt x) = refFields ∧ (∀ᵐ F ∂fieldLaw x, wt x F ≠ 0) ∧ ∀ᵐ F ∂fieldLaw x, wt x F ≠ ∞ := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have a1 : ∀ᵐ F ∂fieldLaw x, (fieldLaw x).rnDeriv refFields F ≠ 0 := (Measure.rnDeriv_pos h1).mono fun F hF => hF.ne'
  have a2 : ∀ᵐ F ∂refFields, (fieldLaw x).rnDeriv refFields F ≠ ∞ :=
    (Measure.rnDeriv_lt_top (fieldLaw x) refFields).mono fun F hF => hF.ne
  have e := withDensity_inv_same (Measure.measurable_rnDeriv (fieldLaw x) refFields) (h2.ae_le a1) a2
  rw [Measure.withDensity_rnDeriv_eq _ _ h1] at e
  exact ⟨e, Filter.Eventually.mono (h1.ae_le a2) fun F hF => ENNReal.inv_ne_zero.2 hF, a1.mono fun F hF => ENNReal.inv_ne_top.2 hF⟩

variable [StandardBorelSpace Ω]

section
variable {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {ξ : ℝ} [IsFiniteMeasure (ordinaryFieldLaw x)]
  [Nonempty (OrdinaryFieldSample Ω)]
include hx

theorem refLaw_facts [IsFiniteMeasure (ordinaryProposalLaw x)] [IsFiniteMeasure (fieldLaw x)] (h : FieldStable x) :
    SigmaFinite (refLaw x) ∧ ordinaryProposalLaw x ≪ refLaw x ∧ refLaw x ≪ ordinaryProposalLaw x ∧
      ∀ᵐ ω ∂ordinaryProposalLaw x, (ordinaryProposalLaw x).rnDeriv (refLaw x) ω =
        (fieldLaw x).rnDeriv refFields (ordinaryFields x ω.1) := by
  obtain ⟨-, w1, w2⟩ := fieldLaw_wt h
  have hf := P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1
  have hm : Measurable fun ω : OrdinaryProposalSample Ω => wt x (ordinaryFields x ω.1) :=
    (wt_measurable x).comp (hf.comp measurable_fst)
  have b1 := lift_ae hx w1
  have b2 := lift_ae hx w2
  have s1 : SigmaFinite (refLaw x) := SigmaFinite.withDensity_of_ne_top b2
  have s2 : ordinaryProposalLaw x ≪ refLaw x := withDensity_absolutelyContinuous' hm.aemeasurable b1
  refine ⟨s1, s2, withDensity_absolutelyContinuous _ _, ?_⟩
  have e := withDensity_inv_same hm b1 b2
  have r := Measure.rnDeriv_withDensity (refLaw x) hm.inv
  have e' : (refLaw x).withDensity (fun ω => wt x (ordinaryFields x ω.1))⁻¹ = ordinaryProposalLaw x := e
  rw [e'] at r
  exact Filter.Eventually.mono (s2.ae_le r) fun ω hω => hω.trans (inv_inv _)

theorem resample_eq {L : Layout} {c : S15.GridCode} (hc : Safe c) (a : Fin (L.count+1)) (ω : OrdinaryProposalSample Ω) :
    resample x hx ξ L c a ω = (condDistrib id (reading x ξ L c a) (ordinaryFieldLaw x) (target x ξ L c a ω)) ⊗ₘ
      (P565.proposalKernel x hx.2.2.2.1 hx.2.2.2.2.1 (P513.OrdinaryGivenFields_of Ω x hx).1) := by
  unfold resample
  rw [ite_eq_left hc, Kernel.comap_apply, Kernel.compProd_apply_eq_compProd_sectR]
  rfl

omit [Nonempty (OrdinaryFieldSample Ω)] in
/-- Integrals of the target readings on {pairing ≤ M} are bounded by integrals of the readings of one sample. -/
theorem target_le (hs : ShiftFormula) (h : FieldStable x) (hK : RegionKernels x ξ) {L : Layout} (hL : L.Admissible) (M : ℝ)
    {c : S15.GridCode} (hc : Safe c) (a : Fin (L.count+1)) {f : FieldPair × ((RetainedOrdinary (innerWindow shellGeometry) ×
      RetainedOrdinary (exteriorWindow shellGeometry)) × PassageProfiles) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, wt x (ordinaryFields x ω.1) * {F : FieldPair | pairing ((L.recipe a).placed (actualShell c)) F.1 ≤ M}.indicator 1
        (ordinaryFields x ω.1) * f (target x ξ L c a ω) ∂ordinaryProposalLaw x ≤
      ENNReal.ofReal (Real.exp (M + S16.shiftEnergy (L.recipe a).shift / 2)) *
        ∫⁻ ω, wt x (ordinaryFields x ω) * f (reading x ξ L c a ω) ∂ordinaryFieldLaw x := by
  have hg := P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1
  have hG := P513.OrdinaryGivenFields_of Ω x hx
  have := hG.1
  have : IsFiniteMeasure (fieldLaw x) := by unfold fieldLaw; infer_instance
  have hS : MeasurableSet {F : FieldPair | pairing ((L.recipe a).placed (actualShell c)) F.1 ≤ M} :=
    measurableSet_le ((pairing_measurable _).comp measurable_fst) measurable_const
  have hsb : Measurable fun F : FieldPair => (shift F.1 (L.height a : ℝ), F.2) :=
    (P02.measurable_shift.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd
  rw [P565.proposalLaw_eq x hx.2.2.2.1 hx.2.2.2.2.1 hG.1]
  refine Resample.read_le hg hG.2 (Q := P565.proposalKernel x hx.2.2.2.1 hx.2.2.2.2.1 hG.1)
    (ev := fun pool => pool (c, L.slot a, L.height a)) (measurable_pi_apply _) hsb (changed_measurable _) (fun ω => ?_)
    (supportedPair_measurable hx ξ (P1450.radius_pos c)) (profilesIn_measurable hx ξ _)
    (hK c hc _ _ _ (hL a).1 (hL a).2) (wt_measurable x) hS (fun J hJ => ?_) hf
  · exact Measure.infinitePi_map_eval (fun key : OrdinaryProposalKey =>
      ordinaryGivenFields x (shiftedOrdinaryFields x ω key.2.2)) (c, L.slot a, L.height a)
  · have e := (fieldLaw_wt h).1
    unfold fieldLaw at e
    rw [e]
    exact shift_le hs (hL a).1 M hc hS (fun F hF => hF) hJ

/-- Domination of one transport. -/
theorem resample_le (hs : ShiftFormula) (h : FieldStable x) (hK : RegionKernels x ξ) {L : Layout} (hL : L.Admissible) (M : ℝ)
    {c : S15.GridCode} (hc : Safe c) (a : Fin (L.count+1)) {S : Set (OrdinaryProposalSample Ω)} (hS : MeasurableSet S)
    (hSM : ∀ᵐ ω ∂ordinaryProposalLaw x, ω ∈ S → pairing ((L.recipe a).placed (actualShell c)) (ordinaryFields x ω.1).1 ≤ M) :
    ((refLaw x).restrict S).bind (resample x hx ξ L c a) ≤
      ENNReal.ofReal (Real.exp (M + S16.shiftEnergy (L.recipe a).shift / 2)) • refLaw x := by
  have hg := P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1
  have hG := P513.OrdinaryGivenFields_of Ω x hx
  have := hG.1
  have hw : Measurable fun ω : OrdinaryProposalSample Ω => wt x (ordinaryFields x ω.1) :=
    (wt_measurable x).comp (hg.comp measurable_fst)
  refine Measure.le_iff.2 fun B hB => ?_
  let κ := (condDistrib id (reading x ξ L c a) (ordinaryFieldLaw x)) ⊗ₖ
    Kernel.prodMkLeft _ (P565.proposalKernel x hx.2.2.2.1 hx.2.2.2.2.1 hG.1)
  have hκ w : κ w = (condDistrib id (reading x ξ L c a) (ordinaryFieldLaw x) w) ⊗ₘ
      (P565.proposalKernel x hx.2.2.2.1 hx.2.2.2.2.1 hG.1) := Kernel.compProd_apply_eq_compProd_sectR _ _ _
  have hκB : Measurable fun w => κ w B := κ.measurable_coe hB
  have m1 : Measurable fun ω => resample x hx ξ L c a ω B := Kernel.measurable_coe _ hB
  rw [Measure.bind_apply hB (Kernel.measurable _).aemeasurable, Measure.smul_apply, smul_eq_mul, ← lintegral_indicator hS]
  unfold refLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hw (m1.indicator hS)]
  have e := Resample.redraw hg hG.2 (Q := P565.proposalKernel x hx.2.2.2.1 hx.2.2.2.2.1 hG.1)
    (supportedPair_measurable hx ξ (P1450.radius_pos c)) (profilesIn_measurable hx ξ (place (actualShell c) '' L.region a))
    (wt_measurable x) hB
  rw [← P565.proposalLaw_eq x hx.2.2.2.1 hx.2.2.2.2.1 hG.1] at e
  rw [← e]
  refine (lintegral_mono_ae (hSM.mono fun ω hω => ?_)).trans
    ((target_le hx hs h hK hL M hc a hκB).trans (le_of_eq ?_))
  · change wt x _ * S.indicator _ ω ≤ _
    by_cases hωS : ω ∈ S
    · have : ordinaryFields x ω.1 ∈ {F : FieldPair | pairing ((L.recipe a).placed (actualShell c)) F.1 ≤ M} := hω hωS
      rw [indicator_of_mem hωS, indicator_of_mem this, resample_eq hx hc, hκ]
      simp
    · rw [indicator_of_notMem hωS, mul_zero]; exact zero_le
  · congr 1
    exact lintegral_congr fun ω => by rw [hκ]; rfl

/-- What is almost sure for the law is almost sure for the outputs. -/
theorem resample_ae [IsFiniteMeasure (ordinaryProposalLaw x)] [IsFiniteMeasure (fieldLaw x)] (hs : ShiftFormula)
    (h : FieldStable x) (hK : RegionKernels x ξ) {L : Layout} (hL : L.Admissible) {c : S15.GridCode} (hc : Safe c)
    (a : Fin (L.count+1)) {p : OrdinaryProposalSample Ω → Prop} (hp : ∀ᵐ ω ∂ordinaryProposalLaw x, p ω) :
    ∀ᵐ ω ∂ordinaryProposalLaw x, ∀ᵐ ω' ∂resample x hx ξ L c a ω, p ω' := by
  have hg := P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1
  obtain ⟨-, r1, r2, -⟩ := refLaw_facts hx h
  let S : ℕ → Set (OrdinaryProposalSample Ω) := fun M =>
    {ω | pairing ((L.recipe a).placed (actualShell c)) (ordinaryFields x ω.1).1 ≤ M}
  have hS M : MeasurableSet (S M) :=
    measurableSet_le ((pairing_measurable _).comp (hg.comp measurable_fst).fst) measurable_const
  have h1 : ∀ᵐ ω ∂refLaw x, ∀ M : ℕ, ω ∈ S M → ∀ᵐ ω' ∂resample x hx ξ L c a ω, p ω' := ae_all_iff.2 fun M =>
    (ae_restrict_iff' (hS M)).1 (P570.ae_of_bind_le
      (resample_le hx hs h hK hL M hc a (hS M) (Eventually.of_forall fun ω hω => hω)) (r2.ae_le hp))
  filter_upwards [r1.ae_le h1] with ω hω
  obtain ⟨M, hM⟩ := exists_nat_ge (pairing ((L.recipe a).placed (actualShell c)) (ordinaryFields x ω.1).1)
  exact hω M hM

/-- Almost every output has the prescribed readings. -/
theorem resample_reading [IsFiniteMeasure (fieldLaw x)] (hs : ShiftFormula) (h : FieldStable x)
    (hK : RegionKernels x ξ) {L : Layout} (hL : L.Admissible) {c : S15.GridCode} (hc : Safe c) (a : Fin (L.count+1)) :
    ∀ᵐ ω ∂ordinaryProposalLaw x, ∀ᵐ ω' ∂resample x hx ξ L c a ω, reading x ξ L c a ω'.1 = target x ξ L c a ω := by
  have hg := P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1
  have hG := P513.OrdinaryGivenFields_of Ω x hx
  have := hG.1
  have hr := reading_measurable hx ξ L c a
  have hE := reading_eq_measurable hx ξ L c a
  set Rc := condDistrib id (reading x ξ L c a) (ordinaryFieldLaw x)
  have h1 : ∀ᵐ w ∂(ordinaryFieldLaw x).map (reading x ξ L c a), ∀ᵐ ω' ∂(Rc w), reading x ξ L c a ω' = w := by
    apply Measure.ae_ae_of_ae_compProd (p := fun z => reading x ξ L c a z.2 = z.1)
    rw [compProd_map_condDistrib hr.aemeasurable measurable_id.aemeasurable]
    exact (ae_map_iff (hr.prodMk measurable_id).aemeasurable hE).2 (Eventually.of_forall fun _ => rfl)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  have h0 : ∀ᵐ ω ∂ordinaryFieldLaw x, reading x ξ L c a ω ∉ N := by
    rw [Measure.map_apply hr hNm] at hN0
    exact measure_eq_zero_iff_ae_notMem.1 hN0
  have hf : Measurable (N.indicator (1 : FieldPair × ((RetainedOrdinary (innerWindow shellGeometry) ×
      RetainedOrdinary (exteriorWindow shellGeometry)) × PassageProfiles) → ℝ≥0∞)) := measurable_one.indicator hNm
  have h2 : ∀ᵐ ω ∂ordinaryProposalLaw x, ∀ M : ℕ, wt x (ordinaryFields x ω.1) *
      {F : FieldPair | pairing ((L.recipe a).placed (actualShell c)) F.1 ≤ M}.indicator 1 (ordinaryFields x ω.1) *
        N.indicator 1 (target x ξ L c a ω) = 0 := by
    refine ae_all_iff.2 fun M => ?_
    have hS : MeasurableSet {F : FieldPair | pairing ((L.recipe a).placed (actualShell c)) F.1 ≤ M} :=
      measurableSet_le ((pairing_measurable _).comp measurable_fst) measurable_const
    have hm := (((wt_measurable x).comp (hg.comp measurable_fst)).mul ((measurable_one.indicator hS).comp
      (hg.comp measurable_fst))).mul (hf.comp (target_measurable hx ξ L c a))
    have z : ∫⁻ ω, wt x (ordinaryFields x ω) * N.indicator 1 (reading x ξ L c a ω) ∂ordinaryFieldLaw x = 0 := by
      rw [lintegral_congr_ae (h0.mono fun ω hω => by
        change _ * N.indicator 1 (reading x ξ L c a ω) = 0
        rw [indicator_of_notMem hω, mul_zero])]
      exact lintegral_zero
    have h3 := target_le hx hs h hK hL M hc a hf
    rw [z, mul_zero] at h3
    exact (lintegral_eq_zero_iff hm).1 (le_antisymm h3 zero_le)
  filter_upwards [h2, lift_ae hx (fieldLaw_wt h).2.1] with ω a1 a2
  obtain ⟨M, hM⟩ := exists_nat_ge (pairing ((L.recipe a).placed (actualShell c)) (ordinaryFields x ω.1).1)
  have hω : target x ξ L c a ω ∉ N := by
    intro hn
    have h3 := a1 M
    have : ordinaryFields x ω.1 ∈ {F : FieldPair | pairing ((L.recipe a).placed (actualShell c)) F.1 ≤ M} := hM
    rw [indicator_of_mem hn, indicator_of_mem this] at h3
    simp only [Pi.one_apply, mul_one] at h3
    exact a2 h3
  have h4 : ∀ᵐ ω' ∂(Rc (target x ξ L c a ω)), reading x ξ L c a ω' = target x ξ L c a ω := by
    by_contra hn; exact hω (hN hn)
  rw [resample_eq hx hc]
  exact P570.compProd_ae_fst h4

end
end CriticalFK.P567

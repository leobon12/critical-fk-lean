import CriticalFK.P290Rare
import CriticalFK.P283Main

/-! P290, 19: the cut disks for all parameters on one space: a length, the noise of the bead, the curve. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41

theorem bw2 : BeadW (fun _ => (2 : ℝ)) := Or.inl rfl

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ}

/-- The sample: left length, noise, curve. -/
abbrev Smp (Ω : Type) : Type := (ℝ × Noise) × Ω

/-- The law of the sample, with a length in `[α,β]`. -/
def Qm (α β : ℝ) (P : Measure Ω) : Measure (Smp Ω) := ((volume.restrict (Icc α β)).prod noise).prod P

instance (α β : ℝ) [IsFiniteMeasure P] : IsFiniteMeasure (Qm α β P) := by unfold Qm; infer_instance

/-- The cut disk of a sample. -/
def smp (γ : ℝ) (X : Ω → Curve) (x : Smp Ω) : Cut := (setLen γ .left x.1.1 (beadShape γ 2 x.1.2), X x.2)

/-- Its weight. -/
def wgt (γ : ℝ) (x : Smp Ω) : ℝ≥0∞ := ENNReal.ofReal (2 / γ * x.1.1 ^ (-1 - rate γ 2)) * len γ .left (beadShape γ 2 x.1.2) ^ rate γ 2

theorem measurable_setLen₂ (γ : ℝ) : Measurable fun q : ℝ × HField => setLen γ .left q.1 q.2 := by
  have h : Measurable fun q : ℝ × HField => 2 / γ * Real.log (q.1 / (len γ .left q.2).toReal) :=
    (Real.measurable_log.comp (measurable_fst.div ((P287.measurable_len γ .left).ennreal_toReal.comp measurable_snd))).const_mul _
  exact P02.measurable_shift.comp (measurable_snd.prodMk h)

theorem aem_bead (γ α β : ℝ) :
    AEMeasurable (fun q : ℝ × Noise => setLen γ .left q.1 (beadShape γ 2 q.2)) ((volume.restrict (Icc α β)).prod noise) := by
  have h1 : AEMeasurable (fun q : ℝ × Noise => ((q.1, beadShape γ 2 q.2) : ℝ × HField)) ((volume.restrict (Icc α β)).prod noise) :=
    measurable_fst.aemeasurable.prodMk ((P280.aem_shape γ 2).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  exact (measurable_setLen₂ γ).comp_aemeasurable h1

theorem aem_smp [SFinite P] {α β : ℝ} {X : Ω → Curve} (hX : AEMeasurable X P) :
    AEMeasurable (smp γ X) (Qm α β P) :=
  ((aem_bead γ α β).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
    (hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

theorem aem_wgt (α β : ℝ) (P : Measure Ω) [SFinite P] : AEMeasurable (wgt (Ω := Ω) γ) (Qm α β P) := by
  have h1 : AEMeasurable (fun ω => len γ .left (beadShape γ 2 ω) ^ rate γ 2) noise := (P283.aem_len γ .left 2).pow_const _
  have h2 : AEMeasurable (fun q : ℝ × Noise => len γ .left (beadShape γ 2 q.2) ^ rate γ 2) ((volume.restrict (Icc α β)).prod noise) :=
    h1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have h3 : AEMeasurable (fun x : Smp Ω => len γ .left (beadShape γ 2 x.1.2) ^ rate γ 2) (Qm α β P) :=
    h2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h4 : Measurable fun x : Smp Ω => ENNReal.ofReal (2 / γ * x.1.1 ^ (-1 - rate γ 2)) :=
    ((measurable_fst.fst.pow_const _).const_mul _).ennreal_ofReal
  exact h4.aemeasurable.mul h3

/-- **Integrals over the cut disks on the sample space.** -/
theorem smp_int (hL : Q3_lengths) (hγ : Near γ) [IsProbabilityMeasure P] {α β : ℝ} (hα : 0 < α) {X : Ω → Curve} (hX : HasLawOn P X (trunkLaw γ))
    {f : Cut → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in {p : Cut | (len γ .left p.1).toReal ∈ Icc α β}, f p ∂(beadLaw γ 2).prod (trunkLaw γ) = ∫⁻ x, wgt γ x * f (smp γ X x) ∂Qm α β P := by
  have hT : IsProbabilityMeasure (trunkLaw γ) := by rw [← hX.2]; exact (Measure.isProbabilityMeasure_map_iff hX.1).2 inferInstance
  have mS : MeasurableSet {h : HField | (len γ .left h).toReal ∈ Icc α β} := (P287.measurable_len γ .left).ennreal_toReal measurableSet_Icc
  let S : Set HField := {h | (len γ .left h).toReal ∈ Icc α β}
  let f' : HField → ℝ≥0∞ := fun h => ∫⁻ c, f (h, c) ∂trunkLaw γ
  have mf' : Measurable f' := hf.lintegral_prod_right'
  have a1 : ∫⁻ p in {p : Cut | (len γ .left p.1).toReal ∈ Icc α β}, f p ∂(beadLaw γ 2).prod (trunkLaw γ) = ∫⁻ h, S.indicator f' h ∂beadLaw γ 2 := by
    rw [lintegral_indicator mS, show {p : Cut | (len γ .left p.1).toReal ∈ Icc α β} = S ×ˢ univ by ext p; simp [S], ← Measure.prod_restrict,
      Measure.restrict_univ]
    exact lintegral_prod _ hf.aemeasurable
  have hh := hL _ bw2 γ hγ .left
  have aw : AEMeasurable (fun ω => len γ .left (beadShape γ 2 ω) ^ rate γ 2) noise := (P283.aem_len γ .left 2).pow_const _
  have a2 : ∀ l ∈ Ioi (0 : ℝ), ∫⁻ h, S.indicator f' h ∂beadBy γ 2 .left l =
      (Icc α β).indicator (fun l => ∫⁻ ω, ENNReal.ofReal (2 / γ * l ^ (-1 - rate γ 2)) * len γ .left (beadShape γ 2 ω) ^ rate γ 2 *
        f' (setLen γ .left l (beadShape γ 2 ω)) ∂noise) l := fun l hl => by
    have hl : 0 < l := hl
    obtain ⟨b1, -, -, b2⟩ := hh.2.2.2.2.1 l hl
    by_cases h : l ∈ Icc α β
    · rw [indicator_of_mem h]
      have : ∫⁻ h, S.indicator f' h ∂beadBy γ 2 .left l = ∫⁻ h, f' h ∂beadBy γ 2 .left l := by
        refine lintegral_congr_ae (b2.mono fun x hx => indicator_of_mem ?_ _)
        show (len γ .left x).toReal ∈ Icc α β
        rw [hx.1, ENNReal.toReal_ofReal hl.le]; exact h
      rw [this]
      unfold beadBy
      rw [lintegral_smul_measure, lintegral_map' mf'.aemeasurable (b1.mono_ac (withDensity_absolutelyContinuous _ _)),
        lintegral_withDensity_eq_lintegral_mul₀ aw (g := fun ω => f' (setLen γ .left l (beadShape γ 2 ω))) (mf'.comp_aemeasurable b1), smul_eq_mul]
      refine (lintegral_const_mul'' _ (aw.mul (mf'.comp_aemeasurable b1))).symm.trans (lintegral_congr fun ω => ?_)
      simp only [Pi.mul_apply, Function.comp_apply, mul_assoc]
    · rw [indicator_of_notMem h]
      refine (lintegral_congr_ae (b2.mono fun x hx => indicator_of_notMem ?_ _)).trans lintegral_zero
      show (len γ .left x).toReal ∉ Icc α β
      rw [hx.1, ENNReal.toReal_ofReal hl.le]; exact h
  have ab := aem_bead γ α β
  have aW : AEMeasurable (fun q : ℝ × Noise => ENNReal.ofReal (2 / γ * q.1 ^ (-1 - rate γ 2)) * len γ .left (beadShape γ 2 q.2) ^ rate γ 2)
      ((volume.restrict (Icc α β)).prod noise) :=
    (((measurable_fst.pow_const _).const_mul _).ennreal_ofReal).aemeasurable.mul (aw.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have ag : AEMeasurable (fun x : Smp Ω => wgt γ x * f (smp γ X x)) (Qm α β P) := (aem_wgt α β P).mul (hf.comp_aemeasurable (aem_smp hX.1))
  have hsub : Icc α β ⊆ Ioi (0 : ℝ) := fun x hx => hα.trans_le hx.1
  rw [a1, hh.2.2.2.2.2 _ (mf'.indicator mS), setLIntegral_congr_fun measurableSet_Ioi a2, ← lintegral_indicator measurableSet_Ioi, indicator_indicator,
    inter_eq_right.2 hsub, lintegral_indicator measurableSet_Icc]
  unfold Qm at ag ⊢
  rw [lintegral_prod _ ag]
  refine (lintegral_prod (fun q : ℝ × Noise => ENNReal.ofReal (2 / γ * q.1 ^ (-1 - rate γ 2)) * len γ .left (beadShape γ 2 q.2) ^ rate γ 2 *
    f' (setLen γ .left q.1 (beadShape γ 2 q.2))) (aW.mul (mf'.comp_aemeasurable ab))).symm.trans ?_
  refine lintegral_congr fun q => ?_
  show _ = ∫⁻ y, ENNReal.ofReal (2 / γ * q.1 ^ (-1 - rate γ 2)) * len γ .left (beadShape γ 2 q.2) ^ rate γ 2 * f (setLen γ .left q.1 (beadShape γ 2 q.2), X y) ∂P
  have hc : AEMeasurable (fun y => f (setLen γ .left q.1 (beadShape γ 2 q.2), X y)) P := (hf.comp measurable_prodMk_left).comp_aemeasurable hX.1
  rw [lintegral_const_mul'' _ hc]
  congr 1
  show ∫⁻ c, f (_, c) ∂trunkLaw γ = _
  rw [← hX.2]
  exact lintegral_map' (f := fun c => f (setLen γ .left q.1 (beadShape γ 2 q.2), c)) (hf.comp measurable_prodMk_left).aemeasurable hX.1

theorem wgt_pos (hL : Q3_lengths) (hγ : Near γ) (α β : ℝ) (hα : 0 < α) (P : Measure Ω) [SFinite P] : ∀ᵐ x ∂Qm α β P, 0 < wgt γ x ∧ wgt γ x < ⊤ := by
  have h0 := gpos hγ
  have h1 : ∀ᵐ q ∂(volume.restrict (Icc α β)).prod noise, α ≤ q.1 ∧ 0 < len γ .left (beadShape γ 2 q.2) ∧ len γ .left (beadShape γ 2 q.2) < ⊤ :=
    (Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx => hx.1)).and
      (Measure.quasiMeasurePreserving_snd.ae (hL _ bw2 γ hγ .left).1)
  refine (Measure.quasiMeasurePreserving_fst.ae h1).mono fun x hx => ?_
  obtain ⟨a, b, c⟩ := hx
  have ha : 0 < x.1.1 := hα.trans_le a
  refine ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.2 (mul_pos (div_pos two_pos h0) (Real.rpow_pos_of_pos ha _))).ne' (ENNReal.rpow_pos b c.ne).ne', ?_⟩
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 fun h => ?_)
  rcases ENNReal.rpow_eq_top_iff.1 h with h | h
  · exact b.ne' h.1
  · exact c.ne h.1

/-- What almost every cut disk has, almost every sample has. -/
theorem smp_ae (hL : Q3_lengths) (hγ : Near γ) [IsProbabilityMeasure P] {α β : ℝ} (hα : 0 < α) {X : Ω → Curve} (hX : HasLawOn P X (trunkLaw γ))
    {p : Cut → Prop} (hp : ∀ᵐ q ∂(beadLaw γ 2).prod (trunkLaw γ), p q) : ∀ᵐ x ∂Qm α β P, p (smp γ X x) := by
  obtain ⟨A, a1, a2, a3⟩ := MoT.ae_iff_exists_measurableSet_conull hp
  have h := smp_int (P := P) hL hγ hα (β := β) hX (f := Aᶜ.indicator 1) (measurable_one.indicator a2.compl)
  have h0 : ∫⁻ p in {p : Cut | (len γ .left p.1).toReal ∈ Icc α β}, Aᶜ.indicator (1 : Cut → ℝ≥0∞) p ∂(beadLaw γ 2).prod (trunkLaw γ) = 0 := by
    refine le_antisymm ((setLIntegral_le_lintegral _ _).trans ?_) zero_le
    rw [lintegral_indicator_one a2.compl]; exact a3.le
  rw [h0] at h
  have ag : AEMeasurable (fun x : Smp Ω => wgt γ x * Aᶜ.indicator (1 : Cut → ℝ≥0∞) (smp γ X x)) (Qm α β P) :=
    (aem_wgt α β P).mul ((measurable_one.indicator a2.compl).comp_aemeasurable (aem_smp hX.1))
  filter_upwards [(lintegral_eq_zero_iff' ag).1 h.symm, wgt_pos hL hγ α β hα P] with x h1 h2
  refine a1 _ (by_contra fun k => ?_)
  have h3 : wgt γ x * Aᶜ.indicator (1 : Cut → ℝ≥0∞) (smp γ X x) = 0 := h1
  rw [indicator_of_mem k] at h3
  simp only [Pi.one_apply, mul_one] at h3
  exact h2.1.ne' h3

/-- **Rare events on the sample space.** -/
theorem smp_event (hL : Q3_lengths) (hγ : Near γ) [IsProbabilityMeasure P] {α β : ℝ} (hα : 0 < α) {X : Ω → Curve} (hX : HasLawOn P X (trunkLaw γ))
    (E : Set Cut) {w : ℝ≥0∞} (hw : w ≠ 0) (hw' : w ≠ ⊤) :
    w * Qm α β P {x | smp γ X x ∈ E ∩ SqD γ α β ∧ w ≤ wgt γ x} ≤ (beadLaw γ 2).prod (trunkLaw γ) (E ∩ SqD γ α β) := by
  set μ := (beadLaw γ 2).prod (trunkLaw γ)
  let A := toMeasurable μ (E ∩ SqD γ α β) ∩ SqD γ α β
  have mA : MeasurableSet A := (measurableSet_toMeasurable _ _).inter (measurableSet_SqD γ α β)
  have hA : E ∩ SqD γ α β ⊆ A := fun p hp => ⟨subset_toMeasurable _ _ hp, hp.2⟩
  have h1 : μ A ≤ μ (E ∩ SqD γ α β) := (measure_mono inter_subset_left).trans (measure_toMeasurable _).le
  have h := smp_int (P := P) hL hγ hα (β := β) hX (f := A.indicator 1) (measurable_one.indicator mA)
  have ag : AEMeasurable (fun x : Smp Ω => wgt γ x * A.indicator (1 : Cut → ℝ≥0∞) (smp γ X x)) (Qm α β P) :=
    (aem_wgt α β P).mul ((measurable_one.indicator mA).comp_aemeasurable (aem_smp hX.1))
  calc _ ≤ w * Qm α β P {x | w ≤ wgt γ x * A.indicator (1 : Cut → ℝ≥0∞) (smp γ X x)} := by
        refine mul_le_mul' le_rfl (measure_mono fun x hx => ?_)
        show w ≤ wgt γ x * A.indicator (1 : Cut → ℝ≥0∞) (smp γ X x)
        rw [indicator_of_mem (hA hx.1)]; simpa using hx.2
    _ ≤ ∫⁻ x, wgt γ x * A.indicator (1 : Cut → ℝ≥0∞) (smp γ X x) ∂Qm α β P := mul_meas_ge_le_lintegral₀ ag w
    _ ≤ ∫⁻ p, A.indicator (1 : Cut → ℝ≥0∞) p ∂μ := by rw [← h]; exact setLIntegral_le_lintegral _ _
    _ ≤ _ := by rw [lintegral_indicator_one mA]; exact h1

end CriticalFK.P290

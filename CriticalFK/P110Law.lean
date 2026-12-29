import CriticalFK.P110Inv
import CriticalFK.P110Label

/-! P110: the mean proportion of bad marks of a disk with prescribed split does not depend on the split. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc6
open scoped ENNReal NNReal Real ComplexConjugate
namespace CriticalFK.P110
open CriticalFK.S04 CriticalFK.S05
open P104 (Fine AM smp GoodW)

variable {γ R s : ℝ} {T : Set StripField} {V : StripField → ℝ} {A : Set HField}

theorem mid_same (x y : ℂ) : mid x y = P101.mid x y := by
  unfold mid P101.mid circleFrom
  rw [one_mul]; congr 2; push_cast; ring

/-- The raw field of the statement. -/
theorem raw_same {x b : ℂ} (h : Two x b) (d : DiskState) (y : ℂ) : auxiliaryRawField γ (((d, x), y), b) = praw γ (unitField γ d) x b := by
  show chg γ quantumStrip (unitParentChart ((d, x), b) ∘ compactify) (unitField γ d) = _
  refine S03S2.chg_congr' γ (fun z hz => ?_) _
  show unitParentChart ((d, x), b) (S04.cayley (Complex.exp z)) = _
  rw [P101.unitChart_eq (d := ((d, x), b)) h.1 h.2.1 h.2.2 (exp_half hz).le, ← mid_same]
  rfl

theorem Marks.two {x b : ℂ} (h : Marks x b) : Two x b := ⟨h.hx, h.hb, h.ne⟩

theorem ctr_aut {x b : ℂ} (h : Marks x b) (D : DiskState) : ctr γ V D x b = autMap (mAut h (V (wf γ D x b))) 0 := by
  refine Eq.trans ?_ (aut_apply h.hx (mid_norm x b) h.im (Real.exp_pos _) (z := 0) (by simp) (by simp)).symm
  unfold ctr uncayley; simp

theorem areaP_ball (hγ : S04.Subcritical γ) {H : StripField} (hF : Fine γ (ofStrip γ H)) : ∀ᵐ w ∂areaP (diskState γ H), ‖w‖ ≤ 1 := by
  refine Measure.ae_smul_measure ?_ _
  rw [P104.state_area hγ hF]
  have := P104.AM_ball γ (ofStrip γ H)
  have h1 : ∀ᵐ w ∂AM γ (ofStrip γ H), w ∈ Metric.ball (0 : ℂ) 1 := this
  exact h1.mono fun w hw => (mem_ball_zero_iff.1 hw).le

/-- The area of the parent is the image of the area of the centred field. -/
theorem area_centred (hγ : S04.Subcritical γ) {H : StripField} (hF : Fine γ (ofStrip γ H)) {x b : ℂ} (h : Marks x b) (y : ℂ) (u : ℝ)
    {Z : StripField} (hZ : Z = tra γ u (auxiliaryRawField γ (((diskState γ H, x), y), b))) :
    Fine γ (ofStrip γ Z) ∧ areaP (diskState γ H) = (areaP (diskState γ Z)).map (autMap (mAut h u)) := by
  have h1 : unitOf γ Z = autField γ (mAut h u) (unitOf γ H) := by rw [hZ]; exact field_eq h (diskState γ H) y u
  have hback : ∀ K : StripField, chg γ hWin S04.cayley (unitOf γ K) = ofStrip γ K := fun K => by
    rw [unit_half]; exact P88.back_eq γ _
  have h2 : ofStrip γ Z = P88.moved γ (mAut h u) (ofStrip γ H) := by
    rw [← hback Z, h1, unit_half, P88.moved_eq]
  have h3 : Fine γ (ofStrip γ Z) := by rw [h2]; exact (P104.fine_moved (P90.sub_mem hγ) _ _).2 hF
  refine ⟨h3, ?_⟩
  unfold areaP
  rw [P104.state_area hγ hF, P104.state_area hγ h3, ← prob_map (P88.measurable_autMap _), h2, P104.AM_cov hγ hF]

/-- The set of fields with half of the area near the centre, for the additive constant `c`. -/
def nearSet (γ : ℝ) (T : Set StripField) (V : StripField → ℝ) (R c : ℝ) : Set StripField :=
  {h | IGBlueprint.shift h c ∈ T ∧ 1 / 2 ≤ areaP (diskState γ (tra γ (V (IGBlueprint.shift h c)) h)) (Metric.ball 0 R)}

theorem measurableSet_near (hT : MeasurableSet T) (hV : Measurable V) (c : ℝ) : MeasurableSet (nearSet γ T V R c) := by
  have h1 : Measurable fun h : StripField => IGBlueprint.shift h c := S04C3.meas_shift measurable_id measurable_const
  have h2 : Measurable fun h : StripField => tra γ (V (IGBlueprint.shift h c)) h := (measurable_tra γ).comp (measurable_id.prodMk (hV.comp h1))
  have h3 : Measurable fun h : StripField => diskState γ (tra γ (V (IGBlueprint.shift h c)) h) := (P101.measurable_diskState γ).comp h2
  have h4 := measurable_areaP h3 (measurable_const (a := (0 : ℂ))) R
  have e : ph R 0 = Metric.ball (0 : ℂ) R := by ext w; rw [ph_zero, mem_ball_zero_iff]
  simp only [e] at h4
  exact (h1 hT).inter (measurableSet_le measurable_const h4)

theorem near_tra {P : Measure StripField} (H : Cen γ P T V) (c t : ℝ) (h : StripField) :
    tra γ t h ∈ nearSet γ T V R c ↔ h ∈ nearSet γ T V R c := by
  unfold nearSet
  simp only [mem_ofPred_eq, ← tra_shift, H.inv]
  refine and_congr_right fun hT => ?_
  rw [H.move hT, tra_tra, sub_add_cancel]

/-- **A field near its centre has a good mark.** -/
theorem near_good {P : Measure StripField} (H : Cen γ P T V) (hγ : S04.Subcritical γ) (hR : 0 ≤ R) {K : StripField} (hF : Fine γ (ofStrip γ K)) (hs : 0 < s)
    (hL : CircleLength (diskState γ K).2.2 s) {x b : ℂ} (h : Marks x b)
    (hn : mk γ K x b ∈ nearSet γ T V R (-(2 / γ * Real.log s))) : GoodB γ T V R (diskState γ K) x b := by
  obtain ⟨t, ht⟩ := raw_eq (γ := γ) h (diskState γ K) 0
  have hr := raw_same (γ := γ) h.two (diskState γ K) 0
  have hw : wf γ (diskState γ K) x b = tra γ t (IGBlueprint.shift (mk γ K x b) (-(2 / γ * Real.log s))) := by
    unfold wf
    rw [← hr, ht, hL.2.1, ENNReal.toReal_ofReal hs.le, tra_shift]; rfl
  obtain ⟨h1, h2⟩ := hn
  have hV : V (wf γ (diskState γ K) x b) = V (IGBlueprint.shift (mk γ K x b) (-(2 / γ * Real.log s))) - t := by rw [hw, H.move h1]
  refine ⟨by rw [hw]; exact (H.inv _ _).2 h1, ?_⟩
  obtain ⟨k1, k2⟩ := area_centred hγ hF h 0 (V (wf γ (diskState γ K) x b)) rfl
  have hz : tra γ (V (wf γ (diskState γ K) x b)) (auxiliaryRawField γ (((diskState γ K, x), 0), b)) =
      tra γ (V (IGBlueprint.shift (mk γ K x b) (-(2 / γ * Real.log s)))) (mk γ K x b) := by
    rw [ht, tra_tra, hV, sub_add_cancel]; rfl
  have hms : MeasurableSet (ph R (ctr γ V (diskState γ K) x b)) := (measurable_const.prodMk measurable_id) (measurableSet_ph R)
  rw [k2, Measure.map_apply (P88.measurable_autMap _) hms, ctr_aut h]
  refine h2.trans (le_of_eq ?_)
  rw [hz] at k1 ⊢
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ((areaP_ball hγ k1).mono fun w hw' => ?_))
  rw [mem_ball_zero_iff, ← ph_zero]
  exact (ph_aut _ hR (by simp) hw').symm

/-- The probability that the disk of length one has not half of its area near the centre. -/
def phi (γ R : ℝ) : ℝ≥0∞ := shapeLaw γ {ω | ¬ 1 / 2 ≤ areaP (smp γ 1 ω) (Metric.ball 0 R)}

theorem near_law (H : Cen γ (stripLaw γ 1) T V) (hγ : S04.Subcritical γ) (hs : 0 < s) (hAF : ∀ k ∈ A, Fine γ k)
    (hA : ∀ s : ℝ, ∀ᵐ ω ∂shapeLaw γ, ofStrip γ (S04.diskField γ s ω) ∈ A) :
    stripLaw γ s (nearSet γ T V R (-(2 / γ * Real.log s)))ᶜ = phi γ R := by
  unfold stripLaw
  rw [Measure.map_apply (measurable_field γ s) (measurableSet_near H.setMeas H.meas _).compl]
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [P104.goodW_ae hγ hA one_pos, P104.goodW_ae hγ hA hs, ae_of_ae_map (measurable_field γ 1).aemeasurable H.ae] with ω H1 Hs h3
  refine not_congr ?_
  have e1 : IGBlueprint.shift (S04.diskField γ s ω) (-(2 / γ * Real.log s)) = S04.diskField γ 1 ω := by
    rw [Hs.shift, P104.shift_add', add_neg_cancel, shift0]
  have e2 : areaP (diskState γ (S04.diskField γ s ω)) = areaP (smp γ 1 ω) := by
    show lengthProbability ((smp γ s ω).2.1 : Measure ℂ) = _
    rw [GoodW.area hγ hAF H1 Hs, P104.lenProb_smul (P104.exp_ne _).1 (P104.exp_ne _).2]; rfl
  show (IGBlueprint.shift (S04.diskField γ s ω) _ ∈ T ∧ 1 / 2 ≤ areaP (diskState γ (tra γ (V (IGBlueprint.shift (S04.diskField γ s ω) _)) (S04.diskField γ s ω))) _) ↔ _
  rw [e1, h3.2, tra_zero, e2]
  exact and_iff_right h3.1

end CriticalFK.P110

import CriticalFK.P110Bad

/-! P110: the proportion of bad marks does not change under automorphisms of the disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Real ComplexConjugate
namespace CriticalFK.P110
open CriticalFK.S04 CriticalFK.S05

variable {γ R : ℝ} {T : Set StripField} {V : StripField → ℝ} {P : Measure StripField}

theorem prob_map {ν : Measure ℂ} {f : ℂ → ℂ} (hf : Measurable f) : lengthProbability (ν.map f) = (lengthProbability ν).map f := by
  unfold lengthProbability
  rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, Measure.map_smul _ hf.aemeasurable]

theorem ctr_lt {x b : ℂ} (h : Two x b) (V : StripField → ℝ) (D : DiskState) : ‖ctr γ V D x b‖ < 1 := by
  refine mo_lt h.1 (mid_norm x b) (mid_im h.1 h.2.1 h.2.2) ?_
  rw [Complex.im_ofReal_mul]; simpa using Real.exp_pos _

/-- The field in the chart with two marks, under an automorphism. -/
theorem praw_aut (g : DiskAut) {x b : ℂ} (h : Two x b) : ∃ t : ℝ,
    (∀ z : ℂ, 0 ≤ z.im → autMap g (Mo x (mid x b) z) = Mo (autMap g x) (mid (autMap g x) (autMap g b)) (Real.exp t * z)) ∧
    ∀ u : S04.DiskField, praw γ (autField γ g u) x b = tra γ t (praw γ u (autMap g x) (autMap g b)) := by
  obtain ⟨t, ht⟩ := mo_aut g h.1 h.2.1 h.2.2
  have h' : Two (autMap g x) (autMap g b) := ⟨P88.autMap_circle g h.1, P88.autMap_circle g h.2.1, fun e => h.2.2 (P88.aut_inj g h.1.le h.2.1.le e)⟩
  refine ⟨t, ht, fun u => ?_⟩
  unfold praw autField tra
  rw [chg_comp γ (P88.conf_aut g) (conf_ch h), chg_comp γ (conf_ch h') (conf_tra t)]
  refine S03S2.chg_congr' γ (fun z hz => ?_) u
  show autMap g (Mo x (mid x b) (Complex.exp z)) = Mo _ _ (Complex.exp (z + t))
  rw [ht _ (exp_half hz).le, Complex.exp_add, ← Complex.ofReal_exp, mul_comm]

theorem bad_aut (H : Cen γ P T V) (hR : 0 ≤ R) (g : DiskAut) {D D' : DiskState} {x b : ℂ} (hx : ‖x‖ = 1) (hb : ‖b‖ = 1)
    (hu : unitField γ D' = autField γ g (unitField γ D)) (hL : (D.2.2 : Measure ℂ) univ = (D'.2.2 : Measure ℂ) univ)
    (hA : areaP D = (areaP D').map (autMap g)) (hsup : ∀ᵐ w ∂areaP D', ‖w‖ ≤ 1) :
    ((D, autMap g x), autMap g b) ∈ badSet γ T V R ↔ ((D', x), b) ∈ badSet γ T V R := by
  have hx' := P88.autMap_circle g hx
  have hb' := P88.autMap_circle g hb
  by_cases hxb : x = b
  · subst hxb
    exact iff_of_true (fun h => h.1.2.2 rfl) fun h => h.1.2.2 rfl
  have h : Two x b := ⟨hx, hb, hxb⟩
  have h' : Two (autMap g x) (autMap g b) := ⟨hx', hb', fun e => hxb (P88.aut_inj g hx.le hb.le e)⟩
  refine not_congr (and_congr (iff_of_true h' h) ?_)
  show GoodB γ T V R D (autMap g x) (autMap g b) ↔ GoodB γ T V R D' x b
  obtain ⟨t, ht, hp⟩ := praw_aut (γ := γ) g h
  have hw : wf γ D' x b = tra γ t (wf γ D (autMap g x) (autMap g b)) := by
    unfold wf; rw [hu, hp, ← hL, tra_shift]
  unfold GoodB
  rw [show (wf γ D' x b ∈ T) = (wf γ D (autMap g x) (autMap g b) ∈ T) from propext (by rw [hw, H.inv])]
  refine and_congr_right fun hT => ?_
  have hc : autMap g (ctr γ V D' x b) = ctr γ V D (autMap g x) (autMap g b) := by
    have h0 : (0 : ℝ) ≤ ((Real.exp (V (wf γ D' x b)) : ℝ) * Complex.I : ℂ).im := by
      rw [Complex.im_ofReal_mul]; simpa using (Real.exp_pos _).le
    unfold ctr
    rw [ht _ h0, hw, H.move hT, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 4; ring
  have hm := P88.measurable_autMap g
  have hms : MeasurableSet (ph R (ctr γ V D (autMap g x) (autMap g b))) := (measurable_const.prodMk measurable_id) (measurableSet_ph R)
  rw [hA, Measure.map_apply hm hms, ← hc]
  refine iff_of_eq (congrArg (fun a => (1 / 2 : ℝ≥0∞) ≤ a) (measure_congr (Filter.eventuallyEqSet_iff.2 (hsup.mono fun w hw' => ?_))))
  exact ph_aut g hR (ctr_lt h V D') hw'

/-- **The proportion of bad marks is invariant.** -/
theorem FB_inv (H : Cen γ P T V) (hR : 0 ≤ R) : MarkInvariant γ (FB γ T V R) := by
  intro d d' f _ hd' hf hc hs ha hl
  obtain ⟨g, hg⟩ := P104.exists_aut hf hc
  obtain ⟨s1, -, s3⟩ := P104.surf_field hs
  have hm := P88.measurable_autMap g
  have n1 : ∀ᵐ z ∂(d'.1.1.2.1 : Measure ℂ), ‖z‖ ≤ 1 := by
    have := hd'.1; rw [ae_iff]; convert this using 2; ext z; simp
  have n2 : ∀ᵐ z ∂(d'.1.1.2.2 : Measure ℂ), ‖z‖ = 1 := hd'.2
  have hA : areaP d.1.1 = (areaP d'.1.1).map (autMap g) := by
    unfold areaP
    rw [ha, Measure.map_congr (n1.mono fun z hz => hg (mem_closedBall_zero_iff.2 hz)), prob_map hm]
  have hl' : (d.1.1.2.2 : Measure ℂ) = (d'.1.1.2.2 : Measure ℂ).map (autMap g) := by
    rw [hl]; exact Measure.map_congr (n2.mono fun z hz => hg (mem_closedBall_zero_iff.2 hz.le))
  have hu : unitField γ d'.1.1 = autField γ g (unitField γ d.1.1) := by
    rw [s1]; exact S03S2.chg_congr' γ (fun z hz => hg (mem_closedBall_zero_iff.2 (P88.mem_disk.1 hz).le)) _
  by_cases hx : ‖d'.1.2‖ = 1
  · obtain ⟨h2, h3⟩ := P104.mark_map hf hc s3 (Or.inr hx.le)
    rw [hg (mem_closedBall_zero_iff.2 h2)] at h3
    have hsm : MeasurableSet {b : ℂ | (d.1, b) ∈ badSet γ T V R} := measurable_prodMk_left (measurableSet_bad γ H.setMeas H.meas R)
    unfold FB
    rw [hl', prob_map hm, Measure.map_apply hm hsm]
    refine measure_congr (Filter.eventuallyEqSet_iff.2 (Measure.ae_smul_measure (n2.mono fun b hb => ?_) _))
    have k := bad_aut (R := R) H hR g hx hb hu (by rw [hl', Measure.map_apply hm MeasurableSet.univ, preimage_univ]) hA
      (Measure.ae_smul_measure n1 _)
    rw [← h3] at k
    exact k
  · have hx2 : ¬ ‖d.1.2‖ = 1 := fun h => hx (by
      obtain ⟨h2, h3⟩ := P104.mark_map hf hc s3 (Or.inl h.le)
      refine le_antisymm h2 (not_lt.1 fun h4 => ?_)
      rw [hg (mem_closedBall_zero_iff.2 h2)] at h3
      have := P88.autMap_lt g h4; rw [← h3, h] at this; exact lt_irrefl _ this)
    unfold FB
    have e1 : {b : ℂ | (d.1, b) ∈ badSet γ T V R} = univ := eq_univ_of_forall fun b hb => hx2 hb.1.1
    have e2 : {b : ℂ | (d'.1, b) ∈ badSet γ T V R} = univ := eq_univ_of_forall fun b hb => hx hb.1.1
    rw [e1, e2, hl', prob_map hm, Measure.map_apply hm MeasurableSet.univ, preimage_univ]

end CriticalFK.P110

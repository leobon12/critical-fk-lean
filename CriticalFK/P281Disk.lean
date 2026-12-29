import CriticalFK.P281Height
import CriticalFK.P281Split
import CriticalFK.P281Presc
import CriticalFK.S41StatementsBeads
import CriticalFK.P88Main

/-! P281, part J: proof of `Q3_disk`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal

namespace CriticalFK.P281
open S41 S04 P110

theorem intr_of (hu : S04.U4_2_local_chaos) : S04.U4_3_intrinsic_version :=
  P88.U4_3_intrinsic_version_of hu (limit_of hu) (P87.U4_3_critical_covariance_of hu)

theorem quadrant_meas : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi

theorem weight_meas : Measurable fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) := by fun_prop

/-! ### The law of the two lengths -/

theorem measurable_sideLens (γ : ℝ) : Measurable (sideLens γ) :=
  (measurable_len γ .left).ennreal_toReal.prodMk (measurable_len γ .right).ennreal_toReal

theorem lens_law (hu : S04.U4_2_local_chaos) : (beadLaw 2 2).map (sideLens 2) =
    volume.withDensity (quadrant.indicator fun p => ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ))) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hL := limit_of hu
  rw [withDensity_indicator quadrant_meas, lintegral_withDensity_eq_lintegral_mul _ weight_meas hg, lintegral_map hg (measurable_sideLens 2)]
  refine (D2_int hu (hg.comp (measurable_sideLens 2))).trans ((setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_).trans (quad_int hg).symm)
  have hl0 : (0 : ℝ) < l := hl
  have mk : Measurable fun u : ℝ => g (l * (1 - u), l * u) := hg.comp (by fun_prop)
  show _ * ∫⁻ h, g (sideLens 2 h) ∂diskHalfLaw 2 l = _
  rw [half_int 2 l fun h => g (sideLens 2 h), ← split_law hL (intr_of hu) (Or.inr rfl) hl0 mk]
  congr 1
  exact lintegral_congr_ae ((strip_good hL (Or.inr rfl) hl0).mono fun H hH => by simp only [sideLens_eq le_rfl hl0 hH])

/-! ### The marked disks -/

/-- A function of the bead does not change under translations of the strip. -/
theorem bead_tra {γ : ℝ} (K : StripField) (t : ℝ) : Bead.of γ (ofStrip γ (tra γ t K)) = Bead.of γ (ofStrip γ K) := by
  have h := strip_dil γ (ofStrip γ K) (Real.exp_pos t)
  rw [Real.log_exp, S06P9.toStrip_ofStrip] at h
  rw [← h, S06P9.ofStrip_toStrip, MoT.S33P1.aff_zero]
  exact S15A4.bead_dil (Real.exp_pos t) _

theorem disk_presc (hu : S04.U4_2_local_chaos) {l : ℝ} (hl : 0 < l) {F : Bead 2 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F (Bead.of 2 h) ∂diskHalfLaw 2 l =
      ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ d, F (Bead.of 2 (mvD 2 d)) ∂prescribedTargetLaw 2 l t := by
  have mB : Measurable fun h => F (Bead.of 2 h) := hF.comp (Bead.measurable_of 2)
  have hL := limit_of hu
  rw [half_int 2 l fun h => F (Bead.of 2 h), ← two_presc hL (Or.inr rfl) hl (M := fun d => F (Bead.of 2 (mvD 2 d))) (mB.comp (measurable_mvD 2)),
    ← marked_int hL (Or.inr rfl) hl (Φ := fun K => F (Bead.of 2 (ofStrip 2 K))) (mB.comp (P91.measurable_ofStrip 2))
      fun h t => by simp only [bead_tra]]
  refine lintegral_congr fun H => lintegral_congr fun x => lintegral_congr fun y => ?_
  show F (Bead.of 2 (ofStrip 2 (toStrip 2 _))) = _
  rw [S06P9.ofStrip_toStrip]; rfl

theorem J_marks (hu : S04.U4_2_local_chaos) {p : ℝ × ℝ} (hp : p ∈ quadrant) : ∀ᵐ d ∂S05.J 2 (p.2, p.1), Marks d.1.2 d.2 := by
  have h1 : 0 < p.1 := hp.1
  have h2 : 0 < p.2 := hp.2
  have h3 : 0 < p.2 + p.1 := by linarith
  exact presc_marks (limit_of hu) (Or.inr rfl) (s := p.2 + p.1) (t := p.2 / (p.2 + p.1)) h3
    ⟨div_pos h2 h3, (div_lt_one h3).2 (by linarith)⟩

theorem J_eq (p : ℝ × ℝ) : S05.J 2 (p.2, p.1) = prescribedTargetLaw 2 (p.2 + p.1) (p.2 / (p.2 + p.1)) := by
  simp only [S05.J, S05.total]

theorem measurable_J {M : RootedState × ℂ → ℝ≥0∞} (hM : Measurable M) :
    Measurable fun p : ℝ × ℝ => ∫⁻ d, M d ∂S05.J 2 (p.2, p.1) := by
  have mp : Measurable fun p : ℝ × ℝ => (p.2 + p.1, p.2 / (p.2 + p.1)) := by fun_prop
  have e : (fun p : ℝ × ℝ => ∫⁻ d, M d ∂S05.J 2 (p.2, p.1)) =
      (fun q : ℝ × ℝ => ∫⁻ d, M d ∂prescribedTargetLaw 2 q.1 q.2) ∘ fun p : ℝ × ℝ => (p.2 + p.1, p.2 / (p.2 + p.1)) := by
    funext p; simp only [J_eq, Function.comp]
  rw [e]
  exact (measurable_presc 2 hM).comp mp

theorem Q3_disk_of (hu : CriticalFK.S04.U4_2_local_chaos) : CriticalFK.S41.Q3_disk := by
  refine ⟨?_, fun F hF => D2_int hu (hF.comp (Bead.measurable_of 2)), fun p hp => ?_, fun F hF => ?_⟩
  · unfold beadDensity
    rw [lens_law hu]
    have h := ae_restrict_of_ae (s := quadrant) (Measure.rnDeriv_withDensity volume (weight_meas.indicator quadrant_meas))
    filter_upwards [h, ae_restrict_mem quadrant_meas] with p h1 h2
    rw [h1, indicator_of_mem h2]
  · exact ⟨markedVer 2, measurable_markedVer 2, (J_marks hu hp).mono fun d hd => marked_ver hd⟩
  · have mB : Measurable fun h => F (Bead.of 2 h) := hF.comp (Bead.measurable_of 2)
    have mg := measurable_J (M := fun d => F (Bead.of 2 (mvD 2 d))) (mB.comp (measurable_mvD 2))
    have e : ∫⁻ p in quadrant, ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) * ∫⁻ d, F (Bead.of 2 (markedField 2 d)) ∂S05.J 2 (p.2, p.1) =
        ∫⁻ p in quadrant, ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ)) * ∫⁻ d, F (Bead.of 2 (mvD 2 d)) ∂S05.J 2 (p.2, p.1) := by
      refine setLIntegral_congr_fun quadrant_meas fun p hp => ?_
      try beta_reduce
      congr 1
      exact lintegral_congr_ae ((J_marks hu hp).mono fun d hd => by simp only [marked_bead hd])
    rw [e, quad_int mg]
    refine (D2_int hu mB).trans (setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_)
    have hl0 : (0 : ℝ) < l := hl
    try beta_reduce
    rw [disk_presc hu hl0 hF]
    congr 1
    refine lintegral_congr fun u => ?_
    have e1 : S05.total (l * u, l * (1 - u)) = l := by unfold S05.total; ring
    have e2 : l * u / l = u := mul_div_cancel_left₀ u hl0.ne'
    show _ = ∫⁻ d, F (Bead.of 2 (mvD 2 d)) ∂prescribedTargetLaw 2 (S05.total (l * u, l * (1 - u))) (l * u / S05.total (l * u, l * (1 - u)))
    rw [e1, e2]

end CriticalFK.P281

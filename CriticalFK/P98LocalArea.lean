import CriticalFK.P98Radial
import CriticalFK.P94Bulk

/-! P98: the area measure of the disk on the strip converges locally in probability. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P98
open CriticalFK.S04 (drift stripNoiseLaw StripNoise StripField stripShape)

/-- The lateral field on the strip. -/
def lat (ω : StripNoise) : StripField := S03F1.comp quantumStrip Complex.exp ω.2

theorem measurable_lat : Measurable lat := (S03F1.measurable_comp S06O2.conf_exp).comp measurable_snd

theorem snd_law : stripNoiseLaw.map Prod.snd = gaussField hWin latH := by
  unfold stripNoiseLaw fieldSample
  rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- As in `P130Field.loc_lat`. -/
theorem loc_lat : LocGFF quantumStrip (stripNoiseLaw.map lat) := by
  have hc := S06O2.conf_exp
  have h1 := S03S2.locGFF_chg 1 hc S03S2.loc_latH
  rw [← snd_law, Measure.map_map (measurable_chg 1 hc) measurable_snd] at h1
  have h2 := S03S2.locGFF_add (u := fun _ z => -corr 1 Complex.exp z)
    ((measurable_chg 1 hc).comp measurable_snd).aemeasurable (fun _ => measurable_const)
    (ae_of_all _ fun _ => (hc.corr_cont 1).neg) h1
  refine (congrArg (fun F => LocGFF quantumStrip (stripNoiseLaw.map F)) ?_).mp h2
  funext ω
  obtain ⟨T, h3, -⟩ := S06O2.push_rule hc
  refine Lib.N25_2.fld_ext fun φ => ?_
  show pullAdd quantumStrip Complex.exp (corr 1 Complex.exp) ω.2 φ + regular quantumStrip _ φ =
    pullAdd quantumStrip Complex.exp (fun _ => 0) ω.2 φ
  rw [h3 _ (hc.corr_cont 1), h3 _ continuousOn_const, S06O2.regular_eval (m := fun z => -corr 1 Complex.exp z) (hc.corr_cont 1).neg]
  simp only [neg_mul, integral_neg, zero_mul, integral_zero]
  ring

theorem lat_good_ae : ∀ᵐ ω ∂stripNoiseLaw, P47.CriticalGood (lat ω) :=
  ae_of_ae_map measurable_lat.aemeasurable (P47.criticalGood_locGFF P94.E2_1_proved loc_lat)

/-- The limit field is good, and its area is the weighted one. -/
theorem shape_critical : ∀ᵐ ω ∂stripNoiseLaw, P47.CriticalGood (stripShape 2 ω) ∧
    S04.stripArea 2 (stripShape 2 ω) = (S01.criticalChaos (lat ω)).withDensity fun z =>
      ENNReal.ofReal (Real.exp (2 * hat 2 (drift 2) ω.1 z.re)) := by
  filter_upwards [lat_good_ae, hat_continuous] with ω h1 h2
  have hc : ContinuousOn (fun z : ℂ => hat 2 (drift 2) ω.1 z.re) (points quantumStrip) :=
    ((h2 _).comp Complex.continuous_re).continuousOn
  refine ⟨P47.criticalGood_add h1 hc, ?_⟩
  rw [S04.stripArea, ite_eq_left rfl]
  exact P47.criticalChaos_eq (P47.sequenceLimit_add h1.1 h1.2.2 hc)

theorem area_local : S04.LocalMeasureProbability stripNoiseLaw (points quantumStrip) (𝓝[<] (2 : ℝ))
    (fun γ ω => S04.stripArea γ (stripShape γ ω)) (fun ω => S04.stripArea 2 (stripShape 2 ω)) := by
  have h := P94.U4_2_local_bulk_correction_of StripNoise inferInstance stripNoiseLaw inferInstance quantumStrip lat
    (fun γ ω z => hat 2 (drift γ) ω.1 z.re) (fun ω z => hat 2 (drift 2) ω.1 z.re) measurable_lat loc_lat
    (measurable_hat_joint.comp ((measurable_drift.comp measurable_fst).prodMk
      (measurable_snd.fst.fst.prodMk (Complex.measurable_re.comp measurable_snd.snd))))
    ((measurable_hat 2 _).comp (measurable_fst.fst.prodMk (Complex.measurable_re.comp measurable_snd)))
    (hat_continuous.mono fun ω hω => ⟨((hω _).comp Complex.continuous_re).continuousOn, fun γ _ =>
      ((hω _).comp Complex.continuous_re).continuousOn⟩) fun K hK _ => ?_
  · intro f h1 h2 h3
    refine inProb_congr (h f h1 h2 h3) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      have hne : γ ≠ 2 := ne_of_lt hγ
      refine ae_of_all _ fun ω => ?_
      show _ = ∫ x, f x ∂S04.stripArea γ (stripShape γ ω)
      rw [S04.stripArea, ite_eq_right hne]
      rfl
    · filter_upwards [shape_critical] with ω hω
      rw [hω.2]
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine sup_small (c := fun γ => |drift γ| * |R|) ?_ (fun _ => by positivity) fun γ ω z hz => ?_
    · have := (drift_tendsto.abs).mul_const |R|
      rwa [abs_zero, zero_mul] at this
    · rw [drift_two]
      refine (hat_lip _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      exact (Complex.abs_re_le_norm z).trans ((hR z hz).trans (le_abs_self R))

theorem area_fin {γ : ℝ} (hγ : γ < 2) (h : StripField) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points quantumStrip) :
    S04.stripArea γ h K < ⊤ := by
  rw [S04.stripArea, ite_eq_right hγ.ne]
  exact (P47.normalizedChaos_local hγ h).2 K hK hKU

theorem area_fin₂ (h : StripField) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ points quantumStrip) :
    S04.stripArea 2 h K < ⊤ := by
  rw [S04.stripArea, ite_eq_left rfl]
  exact (P47.criticalChaos_local h).2 K hK hKU

end CriticalFK.P98

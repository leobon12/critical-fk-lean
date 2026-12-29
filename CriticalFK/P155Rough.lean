import CriticalFK.P155Cut
import CriticalFK.P155Cov
import CriticalFK.P127Free
import CriticalFK.P130Field
import MoT.S03F3
import CriticalFK.P110Circle

/-! P155, part 6: on a small ball the lateral field of the strip is a rough part plus a continuous function; the rough
part is independent of the field outside of a bigger ball, and its law is in the class of local free fields. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03S2
open scoped NNReal ENNReal Real
namespace CriticalFK.P155

/-- The continuous function is read from its distribution in a Borel way. -/
theorem inv_reg (B : Window) : ∃ Φ : Fld B → C(points B, ℝ), Measurable Φ ∧ ∀ v : ℂ → ℝ, ContinuousOn v (points B) →
    ∀ w ∈ points B, fromC (Φ (regular B v)) w = v w := by
  have : LocallyCompactSpace (points B) := B.isOpen.locallyCompactSpace
  have : PolishSpace C(points B, ℝ) := LQGMetric.polishSpace_continuousMap _ _
  have := LQGMetric.standardBorelSpace_distOn B
  have hA := B.isOpen.measurableSet
  have hi : Function.Injective fun v : C(points B, ℝ) => regular B (fromC v) := fun p q hpq => by
    refine ContinuousMap.ext fun a => ?_
    have h5 := MoT.S03A2.reg_inj (fromC_cont p) (fromC_cont q) hpq a.2
    simpa [fromC] using h5
  obtain ⟨Φ, hΦ, he⟩ := ((meas_reg_fromC (A := points B) hA subset_rfl).measurableEmbedding hi).exists_measurable_extend
    measurable_id fun _ => ⟨0⟩
  refine ⟨Φ, hΦ, fun v hv w hw => ?_⟩
  have e1 : regular B v = regular B (fromC (toC v hv)) := reg_congr (fromC_toC hv).symm
  have e2 := congrFun he (toC v hv)
  simp only [Function.comp_apply] at e2
  rw [e1, e2]
  exact fromC_toC hv hw

/-- Two fields which differ by a continuous function differ by a Borel one. -/
theorem diff_reg (B : Window) : ∃ Φ : Fld B → C(points B, ℝ), Measurable Φ ∧ ∀ (S T : Fld B) (v : ℂ → ℝ), ContinuousOn v (points B) →
    S = T + regular B v → S = T + regular B (fromC (Φ (S - T))) := by
  obtain ⟨Φ, h1, h2⟩ := inv_reg B
  refine ⟨Φ, h1, fun S T v hv h => ?_⟩
  have e : S - T = regular B v := by rw [h, add_sub_cancel_left]
  rw [e, reg_congr (h2 v hv)]; exact h

theorem meas_sub {S : Type} [MeasurableSpace S] {W : Window} {a b : S → Fld W} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun s => a s - b s :=
  Lib.N2_3R.measurable_fld_iff.2 fun φ =>
    (Lib.N2_3R.measurable_fld_iff.1 ha φ).sub (Lib.N2_3R.measurable_fld_iff.1 hb φ)

theorem meas_fromC_at {A : Set ℂ} [LocallyCompactSpace A] (w : ℂ) : Measurable fun v : C(A, ℝ) => fromC v w := by
  by_cases hw : w ∈ A
  · simp only [fromC, hw, dite_true]; exact ContinuousMap.measurable_eval _
  · simp only [fromC, hw, dite_false]; exact measurable_const

/-- A field which differs from a local free field by a random continuous function is a local free field. -/
theorem loc_of_diff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {B : Window} {S T : Ω → Fld B} (mS : Measurable S)
    (mT : Measurable T) (hT : LocGFF B (P.map T))
    (h : ∀ᵐ o ∂P, ∃ v : ℂ → ℝ, ContinuousOn v (points B) ∧ S o = T o + regular B v) : LocGFF B (P.map S) := by
  have : LocallyCompactSpace (points B) := B.isOpen.locallyCompactSpace
  obtain ⟨Φ, mΦ, hΦ⟩ := diff_reg B
  have h1 := locGFF_add (P := P) (h := T) (u := fun o => fromC (Φ (S o - T o))) mT.aemeasurable
    (fun z => (meas_fromC_at z).comp (mΦ.comp (meas_sub mS mT))) (ae_of_all _ fun o => fromC_cont _) hT
  refine (congrArg (LocGFF B) (Measure.map_congr ?_)).mp h1
  filter_upwards [h] with o ⟨v, hv, e⟩
  exact (hΦ _ _ v hv e).symm

/-- Fields which differ by a random continuous function, one cell. -/
theorem dom_of_diff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {B : Window} {S T : Ω → Fld B} (mS : Measurable S)
    (mT : Measurable T) (hT : DomGFF B (P.map T))
    (h : ∀ᵐ o ∂P, ∃ v : ℂ → ℝ, ContinuousOn v (points B) ∧ S o = T o + regular B v) : DomGFF B (P.map S) := by
  have : LocallyCompactSpace (points B) := B.isOpen.locallyCompactSpace
  obtain ⟨Φ, mΦ, hΦ⟩ := diff_reg B
  have h1 := domGFF_iff.2 (Dom.add (P := P) (h := T) (D := B) (B := B) (E := id) (A := points B) B.isOpen.measurableSet subset_rfl mT.aemeasurable (mΦ.comp (meas_sub mS mT))
    (domGFF_iff.1 hT))
  refine (congrArg (DomGFF B) (Measure.map_congr ?_)).mp h1
  filter_upwards [h] with o ⟨v, hv, e⟩
  exact (hΦ _ _ v hv e).symm

theorem reg_neg {B : Window} {v : ℂ → ℝ} (hv : ContinuousOn v (points B)) : regular B v + regular B (fun z => -v z) = 0 := by
  rw [← reg_add (g := fun z => -v z) (loc_cont hv) (loc_cont hv.neg)]
  refine fext fun φ => ?_
  simp only [add_neg_cancel]
  rw [reg_apply (loc_cont continuousOn_const)]
  simp

theorem chg_zero {U V : Window} (f : ℂ → ℂ) (h : Fld U) : chg 0 V f h = S03F1.comp V f h := by
  unfold S03F1.comp chg
  congr 1
  funext z
  simp [corr, Q, QuantumZipper.Qc]

/-- The lateral field on the strip. -/
abbrev latS (Y : HField) : Fld quantumStrip := S03F1.comp quantumStrip Complex.exp Y

theorem meas_latS : Measurable latS := S03F1.measurable_comp S06O2.conf_exp

theorem law_snd : S04.stripNoiseLaw.map Prod.snd = gaussField hWin latH := by
  unfold S04.stripNoiseLaw fieldSample
  rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- The lateral field in a ball with closure in the strip. -/
theorem dom_ball_lat {z₀ : ℂ} {r : ℝ} (h : Metric.closedBall z₀ r ⊆ points quantumStrip) :
    DomGFF (ballW z₀ r) ((gaussField hWin latH).map (restrictField (ballW z₀ r) ∘ latS)) := by
  obtain ⟨n, hn⟩ := P110.bigPart_cover (isCompact_closedBall z₀ r) h
  have hB : ballW z₀ r ≤ quantumStrip := Metric.ball_subset_closedBall.trans h
  have hexp := S06O2.conf_exp
  have hc : Conf Complex.exp (ballW z₀ r) (P110.bigDisk n) :=
    ⟨hexp.diff.mono hB, hexp.inj.mono hB, fun z hz => (P110.conf_bigPart n).maps (hn (Metric.ball_subset_closedBall hz))⟩
  have h1 := domGFF_chg 0 (show Bornology.IsBounded (points (P110.bigDisk n)) from Metric.isBounded_ball) hc (P110.dom_lat n)
  rw [Measure.map_map (measurable_chg 0 hc) (Lib.N2_3R.measurable_restrictField (P110.bigDisk_le n))] at h1
  refine (congrArg (fun F => DomGFF (ballW z₀ r) ((gaussField hWin latH).map F)) (funext fun Y => ?_)).mp h1
  show chg 0 (ballW z₀ r) Complex.exp (restrictField (P110.bigDisk n) Y) = restrictField (ballW z₀ r) (latS Y)
  rw [chg_rest 0 hc (P110.bigDisk_le n), latS, ← chg_zero, rest_chg 0 hexp hB]

theorem gauss_prob : IsProbabilityMeasure (gaussField hWin latH) := by
  rw [← law_snd]
  have : IsProbabilityMeasure S04.stripNoiseLaw := inferInstance
  exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 this

/-- **The rough part.** -/
theorem rough {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hS : Metric.closedBall z₀ ρ ⊆ points quantumStrip) :
    ∃ ζ : HField → Fld (ballW z₀ (ρ / 2)), Measurable ζ ∧
      (∀ᵐ Y ∂gaussField hWin latH, ∃ v : ℂ → ℝ, ContinuousOn v (points (ballW z₀ (ρ / 2))) ∧
        restrictField (ballW z₀ (ρ / 2)) (latS Y) = ζ Y + regular _ v) ∧
      DomGFF (ballW z₀ (ρ / 2)) ((gaussField hWin latH).map ζ) ∧
      ∀ V : Window, V ≤ quantumStrip → Disjoint (points V) (Metric.ball z₀ ρ) →
        IndepFun ζ (fun Y => restrictField V (latS Y)) (gaussField hWin latH) := by
  have := gauss_prob
  obtain ⟨τ, h1, h2⟩ := cut hρ hS
  have hB : ballW z₀ (ρ / 2) ≤ quantumStrip := (Metric.ball_subset_ball (by linarith)).trans (Metric.ball_subset_closedBall.trans hS)
  have mr : Measurable fun Y => restrictField (ballW z₀ (ρ / 2)) (latS Y) := (Lib.N2_3R.measurable_restrictField hB).comp meas_latS
  have h3 : ∀ᵐ Y ∂gaussField hWin latH, ∃ v : ℂ → ℝ, Continuous v ∧ ∀ φ, restrictField (ballW z₀ (ρ / 2)) (latS Y) φ =
      latS Y (τ φ) + ∫ z, v z * φ z := by
    obtain ⟨Ψ, -, -, hΨ⟩ := S03F3.modes_half
    filter_upwards [hΨ] with Y hY
    obtain ⟨c, c1, c2⟩ := h2 _ Y hY
    exact ⟨c, c1, fun φ => by rw [S03F1.restrict_eval hB]; exact c2 φ⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h3)
  have hgood : ∀ Y ∉ N, ∃ v : ℂ → ℝ, Continuous v ∧ ∀ φ, restrictField (ballW z₀ (ρ / 2)) (latS Y) φ =
      latS Y (τ φ) + ∫ z, v z * φ z := fun Y hY => by by_contra h; exact hY (hN h)
  choose! v hv1 hv2 using hgood
  classical
  let ζ : HField → Fld (ballW z₀ (ρ / 2)) := fun Y => if Y ∈ N then 0 else restrictField _ (latS Y) - regular _ (v Y)
  have hζ : ∀ Y ∉ N, ∀ φ, ζ Y φ = latS Y (τ φ) := fun Y hY φ => by
    show (if Y ∈ N then 0 else restrictField _ (latS Y) - regular _ (v Y) : Fld _) φ = _
    rw [ite_eq_right hY]
    show restrictField _ (latS Y) φ - regular _ (v Y) φ = _
    rw [hv2 Y hY, reg_apply (loc_cont (hv1 Y hY).continuousOn)]; ring
  have mτ : ∀ φ, Measurable fun Y => latS Y (τ φ) := fun φ => Lib.N2_3R.measurable_fld_iff.1 meas_latS (τ φ)
  have mζ : Measurable ζ := by
    refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    have e : (fun Y => ζ Y φ) = fun Y => if Y ∈ N then 0 else latS Y (τ φ) := by
      funext Y
      by_cases h : Y ∈ N
      · show (if Y ∈ N then 0 else restrictField _ (latS Y) - regular _ (v Y) : Fld _) φ = _
        rw [ite_eq_left h, ite_eq_left h]; rfl
      · rw [hζ Y h, ite_eq_right h]
    rw [e]; exact Measurable.ite hNm measurable_const (mτ φ)
  have hN1 : ∀ᵐ Y ∂gaussField hWin latH, Y ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have h4 : ∀ Y ∉ N, restrictField (ballW z₀ (ρ / 2)) (latS Y) = ζ Y + regular _ (v Y) := fun Y hY => by
    show _ = (if Y ∈ N then 0 else restrictField _ (latS Y) - regular _ (v Y) : Fld _) + _
    rw [ite_eq_right hY, sub_add_cancel]
  refine ⟨ζ, mζ, hN1.mono fun Y hY => ⟨v Y, (hv1 Y hY).continuousOn, h4 Y hY⟩, ?_, fun V hV hVb => ?_⟩
  · have h5 := dom_ball_lat (z₀ := z₀) (r := ρ / 2) ((Metric.closedBall_subset_closedBall (by linarith)).trans hS)
    refine dom_of_diff mζ mr h5 (hN1.mono fun Y hY => ⟨fun z => -v Y z, (hv1 Y hY).neg.continuousOn, ?_⟩)
    show ζ Y = restrictField _ (latS Y) + _
    rw [h4 Y hY, add_assoc, reg_neg (hv1 Y hY).continuousOn, add_zero]
  · have hg : S03F1.IsGauss hWin latH (gaussField hWin latH) id := S03F3.gauss_self S03F3.exists_latH
    have h6 := indep_out hg (Metric.ball_subset_closedBall.trans hS) τ h1 hV hVb
    have h7 : IndepFun (fun Y φ => ζ Y φ) (fun Y => restrictField V (latS Y)) (gaussField hWin latH) :=
      h6.congr (hN1.mono fun Y hY => funext fun φ => (hζ Y hY φ).symm) (ae_of_all _ fun _ => rfl)
    rw [IndepFun_iff_Indep] at h7 ⊢
    exact indep_of_indep_of_le_left h7 (S03F2.comap_field_le ζ)

end CriticalFK.P155

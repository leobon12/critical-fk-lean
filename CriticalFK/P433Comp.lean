import MoT.Sk03Bridge
import MoT.S24N15AB
import MoT.S11ZA2A

/-! P433, part E: length and area near the tag, `γ < 2`. If the field in the coordinate `e^L (ζ - e)` is, in the half-disk of radius `e^L`,
another field plus a continuous function `w`, then length and area there are those of the other field, times `e^{(γ/2) w}`, `e^{γ w}`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk03 MoT.Sk24t
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {γ : ℝ}

theorem eL0 (γ : ℝ) (h : HField) : edgeLen γ {0}ᶜ h = qLen γ h := edgeLen_half γ _ h

/-- The disk of radius `e^L` about the tag, on the line. -/
def JL (L : ℝ) : Set ℝ := {x | x ≠ 0 ∧ |x| < Real.exp L}

abbrev WL (L : ℝ) : Window := ballWin hWin (Real.exp L)

theorem WL_le (L : ℝ) : WL L ≤ hWin := S11ZG.ballWin_le hWin _

theorem isOpen_JL (L : ℝ) : IsOpen (JL L) :=
  isOpen_compl_singleton.inter (isOpen_lt continuous_abs continuous_const)

theorem flat_JL (L : ℝ) : FlatEdge (WL L) (JL L) := by
  refine ⟨isOpen_JL L, fun x hx => ⟨Real.exp L - |x|, sub_pos.2 hx.2, ?_⟩⟩
  ext z
  refine ⟨fun h => ⟨h.2, (S11ZA.mem_ballWin.1 h.1).2⟩, fun h => ⟨S11ZA.mem_ballWin.2 ⟨?_, h.2⟩, h.1⟩⟩
  have h1 : ‖z - x‖ < Real.exp L - |x| := mem_ball_iff_norm.1 h.1
  have h2 := norm_sub_norm_le z (x : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  linarith

/-- The chart on the line. -/
def tg (L x : ℝ) : ℝ := Real.exp (-L) * x + Real.exp 1

theorem tg_ne {L x : ℝ} (hx : |x| < Real.exp L) : 1 < tg L x := by
  have h1 : |Real.exp (-L) * x| < 1 := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-L) * |x| < Real.exp (-L) * Real.exp L := mul_lt_mul_of_pos_left hx (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have h2 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  unfold tg; linarith [(abs_lt.1 h1).1]

theorem conf_tg (L : ℝ) : Conf (affChart (Real.exp (-L)) (Real.exp 1)) (WL L) hWin where
  diff := (S24N15A.conf_aff _ _ (Real.exp_pos _)).diff.mono (WL_le L)
  inj := (S24N15A.conf_aff _ _ (Real.exp_pos _)).inj.mono (WL_le L)
  maps := (S24N15A.conf_aff _ _ (Real.exp_pos _)).maps.mono_left (WL_le L)

theorem edge_tg (L : ℝ) : EdgeChart (affChart (Real.exp (-L)) (Real.exp 1)) (WL L) hWin (JL L) {0}ᶜ (tg L) := by
  refine ⟨conf_tg L, flat_JL L, fun x hx => ⟨(one_pos.trans (tg_ne hx.2)).ne', ?_⟩⟩
  have h : Continuous (affChart (Real.exp (-L)) (Real.exp 1)) := by unfold affChart; fun_prop
  have h2 := h.tendsto (x : ℂ)
  rw [show affChart (Real.exp (-L)) (Real.exp 1) (x : ℂ) = ((tg L x : ℝ) : ℂ) by simp [affChart, tg]] at h2
  exact h2.mono_left nhdsWithin_le_nhds

theorem zoom_chg (L : ℝ) (k : HField) : zoomFld γ L k = chg γ (WL L) (affChart (Real.exp (-L)) (Real.exp 1)) k :=
  S03S2.rest_chg γ (S24N15A.conf_aff (Real.exp (-L)) (Real.exp 1) (Real.exp_pos _)) (WL_le L) k

/-- **Length near the tag.** -/
theorem near_len (hγ : γ ∈ Ioo (0 : ℝ) 2) {k κ : HField} {L : ℝ} (H : EdgeGood γ {0}ᶜ k) (Hκ : EdgeGood γ {0}ᶜ κ) {w : ℂ → ℝ}
    (hw : ContinuousOn w (points (WL L) ∪ onLine (JL L))) (e : zoomFld γ L k = restrictField (WL L) κ + regular (WL L) w)
    {B : Set ℝ} (hB : B ⊆ JL L) (hBm : MeasurableSet B) :
    qLen γ k (tg L '' B) = ∫⁻ x in B, ENNReal.ofReal (Real.exp (γ / 2 * w x)) ∂qLen γ κ := by
  obtain ⟨-, -, h1, h2⟩ := S03A4.edge_chart hγ S03A6B.flat0 H (edge_tg L)
  have h0 : JL L ⊆ ({0}ᶜ : Set ℝ) := fun x hx => hx.1
  have h3 := S03A4.edge_restrict (WL_le L) (flat_JL L) h0 Hκ.lim
  have hw' : ContinuousOn (fun z => -w z) (points (WL L) ∪ onLine (JL L)) := hw.neg
  have hloc := S03S2.loc_cont (hw.mono subset_union_left)
  have hloc' := S03S2.loc_cont (hw'.mono subset_union_left)
  have e' : restrictField (WL L) κ = chg γ (WL L) (affChart (Real.exp (-L)) (Real.exp 1)) k + regular (WL L) fun z => -w z := by
    rw [← zoom_chg, e, add_assoc, ← S03S2.reg_add hloc hloc']
    rw [show (fun z => w z + -w z) = fun _ => (0 : ℝ) from funext fun z => add_neg_cancel _, Lib.N25_2.regular_zero, add_zero]
  have h4 := A2d_of hγ (flat_JL L) h1 hw'
  rw [← e'] at h4
  have h5 := (A2d_of hγ (flat_JL L) h4.1 hw).2
  rw [← e, zoom_chg, h3.2, eL0] at h5
  have h6 := h2 B hB hBm
  rw [eL0] at h6
  rw [← h6, h5, withDensity_apply _ hBm, Measure.restrict_restrict hBm, inter_eq_left.2 hB]

/-- **Area near the tag.** -/
theorem near_area (hγ : γ ∈ Ioo (0 : ℝ) 2) {k κ : HField} {L : ℝ} (H : AreaGood γ k) (Hκ : AreaGood γ κ) {w : ℂ → ℝ}
    (hw : ContinuousOn w (points (WL L))) (e : zoomFld γ L k = restrictField (WL L) κ + regular (WL L) w)
    {B : Set ℂ} (hB : B ⊆ points (WL L)) (hBm : MeasurableSet B) :
    qArea γ k (affChart (Real.exp (-L)) (Real.exp 1) '' B) = ∫⁻ z in B, ENNReal.ofReal (Real.exp (γ * w z)) ∂qArea γ κ := by
  obtain ⟨h1, h2⟩ := S03A4.area_chart hγ H (conf_tg L)
  have h3 := S03A4.area_restrict (WL_le L) Hκ.lim
  have hw' : ContinuousOn (fun z => -w z) (points (WL L)) := hw.neg
  have e' : restrictField (WL L) κ = chg γ (WL L) (affChart (Real.exp (-L)) (Real.exp 1)) k + regular (WL L) fun z => -w z := by
    rw [← zoom_chg, e, add_assoc, ← S03S2.reg_add (S03S2.loc_cont hw) (S03S2.loc_cont hw')]
    rw [show (fun z => w z + -w z) = fun _ => (0 : ℝ) from funext fun z => add_neg_cancel _, Lib.N25_2.regular_zero, add_zero]
  have h4 := S03A2M.area_add hγ h1 hw'
  rw [← e'] at h4
  have h5 := (S03A2M.area_add hγ h4.1 hw).2
  rw [← e, zoom_chg, h3.2] at h5
  rw [← h2 B hB hBm, h5, withDensity_apply _ hBm, Measure.restrict_restrict hBm, inter_eq_left.2 hB]

end CriticalFK.P433

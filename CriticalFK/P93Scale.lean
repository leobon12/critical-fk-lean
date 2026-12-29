import CriticalFK.P93Correct
import CriticalFK.P95Average
import CriticalFK.P40Reference
import MoT.S03S2F

/-! The boundary mass of the reflected whole-plane field scales exactly. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open MoT.S03A9A
open LQGMetric (circleAvg affineComp addConst testAffinePull)
open scoped NNReal ENNReal Classical

namespace CriticalFK.P93

/-- The whole-plane law, normalized on the unit circle. -/
abbrev W : Measure PlaneField := S01.wholePlaneLaw

/-- The reflected whole-plane field. -/
abbrev refl (h : PlaneField) : HField := S03F1.evenFld hWin h

/-- The mass of the reflected field on the real line, in initial units. -/
def line (γ : ℝ) (h : PlaneField) (J : Set ℝ) : ℝ≥0∞ :=
  S04.boundaryBelow γ (univ : Set ℝ) (refl h) J

theorem line_eq (γ : ℝ) (h : PlaneField) (J : Set ℝ) :
    line γ h J = (ENNReal.ofReal (S04.gap γ))⁻¹ * edgeLen γ univ (refl h) J := rfl

/-- The field seen at scale `ρ` around `x`, normalized again. -/
def zoom (ρ x : ℝ) (h : PlaneField) : PlaneField :=
  addConst (affineComp ρ x h) (-circleAvg h ρ x)

theorem flat_line : FlatEdge hWin univ := ⟨isOpen_univ, fun _ _ => ⟨1, one_pos, inter_comm _ _⟩⟩

variable {ρ : ℝ}

theorem scale_conf (hρ : 0 < ρ) (x : ℝ) : Conf (sim (0 : ℂ) x 1 ρ) hWin hWin := by
  refine ⟨fun w _ => (sim_deriv 0 (x : ℂ) 1 ρ w).differentiableAt.differentiableWithinAt,
    fun a _ b _ h => ?_, fun z hz => ?_⟩
  · have h1 := congrArg (sim (x : ℂ) 0 ρ 1) h
    rwa [sim_surj hρ one_pos, sim_surj hρ one_pos] at h1
  · have h := (sim_im (x := 0) (y := x) one_pos hρ z).2 hz
    exact (show 0 < (sim (0 : ℂ) x 1 ρ z).im by simpa using h)

theorem scale_chart (hρ : 0 < ρ) (x : ℝ) : EdgeChart (sim (0 : ℂ) x 1 ρ) hWin hWin univ univ
    fun t => x + ρ * t := by
  refine ⟨scale_conf hρ x, flat_line, fun t _ => ⟨mem_univ _, ?_⟩⟩
  have h := ((sim_deriv (0 : ℂ) x 1 ρ t).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := points hWin))
  have e : sim (0 : ℂ) x 1 ρ t = ((x + ρ * t : ℝ) : ℂ) := by unfold sim; push_cast; ring
  rwa [e] at h

/-- Reflection commutes with real affine maps. -/
theorem even_affine (hρ : 0 < ρ) (x : ℝ) (k : PlaneField) :
    S03F1.comp hWin (sim (0 : ℂ) x 1 ρ) (refl k) = refl (affineComp ρ x k) := by
  have hc := scale_conf hρ x
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  refine S03S2.fext fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hc.diff hc.inj hc.maps φ
  have hv : ∀ v, ψ (sim (0 : ℂ) x 1 ρ v) * ρ ^ 2 = φ v := fun v => by
    by_cases hz : v ∈ points hWin
    · have h := hψ.val v hz
      rwa [(sim_deriv 0 (x : ℂ) 1 ρ v).deriv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_one] at h
    · rw [hψ.off _ (by
        rintro ⟨w, hw, he⟩
        have h1 := congrArg (sim (x : ℂ) 0 ρ 1) he
        rw [sim_surj hρ one_pos, sim_surj hρ one_pos] at h1
        exact hz (h1 ▸ hw)), S03F1.test_off φ hz, zero_mul]
  have e : testAffinePull ρ x (S03F1.evenTest ⊤ φ) = ρ ^ 2 • S03F1.evenTest ⊤ ψ := by
    refine TestFunction.ext fun w => ?_
    rw [LQGMetric.testAffinePull_apply _ _ hρ.ne', FunLike.coe_smul, Pi.smul_apply,
      S03S2.evenTest_app P95.star_top le_top, S03S2.evenTest_app P95.star_top le_top, ← hv, ← hv,
      smul_eq_mul]
    have e1 : sim (0 : ℂ) x 1 ρ ((w - x) / ρ) = w := by
      unfold sim; push_cast; field_simp; ring
    have e2 : sim (0 : ℂ) x 1 ρ (star ((w - x) / ρ)) = star w := by
      have : star ((w - (x : ℂ)) / ρ) = (star w - x) / ρ := by
        simp [Complex.conj_ofReal]
      rw [this]; unfold sim; push_cast; field_simp; ring
    rw [e1, e2]; ring
  unfold S03F1.comp
  rw [hψ.apply hc.diff hc.inj hc.maps continuousOn_const, S03F1.evenFld_eval P95.star_top le_top,
    S03F1.evenFld_eval P95.star_top le_top, LQGMetric.GFFInv.affineComp_apply, e, map_smul, smul_eq_mul]
  have : ρ ^ 2 ≠ 0 := by positivity
  simp only [zero_mul, integral_zero, add_zero]
  field_simp

theorem refl_shift (k : PlaneField) (c : ℝ) :
    refl (IGBlueprint.shift k c) = refl k + regular hWin fun _ => √2 * c := by
  unfold refl IGBlueprint.shift
  rw [S03S2.even_add P95.star_top le_top, S03S2.even_reg P95.star_top le_top continuousOn_const]
  congr 2
  funext z
  have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold S03S2.evenFn
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity), ← mul_assoc, this, two_mul]

/-- Constants multiply the mass. -/
theorem below_const {γ : ℝ} {U : Window} {I : Set ℝ} (hI : FlatEdge U I) {h : Fld U}
    (hh : EdgeGood γ I h) (m : ℝ) (J : Set ℝ) :
    S04.boundaryBelow γ I (h + regular U fun _ => m) J =
      ENNReal.ofReal (Real.exp (γ / 2 * m)) * S04.boundaryBelow γ I h J := by
  change _ * edgeLen γ I _ J = _ * (_ * edgeLen γ I h J)
  rw [edge_add hI hh continuousOn_const, withDensity_const, Measure.smul_apply, smul_eq_mul]
  ring

theorem refl_loc (J : Set ℝ) : LocGFFEdge hWin J (W.map refl) := by
  have h1 : S03F1.IsFree ⊤ S03F1.kerC W id :=
    (S03F1.free_plane_iff measurable_id).2 P40.wholePlaneLaw_normalized.1
  have h2 := h1.even P95.star_top (le_top (a := hWin)) (S03F1.ker_kerC ⊤) fun z w => by
    rw [S03F1.kerC_star, star_star]
  rw [show (fun z w => S03F1.kerC z w + S03F1.kerC z (star w)) = S03F1.kerH from
    funext fun z => funext fun w => (S03F1.kerH_eq z w).symm] at h2
  exact S03S2.edge_free h2 J

theorem measurable_refl : Measurable refl := S03F1.measurable_evenFld P95.star_top le_top

theorem refl_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ h ∂W, EdgeGood γ univ (refl h) :=
  ae_of_ae_map measurable_refl.aemeasurable (edge_good hγ flat_line (refl_loc univ))

theorem measurable_line (γ : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    Measurable fun h => line γ h J := by
  have h := ((S03A2M.choice_borel γ).2 _ _ flat_line).1
  exact ((Measure.measurable_coe hJ).comp (h.comp measurable_refl)).const_mul _

theorem zoom_law (hρ : 0 < ρ) (x : ℝ) : W.map (zoom ρ x) = W :=
  (LQGMetric.CircleAvg.map_affine_sub_circleAvg P40.wholePlaneLaw_normalized hρ (x : ℂ)).trans
    Measure.map_id

theorem measurable_zoom (ρ x : ℝ) : Measurable (zoom ρ x) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  simp only [zoom, LQGMetric.GFFInv.addConst_apply, LQGMetric.GFFInv.affineComp_apply]
  exact ((LQGMetric.measurable_distOn_apply _).const_mul _).add
    ((LQGMetric.measurable_circleAvg_left ρ _).neg.const_mul _)

/-- **Exact scaling.** -/
theorem line_scale {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hρ : 0 < ρ) (x : ℝ) : ∀ᵐ h ∂W, ∀ a b : ℝ,
    line γ h (Ioo (x + ρ * a) (x + ρ * b)) =
      ENNReal.ofReal (Real.exp (γ / 2 * (√2 * circleAvg h ρ x + MoT.Q γ * Real.log ρ))) *
        line γ (zoom ρ x h) (Ioo a b) := by
  have h2 : ∀ᵐ h ∂W, EdgeGood γ univ (refl (zoom ρ x h)) :=
    ae_of_ae_map (measurable_zoom ρ x).aemeasurable (by rw [zoom_law hρ]; exact refl_good hγ)
  filter_upwards [refl_good hγ, h2] with h h1 h2 a b
  obtain ⟨-, -, -, h3⟩ := S03A4.edge_chart hγ flat_line h1 (scale_chart hρ x)
  have h4 := h3 (Ioo a b) (subset_univ _) measurableSet_Ioo
  have himg : (fun t => x + ρ * t) '' Ioo a b = Ioo (x + ρ * a) (x + ρ * b) := by
    rw [show (fun t => x + ρ * t) = (fun t => x + t) ∘ fun t => ρ * t from rfl, image_comp,
      image_mul_left_Ioo hρ, image_const_add_Ioo]
  have e : chg γ hWin (sim (0 : ℂ) x 1 ρ) (refl h) = refl (zoom ρ x h) +
      regular hWin fun _ => √2 * circleAvg h ρ x + MoT.Q γ * Real.log ρ := by
    have e1 : affineComp ρ x h = IGBlueprint.shift (zoom ρ x h) (circleAvg h ρ x) := by
      rw [S03F1.shift_eq_addConst, zoom, LQGMetric.GFFLaw.addConst_addConst, neg_add_cancel,
        LQGMetric.GFFLaw.addConst_zero']
    rw [S03S2.chg_eq γ (scale_conf hρ x), even_affine hρ, e1, refl_shift, add_assoc,
      S03S2.reg_congr (f := MoT.corr γ (sim (0 : ℂ) x 1 ρ)) (g := fun _ => MoT.Q γ * Real.log ρ)
        fun w _ => by rw [corr_sim γ one_pos hρ, div_one],
      ← S03S2.reg_add (S03S2.loc_cont continuousOn_const) (S03S2.loc_cont continuousOn_const)]
  rw [himg, e] at h4
  have h5 := below_const flat_line h2 (√2 * circleAvg h ρ x + MoT.Q γ * Real.log ρ) (Ioo a b)
  rw [← line] at h5
  rw [← h5, line_eq, ← h4]
  rfl

end CriticalFK.P93

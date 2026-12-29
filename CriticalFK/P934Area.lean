import CriticalFK.P616Area
import CriticalFK.P616Path
import CriticalFK.P291Bulk
import CriticalFK.P99Limit
import CriticalFK.P52Selector
import CriticalFK.F12CylinderArea
import MoT.S06P1BO4s

/-! P934, 2: for ONE sample, the area of the disk which is not in the window `|z| < e^K` of the chart of the maximum: a ring, compared with the sphere,
and the collar `e^{-1} ≤ |u| < 1`, where the radial part is very negative. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P934
open MoT MoT.S03F1 MoT.S03S2 CriticalFK.S49 P616

/-- The sphere with height 0. -/
def base (p : Paths × PlaneField) : CField := S01.chargedCylinder 2 (S01.cylinderShape 0 (p.1.1, p.1.2, p.2))

theorem two_shift (H : ℝ) (p : Paths × PlaneField) : twoEndedAt (H, (p.1.1, p.1.2, p.2)) = shift (base p) H := F12.charged_shift 2 _ _

theorem two_area (H : ℝ) (p : Paths × PlaneField) :
    S01.criticalChaos (twoEndedAt (H, (p.1.1, p.1.2, p.2))) = ENNReal.ofReal (Real.exp (2 * H)) • S01.criticalChaos (base p) := by
  rw [two_shift, P52.criticalChaos_shift]

def far (K : ℝ) : Set ℂ := {z | Real.exp K ≤ ‖z‖}
def col : Set ℂ := {u | Real.exp (-1) ≤ ‖u‖ ∧ ‖u‖ < 1}
theorem far_meas (K : ℝ) : MeasurableSet (far K) := measurableSet_le measurable_const measurable_norm
theorem col_meas : MeasurableSet col := (measurableSet_le measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)

/-- The radial part of the disk. -/
def radD (w : Paths) (H T : ℝ) (u : ℂ) : ℝ := H - deficit w (Real.log ‖u‖ + T) - 2 * Real.log ‖u‖

theorem radD_cont {w : Paths} (hw : Continuous (deficit w)) (H T : ℝ) : ContinuousOn (radD w H T) (points pWin) := by
  have cl : ContinuousOn (fun u : ℂ => Real.log ‖u‖) (points pWin) := P52.continuousOn_lognorm.mono fun u hu => mem_del.2 (P603.p_ne hu)
  exact (continuousOn_const.sub (hw.comp_continuousOn (cl.add continuousOn_const))).sub (continuousOn_const.mul cl)

theorem polar_eq (l : ℝ) (w : Paths) (G : PField) (M : ℝ) :
    polarDisk l (w, G, M) = G + regular pWin (radD w (edgeValue l G + M) (lastTime w M)) := rfl

theorem col_log {u : ℂ} (hu : u ∈ col) : -1 ≤ Real.log ‖u‖ ∧ Real.log ‖u‖ < 0 := by
  have h0 : 0 < ‖u‖ := (Real.exp_pos _).trans_le hu.1
  exact ⟨(Real.le_log_iff_exp_le h0).2 hu.1, Real.log_neg h0 hu.2⟩

/-- The area of a chart. -/
theorem image_area {w : Paths} {K l M : ℝ} {G : PField} (hK : K ≤ lastTime w M) (hg : P47.CriticalGood (polarDisk l (w, G, M))) {B : Set ℂ}
    (hB : B ⊆ points (coreWin K)) (mB : MeasurableSet B) :
    S01.criticalChaos (polarDisk l (w, G, M)) (dil (lastTime w M) '' B) =
      S01.criticalChaos (chg 2 (coreWin K) (dil (lastTime w M)) (polarDisk l (w, G, M))) B :=
  ((P291.ag_chart (conf_core hK) hg).2 B hB mB).symm

/-- **One sample.** -/
theorem one_sample {w : Paths} (hw : Up w) {a : Mode → ℝ} (ha : Fine a) {Y : PlaneField} {l M K T₀ M₀ D m S : ℝ} (hKT : K ≤ T₀)
    (hM : M₀ ≤ M) (hD : 0 ≤ D) (h4 : deficit w (T₀ + 2) < M₀) (h5 : lastTime w D < T₀) (hT₀ : 0 ≤ T₀)
    (hS : ∀ u : ℂ, ‖u‖ ≤ Real.exp (-1) → harm a u ≤ S) (hG : P47.CriticalGood (latSum (Y, a)))
    (hX : P47.CriticalGood (base (w, dilY (lastTime w M) Y))) (hm : edgeValue l (latSum (Y, a)) + M ≤ m) :
    K < lastTime w M ∧ mass 2 (polarDisk l (w, latSum (Y, a), M)) ≤ mass 2 (centredDisk K l (w, latSum (Y, a), M)).2 +
      (ENNReal.ofReal (Real.exp (2 * S)) * (ENNReal.ofReal (Real.exp (2 * m)) * S01.criticalChaos (base (w, dilY (lastTime w M) Y)) (far K)) +
        ENNReal.ofReal (Real.exp (2 * (m - D + 2))) * S01.criticalChaos (latSum (Y, a)) col) := by
  have hT : T₀ + 2 ≤ lastTime w M := le_csSup (hw.bdd M) ⟨by linarith, (h4.le.trans hM)⟩
  have hK : K < lastTime w M := by linarith
  refine ⟨hK, ?_⟩
  set T := lastTime w M with hTdef
  set G := latSum (Y, a) with hGdef
  set H := edgeValue l G + M with hHdef
  have hP : P47.CriticalGood (polarDisk l (w, G, M)) := by
    rw [polar_eq]; exact P47.criticalGood_add hG (radD_cont hw.1 _ _)
  set μ := S01.criticalChaos (polarDisk l (w, G, M)) with hμ
  let R : Set ℂ := {z | Real.exp K ≤ ‖z‖ ∧ ‖z‖ < Real.exp (T - 1)}
  have mR : MeasurableSet R := (measurableSet_le measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)
  have hR : R ⊆ points (coreWin (T - 1)) := fun z hz =>
    mem_core.2 ⟨norm_pos_iff.1 ((Real.exp_pos _).trans_le hz.1), hz.2⟩
  -- the window
  have b1 : μ (dil T '' points (coreWin K)) ≤ mass 2 (centredDisk K l (w, G, M)).2 := by
    rw [hμ, image_area hK.le hP Subset.rfl (coreWin K).isOpen.measurableSet]
    have : (centredDisk K l (w, G, M)).2 = chg 2 (coreWin K) (dil T) (polarDisk l (w, G, M)) := ite_eq_left hK
    rw [this]
    unfold S49.mass
    rw [area_eq]
    exact measure_mono (subset_univ _)
  -- the ring
  have b2 : μ (dil T '' R) ≤ ENNReal.ofReal (Real.exp (2 * S)) *
      (ENNReal.ofReal (Real.exp (2 * m)) * S01.criticalChaos (base (w, dilY T Y)) (far K)) := by
    rw [hμ, image_area (by linarith : T - 1 ≤ T) hP hR mR]
    have hXg : P47.CriticalGood (twoEndedAt (H, (w.1, w.2, dilY T Y))) := by
      rw [two_shift H (w, dilY T Y)]
      exact P47.criticalGood_add hX (u := fun _ => H) continuousOn_const
    refine (inner_area hw.1 ha l M Y hS rfl hXg mR).trans ?_
    rw [two_area H (w, dilY T Y), Measure.smul_apply, smul_eq_mul]
    gcongr
    exact fun z hz => hz.1
  -- the collar
  have b3 : μ col ≤ ENNReal.ofReal (Real.exp (2 * (m - D + 2))) * S01.criticalChaos G col := by
    rw [hμ, polar_eq]
    refine area_add_le hG (radD_cont hw.1 _ _) col_meas fun u hu => ?_
    obtain ⟨h1, h2⟩ := col_log hu
    have h3 : D < deficit w (Real.log ‖u‖ + T) := hw.after hD (by linarith)
    show H - deficit w (Real.log ‖u‖ + T) - 2 * Real.log ‖u‖ ≤ _
    linarith
  have cover : (univ : Set ℂ) ⊆ (points pWin)ᶜ ∪ (dil T '' points (coreWin K) ∪ (dil T '' R ∪ col)) := fun u _ => by
    by_cases hu : u ∈ points pWin
    · refine Or.inr ?_
      obtain ⟨h0, h1⟩ := P603.mem_p.1 hu
      by_cases hc : Real.exp (-1) ≤ ‖u‖
      · exact Or.inr (Or.inr ⟨hc, h1⟩)
      · have e : dil T (dil (-T) u) = u := by
          unfold dil
          rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp
        have n1 : ‖dil (-T) u‖ < Real.exp (T - 1) := by
          rw [norm_dil, neg_neg, sub_eq_add_neg, Real.exp_add]
          exact mul_lt_mul_of_pos_left (not_le.1 hc) (Real.exp_pos _)
        by_cases hk : ‖dil (-T) u‖ < Real.exp K
        · exact Or.inl ⟨_, mem_core.2 ⟨mul_ne_zero (dil_ne _) (norm_pos_iff.1 h0), hk⟩, e⟩
        · exact Or.inr (Or.inl ⟨_, ⟨not_lt.1 hk, n1⟩, e⟩)
    · exact Or.inl hu
  have h0 : mass 2 (polarDisk l (w, G, M)) = μ univ := by unfold S49.mass; rw [area_eq]
  rw [h0]
  calc μ univ ≤ μ (points pWin)ᶜ + (μ (dil T '' points (coreWin K)) + (μ (dil T '' R) + μ col)) :=
        (measure_mono cover).trans ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_union_le _ _)))))
    _ ≤ _ := by rw [hμ, P99.chaos_off, zero_add]; exact add_le_add b1 (add_le_add b2 b3)

/-- The lateral field has finite area in the collar if the disk has finite area. -/
theorem col_fin {w : Paths} (hw : Up w) {G : PField} (hG : P47.CriticalGood G) {l M : ℝ} (h : mass 2 (polarDisk l (w, G, M)) < ⊤) :
    S01.criticalChaos G col < ⊤ := by
  set T := lastTime w M
  set H := edgeValue l G + M
  have cF := radD_cont hw.1 H T
  obtain ⟨c, hc⟩ := (isCompact_Icc (a := T - 1) (b := T)).bddAbove_image hw.1.continuousOn
  have e : G = polarDisk l (w, G, M) + regular pWin (fun u => -radD w H T u) := by
    rw [polar_eq, reg_neg (loc_cont cF), add_neg_cancel_right]
  have hP : P47.CriticalGood (polarDisk l (w, G, M)) := by
    rw [polar_eq]; exact P47.criticalGood_add hG cF
  have := area_add_le hP cF.neg col_meas (c := c - H) fun u hu => by
    obtain ⟨h1, h2⟩ := col_log hu
    have h3 : deficit w (Real.log ‖u‖ + T) ≤ c := hc ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
    show -(H - deficit w (Real.log ‖u‖ + T) - 2 * Real.log ‖u‖) ≤ _
    linarith
  rw [e]
  refine this.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono (subset_univ _)).trans_lt ?_))
  unfold S49.mass at h
  rwa [area_eq] at h

/-- The lateral field of the disk is good if the one of the plane is. -/
theorem lat_good {Y : PlaneField} (h : P47.CriticalGood (restrictField deletedPlane Y)) {a : Mode → ℝ} (ha : Fine a) :
    P47.CriticalGood (latSum (Y, a)) := by
  have sp : pWin ≤ deletedPlane := fun u hu => mem_del.2 (P603.p_ne hu)
  have hi : Conf id pWin deletedPlane := ⟨differentiableOn_id, injOn_id _, fun _ hz => sp hz⟩
  have h1 := (P291.ag_chart hi h).1
  rw [S06P1B.chg_id_restrict 2 sp, rest_rest sp le_top] at h1
  exact P47.criticalGood_add h1 (ha.cont.mono fun u hu => mem_ball_zero_iff.2 (P603.mem_p.1 hu).2)

end CriticalFK.P934

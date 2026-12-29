import CriticalFK.P97Moment
import CriticalFK.P97Indep
import CriticalFK.P97Zoom
import CriticalFK.P95Average

/-!
# P97: the scaled local field, its independence of the coarse averages and its moments
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03F1
open LQGMetric (circleAvg affineComp testAffinePull TestOn)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P97
open P95 (fold star_top)

theorem ker_add {U : Window} {K : ℂ → ℂ → ℝ} (hK : Ker U K) {a : ℂ → ℝ} (ha : Continuous a)
    (c : ℝ) : Ker U fun z w => K z w + a z + a w + c := by
  refine ⟨fun z w => by rw [hK.symm z w]; ring, fun φ ψ => ?_⟩
  have h1 := hK.int φ ψ
  have h2 := (integrable_mul_cont φ ha).mul_prod (integrable_test ψ)
  have h3 := (integrable_test φ).mul_prod (integrable_mul_cont ψ ha)
  have h4 := ((integrable_test φ).mul_prod (integrable_test ψ)).const_mul c
  refine (((h1.add h2).add h3).add h4).congr (Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply]; ring

theorem continuous_posLog_norm : Continuous fun z : ℂ => Real.posLog ‖z‖ :=
  Real.continuous_posLog.comp continuous_norm

theorem pinKer_circ_eq : pinKer kerC circ = fun z w : ℂ =>
    kerC z w + Real.posLog ‖z‖ + Real.posLog ‖w‖ + 0 := by
  funext z w; rw [pinKer_circ]; ring

/-- The kernel of the even part of the normalized plane field. -/
def evenKer (z w : ℂ) : ℝ := pinKer kerC circ z w + pinKer kerC circ z (star w)

theorem ker_evenKer : Ker hWin evenKer := by
  have e : evenKer = fun z w : ℂ =>
      kerH z w + 2 * Real.posLog ‖z‖ + 2 * Real.posLog ‖w‖ + 0 := by
    funext z w
    simp only [evenKer, pinKer_circ_eq, kerH_eq, norm_star]
    ring
  rw [e]
  exact ker_add (ker_kerH hWin) (continuous_const.mul continuous_posLog_norm) 0

theorem gauss_plane : IsGauss ⊤ (pinKer kerC circ) S01.wholePlaneLaw (id : PlaneField → _) :=
  (gauss_circ_iff measurable_id).2 P40.wholePlaneLaw_normalized

theorem free_plane : IsFree ⊤ kerC S01.wholePlaneLaw (id : PlaneField → _) :=
  (free_plane_iff measurable_id).2 P40.wholePlaneLaw_normalized.1

theorem gauss_even : IsGauss hWin evenKer S01.wholePlaneLaw fun h => evenFld hWin h := by
  refine gauss_plane.even star_top le_top ?_ fun z w => ?_
  · rw [pinKer_circ_eq]; exact ker_add (ker_kerC ⊤) continuous_posLog_norm 0
  · simp only [pinKer_circ_eq, kerC, norm_star_sub, norm_star]

theorem free_even : IsFree hWin kerH S01.wholePlaneLaw fun h => evenFld hWin h :=
  free_even_aux free_plane

theorem measurable_even : Measurable (evenFld hWin : PlaneField → HField) :=
  measurable_evenFld star_top le_top

/-! ## The reference disk -/

/-- The center of the reference disk. -/
def mid : ℂ := ⟨0, 1 / 2⟩

theorem refDisk_le : ballW mid (1 / 2) ≤ hWin := by
  intro z hz
  have h1 : ‖z - mid‖ < 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hz
  have h2 := (abs_le.1 ((Complex.abs_im_le_norm (z - mid)).trans h1.le)).1
  have h3 := lt_of_le_of_lt (Complex.abs_im_le_norm (z - mid)) h1
  rw [abs_lt] at h3
  show 0 < z.im
  have : (z - mid).im = z.im - 1 / 2 := by simp [mid]
  linarith [h3.1]

theorem refDisk_unit {z : ℂ} (hz : z ∈ points (ballW mid (1 / 2))) : ‖z‖ < 1 := by
  have h1 : ‖z - mid‖ < 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hz
  have h2 : ‖mid‖ ≤ 1 / 2 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp [mid, abs_of_pos]
  calc ‖z‖ = ‖(z - mid) + mid‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < 1 := by linarith

/-- The zoomed even field in the reference disk. -/
def loc (s x : ℝ) (h : PlaneField) : Fld (ballW mid (1 / 2)) :=
  restrictField (ballW mid (1 / 2)) (evenFld hWin (zoom s x h))

theorem measurable_loc {s : ℝ} (hs : 0 < s) (x : ℝ) : Measurable (loc s x) :=
  (Lib.N2_3R.measurable_restrictField refDisk_le).comp (measurable_even.comp (measurable_zoom hs x))

/-- The pairings of the local field are pairings of the centered field inside the circle. -/
theorem exists_inner {s : ℝ} (hs : 0 < s) (x : ℝ) (φ : Test (ballW mid (1 / 2))) :
    ∃ ξ : TestOn (ballW (x : ℂ) s), ∀ h : PlaneField, loc s x h φ =
      (s ^ 2)⁻¹ * LQGMetric.restrictTo (ballW (x : ℂ) s)
        (LQGMetric.addConst h (-circleAvg h s (x : ℂ))) ξ := by
  set E := evenTest (⊤ : Window) (asTest hWin φ) with hE
  set T := testAffinePull s (x : ℂ) E with hT
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hE0 : ∀ w, E w = (√2)⁻¹ * (φ w + φ (star w)) := fun w => by
    show (√2)⁻¹ * (asTest ⊤ (asTest hWin φ) w + asTest ⊤ (fun z => asTest hWin φ (star z)) w) = _
    rw [asTest_apply le_top, exists_flip star_top le_top, asTest_apply refDisk_le,
      asTest_apply refDisk_le]
  set k := tsupport (φ : ℂ → ℝ) ∪ star '' tsupport (φ : ℂ → ℝ) with hk
  have hkc : IsCompact k := φ.hasCompactSupport.isCompact.union
    (φ.hasCompactSupport.isCompact.image continuous_star)
  have hk1 : ∀ w ∈ k, ‖w‖ < 1 := by
    rintro w (hw | ⟨v, hv, rfl⟩)
    · exact refDisk_unit (φ.tsupport_subset hw)
    · rw [norm_star]; exact refDisk_unit (φ.tsupport_subset hv)
  have hsup : tsupport (T : ℂ → ℝ) ⊆ (ballW (x : ℂ) s : Set ℂ) := by
    refine (closure_minimal (fun w hw => ?_)
      (hkc.image (continuous_aff s x)).isClosed).trans (?_ : aff s x '' k ⊆ _)
    · refine ⟨(w - x) / s, ?_, aff_inv hs x w⟩
      by_contra hn
      refine hw ?_
      rw [hT, LQGMetric.testAffinePull_apply _ _ hs.ne', hE0]
      rw [hk, mem_union, not_or] at hn
      have h1 := image_eq_zero_of_notMem_tsupport hn.1
      have h2 : φ (star ((w - x) / s)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hn.2 ⟨_, h, star_star _⟩
      rw [h1, h2]; simp
    · rintro _ ⟨v, hv, rfl⟩
      show aff s x v ∈ Metric.ball (x : ℂ) s
      rw [Metric.mem_ball, dist_eq_norm, aff, add_sub_cancel_right, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs]
      have := hk1 v hv
      nlinarith
  let ξ : TestOn (ballW (x : ℂ) s) := ⟨T, T.contDiff, T.hasCompactSupport, hsup⟩
  refine ⟨ξ, fun h => ?_⟩
  have hξ : LQGMetric.GM.testIncl (ballW (x : ℂ) s) ⊤ ξ = T := by
    refine DFunLike.ext _ _ fun w => ?_
    exact congrFun (LQGMetric.CircleAvgIndep.coe_testIncl_top _ ξ) w
  have e1 : LQGMetric.restrictTo (ballW (x : ℂ) s)
      (LQGMetric.addConst h (-circleAvg h s (x : ℂ))) ξ =
      h T + (∫ y, T y) * (-circleAvg h s (x : ℂ)) := by
    rw [← hξ]
    exact LQGMetric.GFFInv.addConst_apply _ _ _
  rw [e1, hT, LQGMetric.GFFInv.integral_testAffinePull _ hs, loc, restrict_eval refDisk_le,
    evenFld_eval star_top le_top]
  show LQGMetric.addConst (affineComp s (x : ℂ) h) (-circleAvg h s (x : ℂ)) E = _
  rw [LQGMetric.GFFInv.addConst_apply, LQGMetric.GFFInv.affineComp_apply]
  field_simp

/-- **The local field is independent of the pinned averages at all coarser scales, jointly.** -/
theorem indep_path (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    IndepFun (fun h (i : Fin (m + 1)) => S04.semicircleAverage (fold h) (i : ℕ) x)
      (loc (Real.exp (-(m : ℝ))) x) S01.wholePlaneLaw := by
  set s := Real.exp (-(m : ℝ)) with hsd
  have hs : 0 < s := Real.exp_pos _
  have hs1 : s ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  let w : Option (Fin (m + 1)) → ℂ := fun o => o.elim 0 fun _ => (x : ℂ)
  let r : Option (Fin (m + 1)) → ℝ := fun o => o.elim 4 fun i => Real.exp (-((i : ℕ) : ℝ))
  have H := indep_circles (h := (id : PlaneField → PlaneField)) P40.wholePlaneLaw_normalized.1
    (z := (x : ℂ)) hs w r
    (by rintro (_ | i); exacts [by norm_num [r], Real.exp_pos _])
    (by
      rintro (_ | i)
      · refine Metric.closedBall_subset_closedBall' ?_
        simp only [w, r, Option.elim, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        linarith
      · refine Metric.closedBall_subset_closedBall (Real.exp_le_exp.2 ?_)
        have : ((i : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 i.2
        linarith)
    (ballW (x : ℂ) s) Metric.ball_subset_closedBall
  choose ξ hξ using exists_inner hs x
  have H1 := H.comp (φ := fun (v : Option (Fin (m + 1)) → ℝ) (i : Fin (m + 1)) =>
      √2 * (v none - v (some i)))
    (ψ := fun (F : TestOn (ballW (x : ℂ) s) → ℝ) (φ : Test (ballW mid (1 / 2))) =>
      (s ^ 2)⁻¹ * F (ξ φ))
    (measurable_pi_iff.2 fun i =>
      ((measurable_pi_apply none).sub (measurable_pi_apply (some i))).const_mul _)
    (measurable_pi_iff.2 fun φ => (measurable_pi_apply (ξ φ)).const_mul _)
  have H2 : IndepFun
      (fun h (i : Fin (m + 1)) => S04.semicircleAverage (fold h) (i : ℕ) x)
      (fun h (φ : Test (ballW mid (1 / 2))) => loc s x h φ) S01.wholePlaneLaw := by
    refine H1.congr ?_ (Eventually.of_forall fun h => funext fun φ => (hξ φ h).symm)
    filter_upwards [P40.ae_planeCircleGood] with h hh
    funext i
    rw [P95.average_fold hh]
    simp only [Function.comp, w, r, Option.elim, id]
    ring
  rw [IndepFun_iff_Indep] at H2 ⊢
  have e : MeasurableSpace.comap (loc s x) inferInstance = MeasurableSpace.comap
      (fun h (φ : Test (ballW mid (1 / 2))) => loc s x h φ) MeasurableSpace.pi := by
    show MeasurableSpace.comap _ (MeasurableSpace.comap _ MeasurableSpace.pi) = _
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [e]
  exact H2

/-- The mass of the reference disk in the local field. -/
def locMass (γ s x : ℝ) (h : PlaneField) : ℝ≥0∞ :=
  S01.normalizedChaos γ (loc s x h) (Metric.closedBall mid (49 / 100))

theorem measurable_locMass (γ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) : Measurable (locMass γ s x) :=
  ((Measure.measurable_coe measurableSet_closedBall).comp
    (P53.measurable_normalizedChaos γ _)).comp (measurable_loc hs x)

theorem good_even {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∀ᵐ h ∂S01.wholePlaneLaw, Sk03.AreaGood γ (evenFld hWin h) :=
  ae_of_ae_map measurable_even.aemeasurable (S03A9A.area_good hγ (S03S2.loc_free .half free_even))

theorem good_zoom {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∀ᵐ h ∂S01.wholePlaneLaw, Sk03.AreaGood γ (evenFld hWin (zoom s x h)) := by
  refine ae_of_ae_map (measurable_zoom hs x).aemeasurable (p := fun k =>
    Sk03.AreaGood γ (evenFld hWin k)) ?_
  rw [zoom_law hs]
  exact good_even hγ

theorem locMass_eq {γ s x : ℝ} {h : PlaneField}
    (H : Sk03.AreaGood γ (evenFld hWin (zoom s x h))) :
    locMass γ s x h =
      S01.normalizedChaos γ (evenFld hWin (zoom s x h)) (Metric.closedBall mid (49 / 100)) := by
  have hin : Metric.closedBall mid (49 / 100) ⊆ points (ballW mid (1 / 2)) :=
    Metric.closedBall_subset_ball (by norm_num)
  simp only [locMass, loc, S01.normalizedChaos, Measure.smul_apply,
    (S03A4.area_restrict refDisk_le H.lim).2]
  rw [Measure.restrict_apply measurableSet_closedBall, inter_eq_left.2 hin]

/-- **One moment bound for all scales, centers and couplings.** -/
theorem loc_moment (h42 : S04.L4_2_subcritical) :
    ∃ p γ₀ : ℝ, p ∈ Ioo (1 / 2 : ℝ) 1 ∧ S04.Subcritical γ₀ ∧
      ∀ p' ∈ Ioo 0 p, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2, ∀ s x : ℝ, 0 < s →
        ∫⁻ h, locMass γ s x h ^ p' ∂S01.wholePlaneLaw ≤ C := by
  obtain ⟨p, γ₀, hp, hγ₀, H⟩ := ball_moment h42 (z := mid) (r := 49 / 100) (R := 1 / 2)
    (by norm_num) (by norm_num) refDisk_le
  refine ⟨p, γ₀, hp, hγ₀, fun p' hp' => ?_⟩
  obtain ⟨C, hC, hb⟩ := H ker_evenKer measurable_even gauss_even free_even p' hp'
  refine ⟨C, hC, fun γ hγ s x hs => ?_⟩
  have hγ0 : γ ∈ Ioo (0 : ℝ) 2 := ⟨((Real.sqrt_nonneg _).trans_lt hγ₀.1).trans hγ.1, hγ.2⟩
  have hm : Measurable fun k : PlaneField =>
      (S01.normalizedChaos γ (evenFld hWin k) (Metric.closedBall mid (49 / 100))) ^ p' :=
    (((Measure.measurable_coe measurableSet_closedBall).comp
      (P53.measurable_normalizedChaos γ _)).comp measurable_even).pow_const p'
  calc ∫⁻ h, locMass γ s x h ^ p' ∂S01.wholePlaneLaw
      = ∫⁻ h, (S01.normalizedChaos γ (evenFld hWin (zoom s x h))
          (Metric.closedBall mid (49 / 100))) ^ p' ∂S01.wholePlaneLaw :=
        lintegral_congr_ae ((good_zoom hγ0 hs x).mono fun h hh => by
          simp only [locMass_eq hh])
    _ = ∫⁻ k, (S01.normalizedChaos γ (evenFld hWin k)
          (Metric.closedBall mid (49 / 100))) ^ p' ∂S01.wholePlaneLaw := by
        conv_rhs => rw [← zoom_law hs x]
        rw [lintegral_map hm (measurable_zoom hs x)]
    _ ≤ C := hb γ hγ

end CriticalFK.P97

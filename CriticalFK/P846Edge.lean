import CriticalFK.P846Tools
import CriticalFK.P604Trans

/-! P846, the area near the circle: from the half-plane to the disk, rotations, and from the free field to its lateral part. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P846
open MoT MoT.S03F1 MoT.S03A5 MoT.Sk03 CriticalFK.S49 CriticalFK.P603 CriticalFK.P604

/-- The part of the disk near the point `c` of the circle. -/
def nb (c : ℂ) (r : ℝ) : Set ℂ := {u | 0 < ‖u‖ ∧ ‖u‖ < 1 ∧ ‖u - c‖ < r}

theorem measurableSet_nb (c : ℂ) (r : ℝ) : MeasurableSet (nb c r) :=
  (measurableSet_lt measurable_const measurable_norm).inter ((measurableSet_lt measurable_norm measurable_const).inter
    (measurableSet_lt (measurable_id.sub_const c).norm measurable_const))

theorem nb_sub (c : ℂ) (r : ℝ) : nb c r ⊆ points pWin := fun _ hu => mem_p.2 ⟨hu.1, hu.2.1⟩

/-! ## The chart -/

theorem one_add {u : ℂ} {r : ℝ} (hr : r ≤ 1 / 8) (h : ‖u - 1‖ < r) : 1 ≤ ‖1 + u‖ := by
  have h1 : ‖(2 : ℂ)‖ ≤ ‖1 + u‖ + ‖u - 1‖ := by
    calc ‖(2 : ℂ)‖ = ‖(1 + u) - (u - 1)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  rw [show ‖(2 : ℂ)‖ = 2 by simp] at h1
  linarith

theorem fi_low {u : ℂ} {r θ : ℝ} (hr : r ≤ 1 / 8) (hθ : r ≤ θ) (hu : u ∈ nb 1 r) : fi u ∈ P604.low θ := by
  have h1 := one_add hr hu.2.2
  have h2 : ‖fi u‖ ≤ ‖u - 1‖ := by
    have e : ‖fi u‖ = ‖u - 1‖ / ‖1 + u‖ := by
      unfold fi
      rw [rootH_eq, den_I, norm_div, norm_mul, norm_ww, norm_mul, norm_neg, Complex.norm_I, norm_sub_rev]; ring
    rw [e]; exact div_le_self (norm_nonneg _) h1
  exact ⟨by linarith [hu.2.2], by linarith [hu.2.2, (le_abs_self _).trans (Complex.abs_im_le_norm (fi u))]⟩

theorem chart_le {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {Y : HField} (H : AreaGood γ Y) {r θ : ℝ} (hr : r ≤ 1 / 8) (hθ : r ≤ θ) :
    LimA γ (comp pWin fi Y) ∧ nC γ (comp pWin fi Y) (nb 1 r) ≤ ex 4 * nC γ Y (P604.low θ) := by
  obtain ⟨h1, h2⟩ := S03A4.area_chart hγ H (conf_rootH Iim)
  have c : ContinuousOn (fun u => -ci γ u) (points pWin) := ((cont_ci γ).mono subset_union_left).neg
  rw [slab_comp γ Y]
  refine ⟨(lim_add h1.lim c).1, ?_⟩
  obtain ⟨hQ, hgQ⟩ := gQ_le hγ
  refine (nC_add_le hγ.1.le h1.lim c (measurableSet_nb 1 r) (a := Q γ) fun u hu _ => ?_).trans (mul_le_mul' (ex_mono hgQ) (mul_le_mul_right ?_ _))
  · have h3 := one_add hr hu.2.2
    have h4 : ‖1 + u‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]; linarith [hu.2.1]
    have h5 : (1 / 2 : ℝ) ≤ 2 / ‖1 + u‖ ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have h6 : -1 ≤ Real.log (2 / ‖1 + u‖ ^ 2) := by
      have h7 := Real.log_le_log (by norm_num) h5
      have h8 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
      linarith [Real.log_two_lt_d9]
    unfold ci
    nlinarith
  · refine (h2 _ (nb_sub 1 r) (measurableSet_nb 1 r)).trans_le (measure_mono ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact fi_low hr hθ hu

theorem pw_ge {u : ℂ} : -1 ≤ pw Complex.I u := by
  have h1 : 1 ≤ max ‖den Complex.I u‖ (‖Complex.I‖ ^ 2 * ‖1 - u‖) := by
    by_contra hc
    obtain ⟨a, b⟩ := max_lt_iff.1 (not_le.1 hc)
    rw [den_I, norm_mul, norm_neg, Complex.norm_I, one_mul] at a
    rw [Complex.norm_I, one_pow, one_mul] at b
    have h2 : ‖(2 : ℂ)‖ ≤ ‖1 + u‖ + ‖1 - u‖ := by
      calc ‖(2 : ℂ)‖ = ‖(1 + u) + (1 - u)‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    rw [show ‖(2 : ℂ)‖ = 2 by simp] at h2
    linarith
  unfold pw
  have h2 := Real.log_nonneg h1
  have h3 : Real.log (‖Complex.I‖ ^ 2 * (2 * Complex.I.im)) = Real.log 2 := by simp
  rw [h3]
  linarith [Real.log_two_lt_d9]

/-! ## The free field of the disk -/

/-- A Borel property of all good fields holds for almost every free field. -/
theorem free_ae {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {P : PField → Prop} (mP : MeasurableSet {k | P k}) (h : ∀ k, AreaGood γ k → P k) :
    ∀ᵐ k ∂freeP, P k := by
  refine (ae_map_iff measurable_glue.aemeasurable mP).2 ((Measure.ae_prod_iff_ae_ae (measurable_glue mP)).2 (Eventually.of_forall fun b => ?_))
  have m1 : MeasurableSet {G : PField | P (glue (b, G))} := (measurable_glue.comp measurable_prodMk_left) mP
  rw [← latG_law]
  refine (ae_map_iff measurable_latG.aemeasurable m1).2 ?_
  filter_upwards [latG_good hγ] with p hp
  exact h _ (S03A2M.area_add hγ hp (cont_radF b)).1

theorem edge_free {γ q r θ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hq : 0 < q) (hq1 : q ≤ 1) (hr : r ≤ 1 / 8) (hθ : r ≤ θ)
    (hM : ∫⁻ Y, nC γ Y (P604.low θ) ^ q ∂S24N8A.fr ≤ 1) : ∫⁻ h, nC γ h (nb 1 r) ^ q ∂freeP ≤ ex 8 := by
  have mS := measurableSet_nb 1 r
  have mZ := measurable_nC γ pWin mS
  have hg : ∀ᵐ Y ∂S24N8A.fr, AreaGood γ Y := P98.free_area_good hγ
  have hl : ∀ᵐ h ∂freeP, LimA γ h := free_ae hγ (measurableSet_lim γ pWin) fun _ h => h.lim
  set v : ℂ → ℝ := fun z => γ * q * pw Complex.I z with hv
  have cv : ContinuousOn v (points pWin) := (continuous_pw Iim).continuousOn.const_mul _
  have hfin : ∀ᵐ Y ∂S24N8A.fr, nC γ Y (P604.low θ) < ⊤ := by
    have h1 := ae_lt_top ((measurable_nC γ hWin (measurableSet_low θ)).pow_const q) (hM.trans_lt ENNReal.one_lt_top).ne
    filter_upwards [h1] with Y hY
    by_contra hc
    rw [not_lt_top_iff.1 hc, ENNReal.top_rpow_of_pos hq] at hY
    exact lt_irrefl _ hY
  have hZfin : ∀ᵐ h ∂freeP, nC γ h (nb 1 r) ≠ ⊤ := by
    obtain ⟨u, hu⟩ := exchange_ae (P := fun k => nC γ k (nb 1 r) < ⊤) (measurableSet_lt mZ measurable_const) (by
      filter_upwards [hg, hfin] with Y h1 h2 u
      obtain ⟨h3, h4⟩ := chart_le hγ h1 hr hθ
      rw [nC_shift h3]
      exact ENNReal.mul_lt_top (ex_ne_top _).lt_top (h4.trans_lt (ENNReal.mul_lt_top (ex_ne_top _).lt_top h2)))
    filter_upwards [hu, hl] with h h1 h2 h3
    rw [nC_shift h2, h3, ENNReal.mul_top (ex_ne_zero _)] at h1
    exact lt_irrefl _ h1
  obtain ⟨M, hM'⟩ : ∃ M, ∀ z ∈ nb 1 r, v z ≤ M := by
    obtain ⟨M, h⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image (f := v) ((continuous_pw Iim).const_mul _).continuousOn
    exact ⟨M, fun z hz => h ⟨z, mem_closedBall_zero_iff.2 hz.2.1.le, rfl⟩⟩
  have ht := transfer (κ := γ) (q := q) (Z := fun k : PField => nC γ k (nb 1 r)) hγ.1 hq mZ
    (by filter_upwards [hg] with Y h1 u using nC_shift (chart_le hγ h1 hr hθ).1 u _)
    (by filter_upwards [hl] with h h1 u using nC_shift (lim_add h1 cv).1 u _)
    (by
      filter_upwards [hl, hZfin] with h h1 h2
      exact ((nC_add_le hγ.1.le h1 cv mS fun z hz _ => hM' z hz).trans_lt (ENNReal.mul_lt_top (ex_ne_top _).lt_top h2.lt_top)).ne)
  have e4 : ∀ {x y : ℝ≥0∞}, x ≤ ex 4 * y → x ^ q ≤ ex 4 * y ^ q := fun {x y} h => by
    refine (ENNReal.rpow_le_rpow h hq.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ex_rpow]
    exact mul_le_mul_left (ex_mono (by linarith)) _
  calc _ ≤ ∫⁻ h, ex 4 * nC γ (h + regular pWin v) (nb 1 r) ^ q ∂freeP := by
        refine lintegral_mono_ae (hl.mono fun h h1 => e4 ?_)
        refine (nC_le_add hγ.1.le h1 cv mS (a := 2) fun z _ _ => ?_).trans (mul_le_mul_left (ex_mono (by linarith [hγ.2])) _)
        have h2 : 0 ≤ γ * q := mul_nonneg hγ.1.le hq.le
        have h3 : γ * q ≤ 2 := by nlinarith [hγ.1, hγ.2]
        show -2 ≤ γ * q * pw Complex.I z
        nlinarith [pw_ge (u := z)]
    _ = ex 4 * ∫⁻ h, nC γ (h + regular pWin v) (nb 1 r) ^ q ∂freeP := lintegral_const_mul' _ _ (ex_ne_top _)
    _ ≤ ex 4 * ∫⁻ Y, nC γ (comp pWin fi Y) (nb 1 r) ^ q ∂S24N8A.fr := mul_le_mul_right ht _
    _ ≤ ex 4 * ∫⁻ Y, ex 4 * nC γ Y (P604.low θ) ^ q ∂S24N8A.fr :=
        mul_le_mul_right (lintegral_mono_ae (hg.mono fun Y h1 => e4 (chart_le hγ h1 hr hθ).2)) _
    _ = ex 4 * (ex 4 * ∫⁻ Y, nC γ Y (P604.low θ) ^ q ∂S24N8A.fr) := by rw [lintegral_const_mul' _ _ (ex_ne_top _)]
    _ ≤ ex 4 * (ex 4 * 1) := by gcongr
    _ = ex 8 := by rw [mul_one, ← ex_add]; norm_num

theorem rot_edge {γ q r : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {c : ℂ} (hc : ‖c‖ = 1) :
    ∫⁻ h, nC γ h (nb c r) ^ q ∂freeP = ∫⁻ h, nC γ h (nb 1 r) ^ q ∂freeP := by
  have m1 := measurable_nC γ pWin (measurableSet_nb 1 r)
  have mc : Measurable (comp pWin (fun u => c * u) : PField → PField) := measurable_comp (conf_rot hc)
  rw [← (mp_rot hc).lintegral_comp (m1.pow_const q)]
  have h : ∀ᵐ h ∂freeP, nC γ h (nb c r) = nC γ (comp pWin (fun u => c * u) h) (nb 1 r) := by
    refine free_ae hγ (measurableSet_eq_fun (measurable_nC γ pWin (measurableSet_nb c r)) (m1.comp mc)) fun k hk => ?_
    have e : chg γ pWin (fun u => c * u) k = comp pWin (fun u => c * u) k := by
      rw [S03S2.chg_eq γ (conf_rot hc), S03S2.reg_congr (g := fun _ => (0 : ℝ)) fun z _ => ?_]
      · have : regular pWin (fun _ => (0 : ℝ)) = 0 := S03S2.fext fun φ => by
          rw [S03S2.reg_apply (S03S2.loc_cont continuousOn_const)]; simp
        rw [this, add_zero]
      · have hd : deriv (fun u : ℂ => c * u) z = c := by simp
        show Q γ * Real.log ‖deriv (fun u : ℂ => c * u) z‖ = 0
        rw [hd, hc, Real.log_one, mul_zero]
    rw [← e]
    have h2 := (S03A4.area_chart hγ hk (conf_rot hc)).2 _ (nb_sub 1 r) (measurableSet_nb 1 r)
    have h3 : (fun u => c * u) '' nb 1 r = nb c r := by
      have h0 : c ≠ 0 := norm_pos_iff.1 (by rw [hc]; exact one_pos)
      ext w
      constructor
      · rintro ⟨u, ⟨a, b, d⟩, rfl⟩
        refine ⟨by simpa [hc] using a, by simpa [hc] using b, ?_⟩
        rwa [show c * u - c = c * (u - 1) by ring, norm_mul, hc, one_mul]
      · rintro ⟨a, b, d⟩
        have e1 : c * (c⁻¹ * w) = w := by rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
        have e2 : ‖c⁻¹ * w‖ = ‖w‖ := by rw [norm_mul, norm_inv, hc, inv_one, one_mul]
        refine ⟨c⁻¹ * w, ⟨by rw [e2]; exact a, by rw [e2]; exact b, ?_⟩, e1⟩
        have e3 : ‖c * (c⁻¹ * w - 1)‖ = ‖w - c‖ := by rw [mul_sub, e1, mul_one]
        rwa [← e3, norm_mul, hc, one_mul] at d
    rw [h3] at h2
    exact congrArg (fun x => (ENNReal.ofReal (2 * (2 - γ)))⁻¹ * x) h2.symm
  exact lintegral_congr_ae (h.mono fun k hk => by simp only; rw [hk])

/-! ## From the free field to its lateral part -/

def tame (K : ℝ) : Set MoT.HalfPath := {b | ∀ t ∈ Icc (0 : ℝ≥0) 1, |b t| ≤ K}

theorem measurableSet_tame (K : ℝ) : MeasurableSet (tame K) := by
  have : tame K = ⋂ t ∈ Icc (0 : ℝ≥0) 1, {b : MoT.HalfPath | |b t| ≤ K} := by ext b; simp [tame]
  rw [this]
  exact (isClosed_biInter fun t _ => isClosed_le (continuous_eval_const t).abs continuous_const).measurableSet

theorem exists_tame : ∃ K : ℕ, MoT.wiener (tame K) ≠ 0 := by
  by_contra hc
  push Not at hc
  have h1 : (⋃ K : ℕ, tame K) = univ := eq_univ_of_forall fun b => by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).bddAbove_image (f := fun t => |b t|) b.continuous.abs.continuousOn
    obtain ⟨K, hK⟩ := exists_nat_ge M
    exact mem_iUnion.2 ⟨K, fun t ht => (hM ⟨t, ht, rfl⟩).trans hK⟩
  have h2 := measure_iUnion_null hc
  rw [h1, measure_univ] at h2
  exact one_ne_zero h2

theorem lat_le_free : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ A : Set ℂ, MeasurableSet A →
    (∀ u ∈ A, u ∈ points pWin → Real.exp (-1) ≤ ‖u‖) → ∫⁻ G, nC γ G A ^ q ∂halfLat ≤ C * ∫⁻ h, nC γ h A ^ q ∂freeP := by
  obtain ⟨K, hK⟩ := exists_tame
  have hKt : MoT.wiener (tame K) ≠ ⊤ := measure_ne_top _ _
  refine ⟨(MoT.wiener (tame K))⁻¹ * ex (2 * K), ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hK)) (ex_ne_top _).lt_top,
    fun γ hγ q hq hq1 A hA hA1 => ?_⟩
  have mF : Measurable fun h : PField => nC γ h A ^ q := (measurable_nC γ pWin hA).pow_const q
  set I := ∫⁻ G, nC γ G A ^ q ∂halfLat with hI
  have e : ∫⁻ h, nC γ h A ^ q ∂freeP = ∫⁻ b, ∫⁻ G, nC γ (glue (b, G)) A ^ q ∂halfLat ∂MoT.wiener := by
    unfold freeP
    rw [lintegral_map mF measurable_glue]
    exact lintegral_prod (fun p => nC γ (glue p) A ^ q) (mF.comp measurable_glue).aemeasurable
  have h1 : ∀ b ∈ tame K, I ≤ ex (2 * K) * ∫⁻ G, nC γ (glue (b, G)) A ^ q ∂halfLat := fun b hb => by
    rw [← lintegral_const_mul' _ _ (ex_ne_top _)]
    refine lintegral_mono_ae ((lat_lim hγ).mono fun G hG => ?_)
    have h2 : nC γ G A ≤ ex (γ * K) * nC γ (glue (b, G)) A := by
      refine nC_le_add hγ.1.le hG (cont_radF b) hA fun u hu hup => ?_
      have h3 := mem_p.1 hup
      have h4 : -1 ≤ Real.log ‖u‖ := by
        have := Real.log_le_log (Real.exp_pos _) (hA1 u hu hup)
        rwa [Real.log_exp] at this
      refine (abs_le.1 (hb _ ⟨bot_le, ?_⟩)).1
      rw [Real.toNNReal_le_one]; linarith
    refine (ENNReal.rpow_le_rpow h2 hq.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ex_rpow]
    refine mul_le_mul_left (ex_mono ?_) _
    have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
    have h5 : γ * K * q ≤ γ * K := mul_le_of_le_one_right (mul_nonneg hγ.1.le hK0) hq1
    exact h5.trans (mul_le_mul_of_nonneg_right hγ.2.le hK0)
  have h2 : MoT.wiener (tame K) * I ≤ ex (2 * K) * ∫⁻ h, nC γ h A ^ q ∂freeP := by
    rw [e, ← lintegral_const_mul' _ _ (ex_ne_top _), mul_comm, ← setLIntegral_const]
    exact (setLIntegral_mono' (measurableSet_tame K) h1).trans (setLIntegral_le_lintegral _ _)
  calc I = (MoT.wiener (tame K))⁻¹ * (MoT.wiener (tame K) * I) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hK hKt, one_mul]
    _ ≤ (MoT.wiener (tame K))⁻¹ * (ex (2 * K) * ∫⁻ h, nC γ h A ^ q ∂freeP) := mul_le_mul_right h2 _
    _ = _ := (mul_assoc _ _ _).symm

end CriticalFK.P846

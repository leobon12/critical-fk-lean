import CriticalFK.P618Far
import CriticalFK.P618Super

/-! P618: expected numbers of cells around 0, of large cells around 0, and the crossing identity, in every domain. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P618
open S10 P38

theorem meas_next (h : S43.U6_1a) {U : Window} (hU : Good U) (c : ℝ) : Measurable fun k => cell0 U (rootLayer U c k) :=
  (measurable_cell0.comp (measurable_const.prodMk measurable_id)).comp (measurable_root h hU.1 c)

/-- The law of the drop in the unit disk. -/
def tau : Measure ℝ := (gffLaw unitWin fun _ => 0).map fun k => drop unitWin (rootLayer unitWin 0 k)

theorem tau_exit (h : S43.U6_1a) : ExitLaw tau := exit_root h (good_round one_pos).1 (good_round one_pos).2 0

theorem drop_law (h : S43.U6_1a) {U : Window} (hU : Good U) (c : ℝ) :
    (gffLaw U fun _ => c).map (fun k => drop U (rootLayer U c k)) = tau := (exit_root h hU.1 hU.2 c).unique (tau_exit h)

theorem nxt_lcr (h : S43.U6_1a) {U : Window} (hU : Good U) (c : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    nxt (fun V => f (lcr V)) U c = ∫⁻ x, f (lcr U - x) ∂tau := by
  have hd : Measurable fun k => drop U (rootLayer U c k) := (measurable_drop_right U).comp (measurable_root h hU.1 c)
  rw [← drop_law h hU c, lintegral_map (by fun_prop) hd]
  refine lintegral_congr fun k => ?_
  unfold drop
  rw [sub_sub_cancel]

theorem drop_nonneg (h : S43.U6_1a) {U : Window} (hU : Good U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U fun _ => c, 0 ≤ drop U (rootLayer U c k) := by
  have := (tau_exit h).nonneg
  rw [← drop_law h hU c] at this
  exact ae_of_ae_map ((measurable_drop_right U).comp (measurable_root h hU.1 c)).aemeasurable this

/-- The exponential moment of the drop on the event that the next cell is large. -/
theorem bad_moment (h : S43.U6_1a) : ∃ K : ℝ, 1 ≤ K ∧ ∀ U, Good U → ∀ c,
    ∫⁻ k, (if Far (K * Real.exp (lcr U)) (cell0 U (rootLayer U c k)) then ENNReal.ofReal (Real.exp (bb * drop U (rootLayer U c k))) else 0)
      ∂gffLaw U (fun _ => c) ≤ 2⁻¹ := by
  set Φ : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (Real.exp (bb * x)) ^ 2 ∂tau with hΦ
  have hΦf : Φ ≠ ⊤ := by
    have h1 := ((tau_exit h).int_exp (b := 1 / 32) le_rfl).2
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)] at h1
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) h1)
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2; unfold bb; simp only [id]; push_cast; ring
  set M : ℝ≥0∞ := 4 * Φ + 1 with hM
  have hM0 : M ≠ 0 := by rw [hM]; simp
  have hMt : M ≠ ⊤ := by rw [hM]; exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hΦf, by simp⟩
  have h4 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  obtain ⟨K, hK, hKs⟩ := far_small h (ε := M⁻¹ * 4⁻¹) (by
    refine pos_iff_ne_zero.2 (mul_ne_zero (ENNReal.inv_ne_zero.2 hMt) (by simp)))
  refine ⟨K, hK, fun U hU c => ?_⟩
  have hd : Measurable fun k => drop U (rootLayer U c k) := (measurable_drop_right U).comp (measurable_root h hU.1 c)
  have hE : MeasurableSet {k | Far (K * Real.exp (lcr U)) (cell0 U (rootLayer U c k))} := (meas_next h hU c) (measurableSet_far _)
  calc _ ≤ ∫⁻ k, ({k | Far (K * Real.exp (lcr U)) (cell0 U (rootLayer U c k))}.indicator (fun _ => M) k +
          M⁻¹ * ENNReal.ofReal (Real.exp (bb * drop U (rootLayer U c k))) ^ 2) ∂gffLaw U (fun _ => c) := by
        refine lintegral_mono fun k => ?_
        by_cases hk : Far (K * Real.exp (lcr U)) (cell0 U (rootLayer U c k))
        · rw [if_pos hk, indicator_of_mem (show k ∈ {k | Far (K * Real.exp (lcr U)) (cell0 U (rootLayer U c k))} from hk)]
          exact (le_min_add_sq hM0 hMt).trans (add_le_add (min_le_right _ _) le_rfl)
        · simp only [if_neg hk]; exact bot_le
    _ = M * (gffLaw U fun _ => c) {k | Far (K * Real.exp (lcr U)) (cell0 U (rootLayer U c k))} + M⁻¹ * Φ := by
        rw [lintegral_add_left (measurable_const.indicator hE), lintegral_indicator_const hE,
          lintegral_const_mul _ (by fun_prop), hΦ, ← drop_law h hU c, lintegral_map (by fun_prop) hd]
    _ ≤ M * (M⁻¹ * 4⁻¹) + 4⁻¹ := by
        gcongr
        · exact hKs U hU c
        · rw [mul_comm, ← ENNReal.div_eq_inv_mul, mul_comm, ← ENNReal.div_eq_inv_mul] at *
          rw [ENNReal.div_le_iff hM0 hMt, hM, mul_add, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
          exact le_self_add
    _ = 2⁻¹ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hM0 hMt, one_mul, h4]

/-- Weight of a cell. -/
def G0 (V : Window) : ℝ≥0∞ := ENNReal.ofReal (wt (lcr V))
/-- Weight of a cell which reaches out of the ball of radius `ρ`. -/
def GF (ρ : ℝ) (V : Window) : ℝ≥0∞ := if Far ρ V then G0 V else 0

theorem measurable_G0 : Measurable G0 := (measurable_wt.comp measurable_lcr).ennreal_ofReal
theorem measurable_GF (ρ : ℝ) : Measurable (GF ρ) := measurable_G0.ite (measurableSet_far ρ) measurable_const
theorem G0_le_one (V : Window) : G0 V ≤ 1 := by
  unfold G0; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (wt_le_one _)

def J0 (V : Window) : ℝ≥0∞ := ENNReal.ofReal (DD tau * vv (lcr V))
theorem measurable_J0 : Measurable J0 := ((measurable_vv.comp measurable_lcr).const_mul _).ennreal_ofReal

theorem super0 (h : S43.U6_1a) {U : Window} (hU : Good U) (c : ℝ) : nxt (fun W => G0 W + J0 W) U c ≤ J0 U := by
  have := nxt_lcr h hU c (f := fun t => ENNReal.ofReal (wt t) + ENNReal.ofReal (DD tau * vv t))
    (measurable_wt.ennreal_ofReal.add (measurable_vv.const_mul _).ennreal_ofReal)
  exact this.trans_le (super_all (tau_exit h) _)

def jf (u t : ℝ) : ℝ := DD tau * Real.exp (-bb * u) * vv (t - u) + Real.exp (-bb * t)
def JF (ρ u : ℝ) (V : Window) : ℝ≥0∞ := if Far ρ V then ENNReal.ofReal (jf u (lcr V)) else 0

theorem jf_nonneg (hD : 0 ≤ DD tau) (u t : ℝ) : 0 ≤ jf u t :=
  add_nonneg (mul_nonneg (mul_nonneg hD (Real.exp_pos _).le) (vv_nonneg _)) (Real.exp_pos _).le

theorem measurable_jf (u : ℝ) : Measurable (jf u) := by
  unfold jf
  have := measurable_vv
  fun_prop
theorem measurable_JF (ρ u : ℝ) : Measurable (JF ρ u) :=
  ((measurable_jf u).comp measurable_lcr).ennreal_ofReal.ite (measurableSet_far ρ) measurable_const

theorem superF (h : S43.U6_1a) {K : ℝ} (hK0 : 0 < K) (hK : ∀ U, Good U → ∀ c,
    ∫⁻ k, (if Far (K * Real.exp (lcr U)) (cell0 U (rootLayer U c k)) then ENNReal.ofReal (Real.exp (bb * drop U (rootLayer U c k))) else 0)
      ∂gffLaw U (fun _ => c) ≤ 2⁻¹) (u : ℝ) {U : Window} (hU : Good U) (c : ℝ) :
    nxt (fun W => GF (K * Real.exp u) W + JF (K * Real.exp u) u W) U c ≤ JF (K * Real.exp u) u U := by
  set ρ := K * Real.exp u with hρ
  have hD := DD_nonneg (tau_exit h)
  by_cases hf : Far ρ U
  · rw [show JF ρ u U = ENNReal.ofReal (jf u (lcr U)) from if_pos hf]
    rcases le_total u (lcr U) with hu | hu
    · calc _ ≤ nxt (fun W => ENNReal.ofReal (wt (lcr W)) + ENNReal.ofReal (jf u (lcr W))) U c := by
            refine lintegral_mono fun k => add_le_add ?_ ?_
            · simp only [GF, G0]; split_ifs; exacts [le_rfl, bot_le]
            · simp only [JF]; split_ifs; exacts [le_rfl, bot_le]
        _ = _ := nxt_lcr h hU c (f := fun t => ENNReal.ofReal (wt t) + ENNReal.ofReal (jf u t))
            (measurable_wt.ennreal_ofReal.add (measurable_jf u).ennreal_ofReal)
        _ ≤ _ := by
            refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (super_above (tau_exit h) hu)
            unfold jf
            rw [show lcr U - x - u = lcr U - u - x by ring]
    · have hbad : ∀ᵐ k ∂gffLaw U fun _ => c, GF ρ (cell0 U (rootLayer U c k)) + JF ρ u (cell0 U (rootLayer U c k)) ≤
          ENNReal.ofReal (DD tau * Real.exp (-bb * u) * vv (lcr U - u)) + ENNReal.ofReal (2 * Real.exp (-bb * lcr U)) *
            (if Far (K * Real.exp (lcr U)) (cell0 U (rootLayer U c k)) then ENNReal.ofReal (Real.exp (bb * drop U (rootLayer U c k))) else 0) := by
        filter_upwards [drop_nonneg h hU c] with k hk
        by_cases hfk : Far ρ (cell0 U (rootLayer U c k))
        · have hfk' : Far (K * Real.exp (lcr U)) (cell0 U (rootLayer U c k)) :=
            hfk.anti (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hu) hK0.le)
          rw [if_pos hfk', GF, if_pos hfk, JF, if_pos hfk, G0, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (wt_nonneg _) (jf_nonneg hD u _),
            ← ENNReal.ofReal_add (by have := vv_nonneg (lcr U - u); positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : 2 * Real.exp (-bb * lcr U) * Real.exp (bb * drop U (rootLayer U c k)) = 2 * Real.exp (-bb * lcr (cell0 U (rootLayer U c k))) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; unfold drop; ring
          have e2 : vv (lcr (cell0 U (rootLayer U c k)) - u) ≤ vv (lcr U - u) := vv_mono (by unfold drop at hk; linarith)
          have e3 := wt_le (lcr (cell0 U (rootLayer U c k)))
          have e4 := mul_le_mul_of_nonneg_left e2 (mul_nonneg hD (Real.exp_pos (-bb * u)).le)
          rw [e1]; unfold jf; linarith
        · rw [GF, if_neg hfk, JF, if_neg hfk, add_zero]; exact bot_le
      refine (lintegral_mono_ae hbad).trans ?_
      have := prob_gff hU.1 c
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc _ ≤ ENNReal.ofReal (DD tau * Real.exp (-bb * u) * vv (lcr U - u)) + ENNReal.ofReal (2 * Real.exp (-bb * lcr U)) * 2⁻¹ := by
            gcongr; exact hK U hU c
        _ = _ := by
            rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by rw [ENNReal.ofReal_inv_of_pos two_pos]; simp, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by have := vv_nonneg (lcr U - u); positivity) (by positivity)]
            congr 1; unfold jf; ring
  · have : ∀ k, GF ρ (cell0 U (rootLayer U c k)) + JF ρ u (cell0 U (rootLayer U c k)) = 0 := fun k => by
      have hn : ¬ Far ρ (cell0 U (rootLayer U c k)) := fun h' => hf (h'.mono (cell0_le _ _))
      rw [GF, if_neg hn, JF, if_neg hn, add_zero]
    simp only [nxt, this, lintegral_zero]
    exact bot_le

/-- **All bounds.** -/
theorem walk_bounds (h : S43.U6_1a) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (∀ N U, Good U → ∀ c, ev (Z G0 N) U c ≤ C) ∧
    (∀ N U, Good U → ∀ c, ev (fun V d k => Z G0 N V d k ^ 2) U c ≤ C) ∧
    ∀ ρ : ℝ, 0 < ρ → ∀ N, ∀ R : ℝ, 0 < R → ev (Z (GF ρ) N) (roundWindow R) 0 ≤ C * ENNReal.ofReal (ρ ^ (-bb)) := by
  obtain ⟨K, hK1, hK⟩ := bad_moment h
  have hK0 : 0 < K := by linarith
  have hD := DD_nonneg (tau_exit h)
  set A : ℝ≥0∞ := ENNReal.ofReal (DD tau * Real.exp bb) with hA
  have hJA : ∀ V, J0 V ≤ A := fun V => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (vv_le _) hD)
  set B : ℝ≥0∞ := ENNReal.ofReal ((DD tau * Real.exp bb + 1) * K ^ bb) with hB
  have hAt : (1 + 2 * A) * A ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨by simp, ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top⟩)
    ENNReal.ofReal_ne_top
  refine ⟨A + (1 + 2 * A) * A + B, ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hAt⟩, ENNReal.ofReal_ne_top⟩,
    fun N U hU c => ?_, fun N U hU c => ?_, fun ρ hρ N R hR => ?_⟩
  · refine (Z_le h measurable_G0 measurable_J0 (fun V hV d => super0 h hV d) N U hU c).trans ((hJA U).trans ?_)
    rw [add_assoc]; exact le_self_add
  · refine (Z_sq h measurable_G0 measurable_J0 G0_le_one (fun V _ => hJA V) (fun V hV d => super0 h hV d) N U hU c).trans ?_
    refine (mul_le_mul_right (hJA U) _).trans ?_
    exact le_add_self.trans le_self_add
  · set u := Real.log (ρ / K) with hu
    have hρK : 0 < ρ / K := div_pos hρ hK0
    have hρ' : ρ = K * Real.exp u := by rw [hu, Real.exp_log hρK]; field_simp
    have h1 := Z_le h (measurable_GF ρ) (measurable_JF ρ u) (fun V hV d => by
      have := superF h hK0 hK u hV d
      rwa [← hρ'] at this) N (roundWindow R) (good_round hR) 0
    refine h1.trans ?_
    by_cases hf : Far ρ (roundWindow R)
    · rw [JF, if_pos hf]
      have hRρ : ρ < R := by
        obtain ⟨z, hz, hz'⟩ := hf
        exact hz'.trans (mem_ball_zero_iff.1 hz)
      have hl : u ≤ lcr (roundWindow R) := by
        rw [lcr_round hR, hu]
        exact Real.log_le_log hρK ((div_le_self hρ.le hK1).trans hRρ.le)
      refine le_trans ?_ (mul_le_mul_left (le_add_self : B ≤ A + (1 + 2 * A) * A + B) _)
      rw [hB, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : Real.exp (-bb * u) = K ^ bb * ρ ^ (-bb) := by
        rw [mul_comm, Real.exp_mul, hu, Real.exp_log hρK, Real.div_rpow hρ.le hK0.le, Real.rpow_neg hK0.le, div_inv_eq_mul, mul_comm]
      have e2 : Real.exp (-bb * lcr (roundWindow R)) ≤ Real.exp (-bb * u) := Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_left hl bb_pos.le; linarith)
      have e3 := mul_le_mul_of_nonneg_left (vv_le (lcr (roundWindow R) - u)) (mul_nonneg hD (Real.exp_pos (-bb * u)).le)
      calc jf u (lcr (roundWindow R)) ≤ DD tau * Real.exp (-bb * u) * Real.exp bb + Real.exp (-bb * u) := add_le_add e3 e2
        _ = _ := by rw [e1]; ring
    · rw [JF, if_neg hf]; exact bot_le

/-- The crossing function of a cell. -/
def Psi (V : Window) : ℝ≥0∞ := psi tau (lcr V)
theorem measurable_Psi : Measurable Psi := (measurable_psi tau).comp measurable_lcr

/-- **Crossing identity** in a round disk of radius at least one. -/
theorem walk_cross (h : S43.U6_1a) {R : ℝ} (hR : 1 ≤ R) :
    (∀ N, ev (Z Psi N) (roundWindow R) 0 ≤ 1) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, 1 ≤ psi tau (Real.log R) + ev (Z Psi N) (roundWindow R) 0 + ε := by
  have hR0 : 0 < R := by linarith
  have hU := good_round hR0
  set w : Window → ℝ≥0∞ := fun V => (Ici (0 : ℝ)).indicator 1 (lcr V) with hwdef
  have hw : Measurable w := (measurable_one.indicator measurableSet_Ici).comp measurable_lcr
  have hs : ∀ V, Good V → ∀ d, Psi V + nxt w V d = w V := fun V hV d => by
    rw [hwdef, nxt_lcr h hV d (measurable_one.indicator measurableSet_Ici)]
    exact psi_step (tau_exit h) _
  have hw1 : w (roundWindow R) = 1 := by
    rw [hwdef]; simp only [lcr_round hR0]
    exact indicator_of_mem (mem_Ici.2 (Real.log_nonneg hR)) _
  have key : ∀ N, psi tau (Real.log R) + (ev (Z Psi N) (roundWindow R) 0 + ev (At w (N + 1)) (roundWindow R) 0) = 1 := fun N => by
    have := tele h measurable_Psi hw hs N _ hU 0
    rw [hw1, Psi, lcr_round hR0] at this
    rw [← this]
    congr 1
    exact (lintegral_add_left (measurable_localFunction_at (meas_Z h measurable_Psi N) _ _) _).symm
  refine ⟨fun N => (le_self_add.trans le_add_self).trans (key N).le, fun ε hε => ?_⟩
  obtain ⟨q, hq, hqs⟩ := contraction (tau_exit h)
  have hE : Measurable fun V : Window => ENNReal.ofReal (Real.exp (lcr V)) := (Real.measurable_exp.comp measurable_lcr).ennreal_ofReal
  have hdec := At_le h hw hE (q := q) (fun V _ => by
    rw [hwdef]
    by_cases hV : lcr V ∈ Ici (0 : ℝ)
    · simp only [indicator_of_mem hV, Pi.one_apply]
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hV)
    · simp only [indicator_of_notMem hV]; exact bot_le) (fun V hV d => by
    rw [nxt_lcr h hV d (f := fun t => ENNReal.ofReal (Real.exp t)) (by fun_prop), hqs])
  have hlim : Tendsto (fun N : ℕ => q ^ (N + 1) * ENNReal.ofReal (Real.exp (lcr (roundWindow R)))) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq).comp (tendsto_add_atTop_nat 1))
      (Or.inr (ENNReal.ofReal_ne_top (r := Real.exp (lcr (roundWindow R)))))
    rwa [zero_mul] at this
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨N, ?_⟩
  rw [← key N, add_assoc]
  gcongr
  exact (hdec (N + 1) _ hU 0).trans hN.le

#print axioms walk_bounds
#print axioms walk_cross
end CriticalFK.P618

import CriticalFK.P288Drive
import CriticalFK.P288Obs
import QuantumZipper.Proofs.Thm11.PushTame

/-! P288, 19: good times exist, they are stable, and they determine the observable. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal

namespace CriticalFK.P288

open IGBlueprint IGBlueprint.Lib Geo
open QuantumZipper (fwdHull fwdMap IsForwardSol)

variable {ρ : ℝ} {f : Sm} {σ : Side} {t : ℝ≥0} {θ δ : ℝ} {q z : ℚ × ℚ}

theorem qq_im (hq : 0 < q.2) : 0 < (qq q).im := by show (0 : ℝ) < (q.2 : ℝ); exact_mod_cast hq

/-- The point `z` is seen from `q` near the position `w'`. -/
def Cl (a : Stage) (σ : Side) (t : ℝ≥0) (q z w' : ℂ) (δ : ℝ) : Prop :=
  0 < (fwdMap (drv a) t z).im ∧ ‖pos a σ t z / ‖pos a σ t q‖ - σ.sign * w'‖ < δ

theorem Ok.al (h : Ok ρ f) {z : ℂ} (hz : 0 < z.im) : Al (sg f) t z ↔ 0 < (fwdMap (drv (sg f)) t z).im := al_iff h.eqs.cont hz

theorem near_gp (h : Near (sg f) σ θ (qq q) t) (hθ : 0 < θ) : 0 < gap (sg f) σ t := by
  have := (norm_nonneg _).trans_lt h.2
  exact pos_of_mul_pos_right this hθ.le

/-- **Constants.** -/
theorem params (w' : UpperHalfPlane) {η : ℝ} (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) : ∃ K θ₀ δ : ℝ, 0 < K ∧ 0 < θ₀ ∧ 0 < δ ∧
    2 * ENNReal.ofReal (K ^ (-(1 / 8) : ℝ)) ≤ ENNReal.ofReal ε ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ∀ (ρ : ℝ) (f : Sm), Ok ρ f → ∀ q z : ℚ × ℚ, 0 < q.2 → 0 < z.2 → ∀ σ t,
      Near (sg f) σ θ (qq q) t → Slow (sg f) σ K t → Cl (sg f) σ t (qq q) (qq z) w' δ → dist (obs (sg f) (qq q) w') (toH (qq z), σ.sign) ≤ η := by
  obtain ⟨d, hd, hd'⟩ := exists_delta w' hη
  have h1 : Tendsto (fun K : ℝ => 2 * K ^ (-(1 / 8) : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (y := 1 / 8) (by norm_num)).const_mul 2
    rwa [mul_zero] at this
  obtain ⟨K, hK, hK'⟩ := ((h1.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
  set M : ℝ := ‖(w' : ℂ)‖ + 1 with hM
  have hM1 : 1 ≤ M := by linarith [norm_nonneg (w' : ℂ)]
  have hM0 : 0 < M ^ 2 := by positivity
  refine ⟨K, min 1 d / (576 * M ^ 2 * K), min 1 (d / 2), hK', by positivity, by positivity, ?_, fun θ hθ hθ' ρ f h q z hq hz σ t hn hs hc => ?_⟩
  · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal hK.le
  · rw [le_div_iff₀ (by positivity)] at hθ'
    have e1 : 576 * M ^ 2 * θ * K ≤ min 1 d := by linarith
    obtain ⟨h2, w₂, h3, h4⟩ := obs_near (δ := min 1 (d / 2)) (M := M) h.eqs
      ⟨hK', hs, near_gp hn hθ, (h.al (qq_im hq)).2 hn.1, hn.2.le⟩ (h.pt q hq) (h.pt z hz) ((h.al (qq_im hz)).2 hc.1) w' (by positivity)
      (by rw [hM]; linarith [min_le_left (1 : ℝ) (d / 2)]) hM1 (e1.trans (min_le_left _ _)) hc.2.le
    rw [Prod.dist_eq]
    refine max_le (h4.trans (hd' w₂ (h3.trans ?_))) ?_
    · linarith [min_le_right (1 : ℝ) (d / 2), min_le_right (1 : ℝ) d]
    · show dist (obs (sg f) (qq q) w').2 σ.sign ≤ η
      rw [h2, dist_self]; exact hη.le

/-- **Good times exist**, in a given countable dense set. -/
theorem Ok.ex_time (h : Ok ρ f) (hq : 0 < q.2) (hθ : 0 < θ) : ∃ i : ℕ, ∃ σ, Near (sg f) σ θ (qq q) (denseSeq ℝ≥0 i) := by
  obtain ⟨p, w, hP⟩ := h.pt q hq
  have hR := h.eqs.toReg
  obtain ⟨h1, h2, -, -⟩ := lim hR hP.1 hP.2.1
  rw [← hP.2.2] at h2
  have := lc_neBot' hR hP.1
  obtain ⟨s, h3, h4, h5⟩ := (h1.and ((h2.eventually (gt_mem_nhds hθ)).and (lc_lt (sg f) p))).exists
  rw [div_lt_iff₀ h3] at h4
  obtain ⟨u, hu⟩ := hP.alive hR h5
  have hs0 : 0 < s := by
    refine pos_iff_ne_zero.2 fun e => ?_
    have h6 : gap (sg f) p.side 0 = 0 := by
      have h7 := h.eqs.eqV p.side 0
      simp only [NNReal.coe_zero, intervalIntegral.integral_same] at h7
      rw [gap, h7, hR.zero]; simp
    rw [e, h6] at h3; exact lt_irrefl _ h3
  have hue : ∀ x : ℝ≥0, x ≤ s → fwdMap (drv (sg f)) x (qq q) = u x := fun x hx =>
    QuantumZipper.ASep.fwdMap_eq_any hu (t := (x : ℝ)) ⟨x.2, NNReal.coe_le_coe.2 hx⟩
  have huc : ContinuousOn (fun x : ℝ≥0 => u x) (Iic s) := hu.1.comp NNReal.continuous_coe.continuousOn fun x hx => ⟨x.2, NNReal.coe_le_coe.2 hx⟩
  let F : ℝ≥0 → ℝ := fun x => θ * gap (sg f) p.side x - ‖(p.side.sign : ℂ) * u x - gap (sg f) p.side x‖
  have hF : ContinuousOn F (Iic s) := (continuousOn_const.mul (cont_gap f _).continuousOn).sub
    ((continuousOn_const.mul huc).sub (Complex.continuous_ofReal.comp (cont_gap f _)).continuousOn).norm
  have hFs : 0 < F s := by
    show 0 < θ * gap (sg f) p.side s - ‖(p.side.sign : ℂ) * u s - gap (sg f) p.side s‖
    rw [← hue s le_rfl]; exact sub_pos.2 h4
  have h6 : ∀ᶠ x in 𝓝[<] s, 0 < F x := ((hF s self_mem_Iic).mono Iio_subset_Iic_self).eventually (lt_mem_nhds hFs)
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hs0).1 h6
  obtain ⟨i, hi⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open (isOpen_Ioo (a := b) (b := s)) (nonempty_Ioo.2 hb)
  refine ⟨i, p.side, ?_, ?_⟩
  · exact (h.al (qq_im hq)).1 (Al.mono ⟨u, hu⟩ hi.2.le)
  · have h7 : 0 < F (denseSeq ℝ≥0 i) := hb' hi
    have h8 := sub_pos.1 h7
    rw [← hue _ hi.2.le] at h8
    exact h8

theorem dense_qq : DenseRange qq := by
  have h1 : DenseRange (Prod.map (fun x : ℚ => (x : ℝ)) fun x : ℚ => (x : ℝ)) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  exact (Complex.equivRealProdCLM.symm.surjective.denseRange.comp h1 Complex.equivRealProdCLM.symm.continuous)

/-- **There are rational points at each position.** -/
theorem Ok.ex_z (h : Ok ρ f) (hq : 0 < q.2) (hθ : 0 < θ) (hn : Near (sg f) σ θ (qq q) t) (w' : UpperHalfPlane) (hδ : 0 < δ) :
    ∃ z : ℚ × ℚ, 0 < z.2 ∧ Cl (sg f) σ t (qq q) (qq z) w' δ := by
  have hR := h.eqs.toReg
  have hg := near_gp hn hθ
  have ht0 : 0 < t := by
    refine pos_iff_ne_zero.2 fun e => ?_
    have h7 := h.eqs.eqV σ 0
    simp only [NNReal.coe_zero, intervalIntegral.integral_same] at h7
    rw [e, gap, h7, hR.zero] at hg; simp at hg
  have hp : 0 < ‖Geo.pos (sg f) σ t (qq q)‖ := norm_pos_iff.2 (pos_ne hR σ (qq_im hq) ((h.al (qq_im hq)).2 hn.1))
  have hW0 : drv (sg f) 0 = 0 := by show (sg f).W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero]; exact hR.zero
  have hy : ((σ.sign * gap (sg f) σ t : ℝ) : ℂ) + (‖Geo.pos (sg f) σ t (qq q)‖ : ℂ) * w' ∈ QuantumZipper.H := by
    show 0 < (((σ.sign * gap (sg f) σ t : ℝ) : ℂ) + (‖Geo.pos (sg f) σ t (qq q)‖ : ℂ) * w').im
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    exact mul_pos hp w'.im_pos
  obtain ⟨z₀, ⟨hz₀, hz₀'⟩, e⟩ := QuantumZipper.PushTame.surjOn_fwdMap hR.cW hW0 (NNReal.coe_pos.2 ht0) hy
  obtain ⟨u, hu⟩ := QuantumZipper.exists_isForwardSol_of_not_mem_fwdHull t.2 hz₀ hz₀'
  have hc := InteractingSLE.RealContact.Term.continuousAt_fwdMap_of_alive hR.cW t.2 hu
  have hσ := sgnC σ
  have e1 : Geo.pos (sg f) σ t z₀ / ‖Geo.pos (sg f) σ t (qq q)‖ - σ.sign * w' = 0 := by
    have hp' : (‖Geo.pos (sg f) σ t (qq q)‖ : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [show Geo.pos (sg f) σ t z₀ = σ.sign * fwdMap (drv (sg f)) t z₀ - gap (sg f) σ t from rfl, e, sub_eq_zero, div_eq_iff hp']
    push_cast
    linear_combination (gap (sg f) σ t : ℂ) * hσ
  have hc1 : ContinuousAt (fun z => ‖Geo.pos (sg f) σ t z / ‖Geo.pos (sg f) σ t (qq q)‖ - σ.sign * w'‖) z₀ :=
    ((((continuousAt_const.mul hc).sub continuousAt_const).div_const _).sub continuousAt_const).norm
  have h1 : ∀ᶠ z in 𝓝 z₀, 0 < z.im ∧ 0 < (fwdMap (drv (sg f)) t z).im ∧ ‖Geo.pos (sg f) σ t z / ‖Geo.pos (sg f) σ t (qq q)‖ - σ.sign * w'‖ < δ := by
    refine (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz₀)).and (((Complex.continuous_im.continuousAt.comp hc).eventually (lt_mem_nhds ?_)).and
      (hc1.eventually (gt_mem_nhds ?_)))
    · show 0 < (fwdMap (drv (sg f)) t z₀).im
      rw [e]; exact hy
    · beta_reduce; rw [e1, norm_zero]; exact hδ
  obtain ⟨U, hU, hUo, hzU⟩ := mem_nhds_iff.1 h1
  obtain ⟨z, hz⟩ := dense_qq.exists_mem_open hUo ⟨z₀, hzU⟩
  obtain ⟨h2, h3⟩ := hU hz
  refine ⟨z, ?_, h3⟩
  have h2' : (0 : ℝ) < (z.2 : ℝ) := h2
  exact_mod_cast h2'

/-! ### Stability -/

/-- The convergence of paths which is used. -/
structure Lim (fn : ℕ → Sm) (f : Sm) : Prop where
  W : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) T, |drv (sg (fn n)) s - drv (sg f) s| ≤ ε
  g : ∀ σ t, Tendsto (fun n => gap (sg (fn n)) σ t) atTop (𝓝 (gap (sg f) σ t))

variable {fn : ℕ → Sm}

theorem drv_cont (f : Sm) : Continuous (drv (sg f)) := (cont_W f).comp continuous_real_toNNReal

theorem Lim.fwd (L : Lim fn f) {z : ℂ} (hz : 0 < z.im) (ha : 0 < (fwdMap (drv (sg f)) t z).im) :
    Tendsto (fun n => fwdMap (drv (sg (fn n))) t z) atTop (𝓝 (fwdMap (drv (sg f)) t z)) := by
  have hal := (al_iff (a := sg f) (cont_W f) hz).2 ha
  set E := Real.exp (8 * t / (fwdMap (drv (sg f)) t z).im ^ 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hm : 0 < min ε ((fwdMap (drv (sg f)) t z).im / 2) / (2 * E) := by positivity
  filter_upwards [L.W t _ hm] with n h1
  have h2 : min ε ((fwdMap (drv (sg f)) t z).im / 2) / (2 * E) * E = min ε ((fwdMap (drv (sg f)) t z).im / 2) / 2 := by field_simp
  have h3 : 0 < min ε ((fwdMap (drv (sg f)) t z).im / 2) := by positivity
  obtain ⟨-, h4⟩ := QuantumZipper.fwdMap_driver_stability (T := (t : ℝ)) (drv_cont f) (drv_cont (fn n)) hz (NNReal.coe_nonneg t) hal (fun s hs => by rw [abs_sub_comm]; exact h1 s hs)
    (by rw [← hE, h2]; linarith [min_le_right ε ((fwdMap (drv (sg f)) t z).im / 2)])
  rw [← hE, h2] at h4
  rw [dist_comm, dist_eq_norm]
  linarith [min_le_left ε ((fwdMap (drv (sg f)) t z).im / 2)]

theorem Lim.pos (L : Lim fn f) {z : ℂ} (hz : 0 < z.im) (ha : 0 < (fwdMap (drv (sg f)) t z).im) (σ : Side) :
    Tendsto (fun n => Geo.pos (sg (fn n)) σ t z) atTop (𝓝 (Geo.pos (sg f) σ t z)) :=
  ((L.fwd hz ha).const_mul _).sub ((Complex.continuous_ofReal.tendsto _).comp (L.g σ t))

theorem Lim.near (L : Lim fn f) (hq : 0 < q.2) (h : Near (sg f) σ θ (qq q) t) : ∀ᶠ n in atTop, Near (sg (fn n)) σ θ (qq q) t :=
  (((Complex.continuous_im.tendsto _).comp (L.fwd (qq_im hq) h.1)).eventually (lt_mem_nhds h.1)).and
    ((L.pos (qq_im hq) h.1 σ).norm.eventually_lt ((L.g σ t).const_mul θ) h.2)

theorem Lim.not_near (L : Lim fn f) (hq : 0 < q.2) (ha : 0 < (fwdMap (drv (sg f)) t (qq q)).im) (hne : ‖Geo.pos (sg f) σ t (qq q)‖ ≠ θ * gap (sg f) σ t)
    (h : ¬ Near (sg f) σ θ (qq q) t) : ∀ᶠ n in atTop, ¬ Near (sg (fn n)) σ θ (qq q) t := by
  have h1 : θ * gap (sg f) σ t < ‖Geo.pos (sg f) σ t (qq q)‖ := lt_of_le_of_ne (not_lt.1 fun h2 => h ⟨ha, h2⟩) hne.symm
  exact (((L.g σ t).const_mul θ).eventually_lt (L.pos (qq_im hq) ha σ).norm h1).mono fun n h2 h3 => lt_asymm h2 h3.2

theorem Lim.cl (L : Lim fn f) (hq : 0 < q.2) (hz : 0 < z.2) {w' : ℂ} (ha : 0 < (fwdMap (drv (sg f)) t (qq q)).im) (h : Cl (sg f) σ t (qq q) (qq z) w' δ) :
    ∀ᶠ n in atTop, Cl (sg (fn n)) σ t (qq q) (qq z) w' δ := by
  have h0 : Geo.pos (sg f) σ t (qq q) ≠ 0 := fun e => by
    have h1 := im_le_pos (a := sg f) σ t (qq q)
    rw [e, norm_zero] at h1; linarith
  have h1 : Tendsto (fun n => ((‖Geo.pos (sg (fn n)) σ t (qq q)‖ : ℝ) : ℂ)) atTop (𝓝 ((‖Geo.pos (sg f) σ t (qq q)‖ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (L.pos (qq_im hq) ha σ).norm
  exact (((Complex.continuous_im.tendsto _).comp (L.fwd (qq_im hz) h.1)).eventually (lt_mem_nhds h.1)).and
    ((((L.pos (qq_im hz) h.1 σ).div h1 (by exact_mod_cast norm_ne_zero_iff.2 h0)).sub_const _).norm.eventually (gt_mem_nhds h.2))

/-- **The first good time is stable.** -/
theorem Lim.fst (L : Lim fn f) (h : Ok ρ f) (hq : 0 < q.2) (T : Finset ℝ≥0)
    (hg : ∀ t ∈ T, ∀ σ, 0 < (fwdMap (drv (sg f)) t (qq q)).im → ‖Geo.pos (sg f) σ t (qq q)‖ ≠ θ * gap (sg f) σ t)
    (hf : Fst T (sg f) σ θ (qq q) t) : ∀ᶠ n in atTop, Fst T (sg (fn n)) σ θ (qq q) t := by
  refine (L.near hq hf.1).and ?_
  refine (Finset.eventually_all T).2 fun t' ht' => ?_
  by_cases hlt : t' < t
  · have ha := (h.al (qq_im hq)).1 (((h.al (qq_im hq)).2 hf.1.1).mono hlt.le)
    have h1 : ∀ σ', ∀ᶠ n in atTop, ¬ Near (sg (fn n)) σ' θ (qq q) t' := fun σ' => L.not_near hq ha (hg t' ht' σ' ha) (hf.2 t' ht' hlt σ')
    filter_upwards [h1 .left, h1 .right] with n h2 h3 _ σ'
    cases σ' <;> assumption
  · exact .of_forall fun n h => absurd h hlt

end CriticalFK.P288

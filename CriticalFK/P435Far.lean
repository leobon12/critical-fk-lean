import CriticalFK.P435Conv
import CriticalFK.P434Curve
import CriticalFK.P432Dc

/-! P435, second cut, part 11: the chart `w ↦ w / (1 + e w)` for small `e > 0` (the line of `Q7_R` seen from its start), and the limit of the
chain on the right. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open CriticalFK.P291 (rf rf_apply sgn sgn_ne Lst)
open MoT.S15B2 (On)
open MoT.POIA (nexp nexp_le_one measurable_nexp)
open IGBlueprint.Lib.N5_3Fin (Good)
open CriticalFK.P434 (LineOk Agree)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

/-- The change of chart. -/
def mo (e : ℝ) (w : ℂ) : ℂ := w / (1 + e * w)

theorem mo_den {e : ℝ} {w : ℂ} (hw : w ∈ H) : (1 : ℂ) + e * w ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  have hw' : w.im ≠ 0 := ne_of_gt (show 0 < w.im from hw)
  simp only [Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, zero_add, Complex.zero_im, mul_eq_zero, hw', or_false] at h1
  simp [h1] at h2

theorem mo_conf (e : ℝ) : Conf (mo e) hWin hWin := by
  have hd : ∀ z ∈ points hWin, (1 : ℂ) + e * z ≠ 0 := fun z hz => mo_den hz
  refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun z hz => ?_⟩
  · have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 + (e : ℂ) * z) z := (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)
    exact (DifferentiableAt.fun_div differentiableAt_id h1 (hd z hz)).differentiableWithinAt
  · have h1 : z / (1 + e * z) = w / (1 + e * w) := h
    rw [div_eq_div_iff (hd z hz) (hd w hw)] at h1
    linear_combination h1
  · show 0 < (z / (1 + e * z)).im
    have h1 : (z / (1 + e * z)).im = z.im / Complex.normSq (1 + e * z) := by
      rw [Complex.div_im]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      ring
    rw [h1]
    exact div_pos hz (Complex.normSq_pos.2 (hd z hz))

theorem mo_zero : mo 0 = id := by funext w; simp [mo]

theorem mo_tlu {e : ℕ → ℝ} (h : Tendsto e atTop (𝓝 0)) : TendstoLocallyUniformlyOn (fun n => mo (e n)) id atTop H := by
  rw [tlu_iff continuousOn_id]
  intro z _
  have h1 : Tendsto (fun q : ℕ × ℂ => ((e q.1 : ℝ) : ℂ)) (atTop ×ˢ 𝓝 z) (𝓝 ((0 : ℝ) : ℂ)) := ((Complex.continuous_ofReal.tendsto 0).comp h).comp tendsto_fst
  have h2 : Tendsto (fun q : ℕ × ℂ => q.2) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have h3 := h2.div (tendsto_const_nhds (x := (1 : ℂ)).add (h1.mul h2)) (by simp)
  have e1 : z / (1 + ((0 : ℝ) : ℂ) * z) = z := by simp
  rw [e1] at h3
  exact h3

/-- The inverse of the chart. -/
theorem mo_inv {e : ℝ} {z : ℂ} (hz : z ∈ H) : mo (-e) (mo e z) = z := by
  have h := mo_den (e := e) hz
  have h1 : (1 : ℂ) + ((-e : ℝ) : ℂ) * (z / (1 + e * z)) = 1 / (1 + e * z) := by push_cast; field_simp; ring
  show z / (1 + e * z) / (1 + ((-e : ℝ) : ℂ) * (z / (1 + e * z))) = z
  rw [h1, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ h]

theorem mo_inv_lim {e : ℕ → ℝ} (h : Tendsto e atTop (𝓝 0)) {z : ℂ} (hz : z ∈ H) : Tendsto (fun n => mo (-(e n)) z) atTop (𝓝 z) :=
  tlu_at continuousOn_id (mo_tlu (by simpa using h.neg)) hz tendsto_const_nhds

/-- The chart on the right ray. -/
def mr (e y : ℝ) : ℝ := y / (1 + e * y)

theorem mo_rm {e : ℝ} (he : 0 ≤ e) : Rm .right (mo e) (mr e) := by
  have hd : ∀ y > 0, 0 < 1 + e * y := fun y hy => by positivity
  refine ⟨fun y hy => div_pos hy (hd y hy), fun x hx y hy h => ?_, ?_, mo_conf e, flat_ray _, fun v hv => ⟨?_, ?_⟩⟩
  · have hx : 0 < x := hx
    have hy : 0 < y := hy
    show x / (1 + e * x) < y / (1 + e * y)
    rw [div_lt_div_iff₀ (hd x hx) (hd y hy)]; nlinarith
  · exact ContinuousOn.div continuousOn_id (by fun_prop) fun y hy => (hd y hy).ne'
  · show 0 < Side.right.sign * (Side.right.sign * _)
    rw [sgn]; exact div_pos hv (hd _ hv)
  · have hv : 0 < v := by simpa [Side.ray, Side.sign] using hv
    have h1 : (1 : ℂ) + e * (v : ℂ) ≠ 0 := by
      have := (hd v hv).ne'
      exact_mod_cast this
    have h2 : ContinuousAt (mo e) (v : ℂ) := ContinuousAt.div continuousAt_id (by fun_prop) h1
    have h3 : mo e (v : ℂ) = ((Side.right.sign * mr e (Side.right.sign * v) : ℝ) : ℂ) := by simp [mo, mr, Side.sign]
    rw [← h3]; exact h2.tendsto.mono_left nhdsWithin_le_nhds

theorem mr_inv {e y : ℝ} (he : 0 ≤ e) (hy : 0 < y) : mr e y / (1 - e * mr e y) = y := by
  have h : 1 + e * y ≠ 0 := by positivity
  unfold mr
  have h1 : 1 - e * (y / (1 + e * y)) = 1 / (1 + e * y) := by field_simp; ring
  rw [h1]; field_simp

theorem mr_image {e : ℝ} (he : 0 ≤ e) {x : ℝ} (hx : 0 < x) (h : e * x < 1) : x ∈ mr e '' Ioi 0 := by
  have h1 : 0 < 1 - e * x := by linarith
  refine ⟨x / (1 - e * x), div_pos hx h1, ?_⟩
  unfold mr
  have h2 : 1 + e * (x / (1 - e * x)) = 1 / (1 - e * x) := by field_simp; ring
  rw [h2, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ h1.ne']

theorem Og.image_ioo' {s : Side} {p : Piece} {G : ℝ → ℝ} (hG : Og s p G) {a b : ℝ} (ha : 0 < a) (hab : a < b) : Ioo (G a) (G b) ⊆ G '' Ioo a b := by
  have h : Icc a b ⊆ Ioi 0 := fun x hx => ha.trans_le hx.1
  exact intermediate_value_Ioo hab.le (hG.cont.mono h)

/-- The length up to a point in the new chart. -/
theorem Rm.eu {s : Side} {ψ : ℂ → ℂ} {G : ℝ → ℝ} {V : HField} (hG : Rm s ψ G) (H : Ry s V) (h0 : ∀ x > 0, ∀ y, 0 < y → y < G x → y ∈ G '' Ioi 0) {y : ℝ} (hy : 0 < y) :
    eu s y (chg 2 hWin ψ V) = CriticalFK.P435.eu s (G y) V := by
  unfold CriticalFK.P435.eu
  have e1 : ∀ (g : HField) (y : ℝ), el s g (Iio y) = el s g (Ioo 0 y) := fun g y => measure_congr (by
    filter_upwards [el_pos s g] with x hx
    exact propext ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩)
  rw [e1, e1, (hG.ry H).2 _ (fun x hx => hx.1) measurableSet_Ioo]
  congr 1; ext x; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨hG.pos t ht.1, hG.mono ht.1 hy ht.2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨t, ht, rfl⟩ := h0 y hy x h1 h2
    exact ⟨t, ⟨ht, (hG.mono.lt_iff_lt ht hy).1 h2⟩, rfl⟩

/-- The value at the outer points is a Borel function. -/
theorem measurable_pv {s : Side} {c : Curve} {V : HField} {e : CutData} (hL : Lst (V, c) s e) {Θ : HField → ℝ≥0∞} (hΘ : Measurable Θ) :
    Measurable (pv s c V Θ) := by
  obtain ⟨G, hG⟩ := exists_fam hL
  choose K mK hK using fun i : S05M5.Occ e.out => ((hG i).rm (hL.piece i i.2)).inv
  have e1 : pv s c V Θ = fun x => ∑' i, (G i '' Ioi 0).indicator (fun x => Θ (dp (K i x) (chg 2 hWin (localCoord (e.piece i).F) V))) x := by
    funext x
    by_cases hx : ∃ i, x ∈ G i '' Ioi 0
    · obtain ⟨i, hi⟩ := hx
      rw [tsum_eq_single i fun j hj => indicator_of_notMem (fun h => disjoint_left.1 (fam_disj hL hG hj) h hi) _, indicator_of_mem hi]
      obtain ⟨y, hy, rfl⟩ := hi
      rw [(hG i).pv hL.good (hL.piece i i.2) hy, hK i y hy, dp_eq hy]
    · push Not at hx
      rw [ENNReal.tsum_eq_zero.2 fun i => indicator_of_notMem (hx i) _]
      unfold pv
      refine dite_eq_right ?_
      rintro ⟨p, hp, h1⟩
      obtain ⟨i, hi⟩ := fam_mem hL hG hp (x := x) ⟨1, show (0 : ℝ) < 1 from one_pos, h1⟩
      exact hx i hi
  rw [e1]
  refine Measurable.tsum fun i => Measurable.indicator ?_ ((hG i).meas subset_rfl measurableSet_Ioi)
  exact (hΘ.comp (measurable_dp1 (chg 2 hWin (localCoord (e.piece i).F) V))).comp (mK i)

/-- A bounded piece of the limit line on the right is a piece of the lines which agree with it. -/
theorem right_kept {c : Curve} {D : ℕ → Curve} (h : LineOk c) (hD : ∀ n, Good (D n)) (ha : ∀ r : ℝ, ∀ᶠ n in atTop, Agree r c (D n))
    {q : Pocket} (hq : q.ofChord c) (hs : q.side = .right) :
    ∀ᶠ n in atTop, ∃ p : Pocket, p.ofChord (D n) ∧ p.side = .right ∧ p.chart = q.chart := by
  obtain ⟨-, h2, -⟩ := h.geom.many .right (by rw [P289.avoid4]; show (-1 : ℝ) < 0; norm_num)
  obtain ⟨-, -, hb, -⟩ := h2 q hq hs
  obtain ⟨r, hr⟩ := hb.closure.subset_ball (0 : ℂ)
  filter_upwards [ha r] with n hn
  obtain ⟨p, e1, e2, e3⟩ := hn.pocket h.good (hD n) hq hb hr
  exact ⟨p, e1, e2.trans hs, e3⟩

/-- **The chain on the right converges.** -/
theorem run_tendsto {c : Curve} {D : ℕ → Curve} (h : LineOk c) (hD : ∀ n, Good (D n)) (ha : ∀ r : ℝ, ∀ᶠ n in atTop, Agree r c (D n))
    {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (hl : Tendsto e atTop (𝓝 0)) {k : HField} (H : Ry .right k) {E : ℕ → CutData} {E₀ : CutData}
    (hE : ∀ n, Lst (chg 2 hWin (mo (e n)) k, D n) .right (E n)) (hE₀ : Lst (k, c) .right E₀)
    (hz : ∀ n, ∀ᵐ x ∂el .right (chg 2 hWin (mo (e n)) k), Side.right.sign * x ∉ (D n).realTrace)
    (hz₀ : ∀ᵐ x ∂el .right k, Side.right.sign * x ∉ c.realTrace) {Θ : HField → ℝ≥0∞} (T : Ct Θ) (j : ℕ) :
    Tendsto (fun n => rawRun (et .right) j (bt .right j Θ) (E n).out) atTop (𝓝 (rawRun (et .right) j (bt .right j Θ) E₀.out)) := by
  have hM := fun n => mo_rm (he n).le
  have hI : ∀ n, ∀ x > 0, ∀ y, 0 < y → y < mr (e n) x → y ∈ mr (e n) '' Ioi 0 := fun n x hx y hy hyx => by
    refine mr_image (he n).le hy ?_
    have hp : 0 < 1 + e n * x := by have := he n; have : 0 < x := hx; positivity
    have : e n * mr (e n) x < 1 := by unfold mr; rw [← mul_div_assoc, div_lt_one hp]; linarith
    exact (mul_lt_mul_of_pos_left hyx (he n)).trans this
  let K : ℕ → ℝ → ℝ := fun n x => x / (1 - e n * x)
  have mK : ∀ n, Measurable (K n) := fun n => measurable_id.div (measurable_const.sub (measurable_const.mul measurable_id))
  have mE : ∀ g : HField, Measurable fun x => nexp (j * eu .right x g) := fun g =>
    measurable_nexp.comp (Measurable.const_mul (Measurable.comp (g := fun q : HField × ℝ => eu .right q.2 q.1) (f := fun y : ℝ => (g, y))
      (measurable_eu .right) measurable_prodMk_left) _)
  have e1 : ∀ n, rawRun (et .right) j (bt .right j Θ) (E n).out = ∫⁻ x, (mr (e n) '' Ioi 0).indicator
      (fun x => nexp (j * eu .right x k) * pv .right (D n) (chg 2 hWin (mo (e n)) k) Θ (K n x)) x ∂el .right k := fun n => by
    have hr := (hM n).ry H
    rw [(lst_run (hE n) hr.1 (hz n)).2.2 j Θ T.meas, lintegral_indicator ((hM n).meas subset_rfl measurableSet_Ioi)]
    refine (hM n).lint H ((mE _).mul (measurable_pv (hE n) T.meas)) fun y hy => ?_
    rw [(hM n).eu H (hI n) hy, show K n (mr (e n) y) = y from mr_inv (he n).le hy]
  rw [(lst_run hE₀ H hz₀).2.2 j Θ T.meas, funext e1]
  have hle : ∀ (c : Curve) (V : HField) (x : ℝ), pv .right c V Θ x ≤ 1 := fun c V x => by unfold pv; split_ifs; exacts [T.le _, zero_le_one]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (fun n => ae_of_all _ fun x => ?_) ?_ ?_
  · exact ((mE k).mul ((measurable_pv (hE n) T.meas).comp (mK n))).indicator ((hM n).meas subset_rfl measurableSet_Ioi)
  · exact indicator_le' (fun _ _ => mul_le_one' (nexp_le_one _) (hle _ _ _)) (fun _ _ => zero_le) x
  · rw [lintegral_const, one_mul]; exact measure_ne_top _ _
  filter_upwards [el_pos .right k, hz₀] with x hx hn
  -- the piece at the point `x`
  obtain ⟨p₀, hp₀, hx₀⟩ := P291.cover_outer h.good (s := .right) (v := Side.right.sign * x) (by show 0 < Side.right.sign * (Side.right.sign * x); rwa [sgn]) hn
  obtain ⟨q, hq, hs, hU, -⟩ := S13C1.piece_pocket_times h.good hp₀
  obtain ⟨p, hp, hpU, hpF⟩ := P289.piece_of_pocket h.good hq
  rw [hs] at hp
  have hp : On c .right p := hp
  obtain ⟨G, hG⟩ := exists_og hp
  rw [S13P1.outer_same h.good hp₀ hp (hU.symm.trans hpU.symm), hG.outer _ subset_rfl] at hx₀
  obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := hx₀
  have hxy : G y = x := mul_left_cancel₀ (sgn_ne .right) hxy
  have hy : 0 < y := hy
  -- the points in the new charts
  have k1 : Tendsto (fun n => K n x) atTop (𝓝 x) := by
    have := (tendsto_const_nhds (x := x) (f := atTop)).div (tendsto_const_nhds (x := (1 : ℝ)).sub (hl.mul_const x)) (by simp)
    have e1 : x / (1 - 0 * x) = x := by simp
    rw [e1] at this
    exact this
  have k2 : ∀ δ > 0, ∀ᶠ n in atTop, ∃ t, 0 < t ∧ |t - y| < δ ∧ G t = K n x := fun δ hδ => by
    set d := min (δ / 2) (y / 2) with hd
    have d0 : 0 < d := lt_min (by linarith) (by linarith)
    have d1 : 0 < y - d := by have := min_le_right (δ / 2) (y / 2); linarith
    have d2 := min_le_left (δ / 2) (y / 2)
    have hm : x ∈ Ioo (G (y - d)) (G (y + d)) := by
      rw [← hxy]
      exact ⟨hG.mono d1 hy (by linarith), hG.mono hy (show 0 < y + d by linarith) (by linarith)⟩
    filter_upwards [k1.eventually (Ioo_mem_nhds hm.1 hm.2)] with n hn'
    obtain ⟨t, ht, e'⟩ := hG.image_ioo' d1 (by linarith : y - d < y + d) hn'
    exact ⟨t, d1.trans ht.1, abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, e'⟩
  let t : ℕ → ℝ := fun n => if h : ∃ t, 0 < t ∧ G t = K n x then h.choose else y
  have ht : ∀ᶠ n in atTop, 0 < t n ∧ G (t n) = K n x := (k2 1 one_pos).mono fun n ⟨u, h1, _, h3⟩ => by
    have h : ∃ t, 0 < t ∧ G t = K n x := ⟨u, h1, h3⟩
    show 0 < dite _ _ _ ∧ G (dite _ _ _) = _
    rw [dite_eq_left h]; exact h.choose_spec
  have ht' : Tendsto t atTop (𝓝 y) := Metric.tendsto_nhds.2 fun δ hδ => by
    filter_upwards [k2 δ hδ, ht] with n ⟨u, h1, h2, h3⟩ ⟨h4, h5⟩
    rw [hG.mono.injOn h4 h1 (h5.trans h3.symm)]; exact h2
  -- the values
  have k3 : ∀ᶠ n in atTop, pv .right (D n) (chg 2 hWin (mo (e n)) k) Θ (K n x) = Θ (dl (t n) (chg 2 hWin (mo (e n) ∘ localCoord p.F) k)) := by
    filter_upwards [ht, right_kept h hD ha hq hs] with n ⟨h4, h5⟩ ⟨q', h6, h7, h8⟩
    obtain ⟨p', hp', -, hpF'⟩ := P289.piece_of_pocket (hD n) h6
    rw [h7] at hp'
    have hp' : On (D n) .right p' := hp'
    have eF : p'.F = p.F := by rw [hpF', h8, hpF]
    have hG' : Og .right p' G := ⟨hG.pos, hG.mono, hG.cont, fun x hx => by rw [eF]; exact hG.eq x hx⟩
    rw [← h5, hG'.pv (hD n) hp' h4, eF, chg_comp 2 (mo_conf _) (S13O.piece_fin (c := fun _ => c) hp).1]
  have hF := (S13O.piece_fin (c := fun _ => c) hp).1
  have k4 := T.dl (f := fun n => mo (e n) ∘ localCoord p.F) (F := localCoord p.F) (fun n => (mo_conf (e n)).comp hF) hF
    (by
      have := tlu_comp (f := fun n => mo (e n)) (F := id) (g := fun _ => localCoord p.F) continuousOn_id hF.diff.continuousOn hF.maps (mo_tlu hl)
        (fun u hu x _ => ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩)
      exact this) k hy ht'
  have k5 : ∀ᶠ n in atTop, x ∈ mr (e n) '' Ioi 0 := by
    have : Tendsto (fun n => e n * x) atTop (𝓝 0) := by simpa using hl.mul_const x
    exact (this.eventually (gt_mem_nhds one_pos)).mono fun n hn => mr_image (he n).le hx hn
  rw [show pv .right c k Θ x = Θ (dl y (chg 2 hWin (localCoord p.F) k)) by rw [← hxy, hG.pv h.good hp hy]]
  refine (ENNReal.Tendsto.const_mul k4 (Or.inr (POIA.nexp_ne_top _))).congr' ?_
  filter_upwards [k3, k5] with n n1 n2
  rw [indicator_of_mem n2, n1]

end CriticalFK.P435

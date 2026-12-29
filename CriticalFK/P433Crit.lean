import CriticalFK.P433II
import CriticalFK.P435Moved
import CriticalFK.P430Quant
import CriticalFK.P283State

/-! P433, part C1: the critical case. The state of a bead, and of a bead whose opening mark was moved, through the data of the
half-plane. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For
open CriticalFK.S41 (len bank lenM pointAt moveStart medianRadius canon state D2 D3 sideLens)
open CriticalFK.P291 (Nice cr)
open CriticalFK.P432 (Fl cl)
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {h g : HField}

/-- The critical area on the half-plane. -/
theorem ar_two (A : P47.CriticalGood g) : ar 2 g = S01.criticalChaos g := by
  have e : S04.stripArea 2 (chg 2 quantumStrip Complex.exp g) = S01.criticalChaos (chg 2 quantumStrip Complex.exp g) := ite_eq_left rfl
  have m1 : Measurable Complex.exp := Complex.continuous_exp.measurable
  unfold ar
  rw [e]
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply m1 hE, ← measure_inter_conull (P53.criticalChaos_localMeasure (chg 2 quantumStrip Complex.exp g)).1,
    (P291.ag_chart S06P9.conf_exp A).2 _ inter_subset_right ((m1 hE).inter quantumStrip.isOpen.measurableSet),
    ← measure_inter_conull (s := E) (P53.criticalChaos_localMeasure g).1]
  congr 1
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact ⟨hz, S06P9.conf_exp.maps hz'⟩
  · rintro ⟨hw, hw'⟩
    rw [← P90.image_exp] at hw'
    obtain ⟨z, hz, rfl⟩ := hw'
    exact ⟨z, ⟨hw, hz⟩, rfl⟩

/-- The critical area in an affine chart. -/
theorem ar_two_aff (A : P435.Af h) {r : ℝ} (hr : 0 < r) (p : ℝ) :
    ar 2 (chg 2 hWin (affChart r p) h) = (ar 2 h).map fun z : ℂ => (z - p) / r := by
  have hc : Conf (affChart r p) hWin hWin := S34J1.conf_aff p hr
  have A' := A.chart hc
  have mz : Measurable fun z : ℂ => (z - p) / r := (measurable_id.sub_const _).div_const _
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [ar_two A'.good, ar_two A.good]
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply mz hE, ← measure_inter_conull (P53.criticalChaos_localMeasure (chg 2 hWin (affChart r p) h)).1,
    (P291.ag_chart hc A.good).2 _ inter_subset_right (hE.inter hWin.isOpen.measurableSet), ← measure_inter_conull (s := _ ⁻¹' E) (P53.criticalChaos_localMeasure h).1]
  congr 1
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    refine ⟨?_, hc.maps hz'⟩
    show ((r : ℂ) * z + p - p) / r ∈ E
    rwa [add_sub_cancel_right, mul_div_cancel_left₀ _ hr0]
  · rintro ⟨hw, hw'⟩
    have e : ((w - p) / r).im = w.im / r := by
      rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    refine ⟨(w - p) / r, ⟨hw, ?_⟩, ?_⟩
    · show 0 < ((w - p) / r).im
      rw [e]; exact div_pos hw' hr
    · show (r : ℂ) * ((w - p) / r) + p = w
      rw [mul_div_cancel₀ _ hr0, sub_add_cancel]

/-- The critical length in a dilated chart. -/
theorem ln_two_dil (N : Nice h) {r : ℝ} (hr : 0 < r) : ln 2 (chg 2 hWin (mulChart (r : ℂ)) h) = (ln 2 h).map fun x => x / r := by
  have m : Measurable fun x : ℝ => x / r := measurable_id.div_const r
  have e : ∀ k : HField, ln 2 k = P291.unit • cr k := P291.lenM_two
  rw [e, e, Measure.map_smul _ m.aemeasurable]
  congr 1
  refine Measure.ext fun B hB => ?_
  have ho : ∀ (k : HField) (S : Set ℝ), cr k S = cr k (S ∩ {0}ᶜ) := fun k S =>
    (measure_inter_conull (show cr k ({0}ᶜ)ᶜ = 0 by rw [compl_compl]; exact P291.cr_off k)).symm
  rw [Measure.map_apply m hB, ho, (P291.cr_dil N.cg hr).2 _ inter_subset_right (hB.inter (measurableSet_singleton _).compl), ho h (_ ⁻¹' B)]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
    refine ⟨?_, mul_ne_zero hr.ne' hy0⟩
    show r * y / r ∈ B
    rwa [mul_div_cancel_left₀ _ hr.ne']
  · rintro ⟨hx, hx0⟩
    exact ⟨x / r, ⟨hx, div_ne_zero hx0 hr.ne'⟩, mul_div_cancel₀ x hr.ne'⟩

theorem ln_cl (H : Fl h) : ln 2 h = P291.unit • cl h := (P291.lenM_two h).trans (by rw [P435.cl_eq H])

/-- The critical length after a translation. -/
theorem ln_two_move (H : Fl h) (p : ℝ) : ln 2 (chg 2 hWin (affChart 1 p) h) = (ln 2 h).map fun x => (x - p) / 1 := by
  have m : Measurable fun x : ℝ => (x - p) / 1 := (measurable_id.sub_const p).div_const 1
  have H' : Fl (chg 2 hWin (affChart 1 p) h) := H.aff one_pos p
  have k := (P291.cg_chart P432.flat_all H.cg (P432.af_edge one_pos p (I := univ) (J := univ) isOpen_univ fun _ _ => mem_univ _)).2
  rw [ln_cl H', ln_cl H, Measure.map_smul _ m.aemeasurable]
  congr 1
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply m hB]
  refine (k B (subset_univ _) hB).trans (congrArg _ ?_)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    show (1 * y + p - p) / 1 ∈ B
    rwa [one_mul, add_sub_cancel_right, div_one]
  · intro hx
    refine ⟨(x - p) / 1, hx, ?_⟩
    show 1 * ((x - p) / 1) + p = x
    rw [one_mul, div_one, sub_add_cancel]

/-- The closed half-plane is respected. -/
theorem dsk_dil {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 0 ≤ z.im) : dsk (0, Real.log r) z = S04.cayley (z / r) := by
  unfold dsk
  have e : (z - ((0 : ℝ) : ℂ)) * ((Real.exp (-Real.log r) : ℝ) : ℂ) = z / r := by
    rw [Real.exp_neg, Real.exp_log hr, Complex.ofReal_zero, sub_zero, Complex.ofReal_inv, div_eq_mul_inv]
  show S04.cayley (clamp ((z - ((0 : ℝ) : ℂ)) * ((Real.exp (-Real.log r) : ℝ) : ℂ))) = _
  rw [e, clamp_eq]
  rw [Complex.div_ofReal_im]; exact div_nonneg hz hr.le

theorem fin_univ (N : Nice h) (hf : ∀ s, len 2 s h < ⊤) : ln 2 h univ < ⊤ := by
  have := P285.lenM_univ 2 h
  show lenM 2 h univ < ⊤
  rw [this]; exact ENNReal.add_lt_top.2 ⟨hf _, hf _⟩

theorem med_eq (hf : ln 2 h univ < ⊤) : cen 0 (fv (ln 2 h)) = (0, Real.log (medianRadius 2 h)) := by
  unfold cen
  have e : (fun x : ℝ => x - 0) = id := funext fun x => sub_zero x
  rw [e, fv_map measurable_id, Measure.map_id, fv_coe hf]
  rfl

/-- **The state of a bead.** -/
theorem state_geo (B : P435.Bd h) : state 2 h = GeoC 2 0 h (fv (ln 2 h)) (fv (ar 2 h)) := by
  have hr : 0 < medianRadius 2 h := P282.median_pos le_rfl B.mass
  have fL := fin_univ B.nice B.fin
  unfold GeoC Geo
  rw [med_eq fL]
  show S04.diskState 2 (chg 2 quantumStrip Complex.exp (chg 2 hWin (mulChart (medianRadius 2 h : ℂ)) h)) = _
  generalize medianRadius 2 h = r at hr ⊢
  have ea : affChart r 0 = mulChart (r : ℂ) := by funext z; simp [affChart, mulChart]
  have mc : Measurable S04.cayley := P88.measurable_cayley
  have m1 : Measurable (dsk (0, Real.log r)) := (continuous_dsk.comp (continuous_const.prodMk continuous_id)).measurable
  have m2 : Measurable (dskR (0, Real.log r)) := (continuous_dskR.comp (continuous_const.prodMk continuous_id)).measurable
  have mz : Measurable fun z : ℂ => (z - ((0 : ℝ) : ℂ)) / r := (measurable_id.sub_const _).div_const _
  have mx : Measurable fun x : ℝ => x / r := measurable_id.div_const r
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show chg 2 quantumStrip Complex.exp (chg 2 hWin (mulChart (r : ℂ)) h) = chg 2 quantumStrip Complex.exp (chg 2 hWin (affChart (Real.exp (Real.log r)) 0) h)
    rw [Real.exp_log hr, ea]
  · show fv ((S04.stripArea 2 (chg 2 quantumStrip Complex.exp (chg 2 hWin (mulChart (r : ℂ)) h))).map S04.compactify) = (fv (ar 2 h)).map (dsk (0, Real.log r))
    have e1 : (S04.stripArea 2 (chg 2 quantumStrip Complex.exp (chg 2 hWin (mulChart (r : ℂ)) h))).map S04.compactify =
        (ar 2 (chg 2 hWin (mulChart (r : ℂ)) h)).map S04.cayley := (Measure.map_map mc Complex.continuous_exp.measurable).symm
    rw [e1, ← ea, ar_two_aff B.area hr 0, Measure.map_map mc mz, fv_map m1]
    congr 1
    refine Measure.map_congr ?_
    have h0 : ∀ᵐ z ∂ar 2 h, z ∈ points hWin := by
      rw [ar_two B.area.good]; exact mem_ae_iff.2 (P53.criticalChaos_localMeasure h).1
    refine h0.mono fun z hz => ?_
    rw [dsk_dil hr (le_of_lt hz)]
    show S04.cayley ((z - ((0 : ℝ) : ℂ)) / r) = _
    rw [Complex.ofReal_zero, sub_zero]
  · show fv ((S04.stripLength 2 (chg 2 quantumStrip Complex.exp (chg 2 hWin (mulChart (r : ℂ)) h))).map S04.compactify) = (fv (ln 2 h)).map (dskR (0, Real.log r))
    rw [P283.strip_len, show chg 2 hWin Complex.log (chg 2 quantumStrip Complex.exp (chg 2 hWin (mulChart (r : ℂ)) h)) = chg 2 hWin (mulChart (r : ℂ)) h from
      S06P9.ofStrip_toStrip 2 _, P283.disc, show lenM 2 (chg 2 hWin (mulChart (r : ℂ)) h) = (ln 2 h).map fun x => x / r from ln_two_dil B.nice hr,
      Measure.map_map P283.meas_bdm mx, fv_map m2]
    congr 1
    refine Measure.map_congr ?_
    have h0 : ∀ᵐ x ∂ln 2 h, x ≠ 0 := by have := P285.lenM_zero 2 h; simpa [ae_iff] using this
    refine h0.mono fun x hx => ?_
    show S04.compactify (S04.stripBoundary (x / r)) = dsk (0, Real.log r) x
    rw [P98.compactify_boundary (div_ne_zero hx hr.ne'), dsk_dil hr (by simp), Complex.ofReal_div]

theorem unit_top : P291.unit ≠ ⊤ := ENNReal.ofReal_ne_top

theorem dif_two (H : Fl h) (hf : ln 2 h univ < ⊤) : Dif (fv (ln 2 h) : Measure ℝ) := by
  rw [fv_coe hf]
  refine ⟨⟨hf⟩, fun x => ?_, fun O hO hn => ?_⟩
  · rw [ln_cl H, Measure.smul_apply, H.atom, smul_zero]
  · rw [ln_cl H, Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_pos P291.unit_ne (H.full O hO hn).ne'

/-- **The state of the bead with moved opening.** -/
theorem state_move (M : P435.Mv h) {t : ℝ} (h0 : 0 < t) (h1 : t < (len 2 .right h).toReal) :
    state 2 (moveStart 2 .right t h) = Sta 2 (P430.q (S41.bank 2 h .right) t) h := by
  set y := P430.q (S41.bank 2 h .right) t with hy
  have fL := fin_univ M.fl.nice M.fin
  have ey : pointAt 2 .right t h = y := one_mul y
  have hm : moveStart 2 .right t h = chg 2 hWin (affChart 1 y) h := by
    show chg 2 hWin (fun z => z + (pointAt 2 .right t h : ℂ)) h = _
    rw [ey, ← P432.af_add]; rfl
  rw [state_geo (M.move h0 h1).1, hm, ln_two_move M.fl, ar_two_aff M.area one_pos]
  unfold Sta
  have mx : Measurable fun x : ℝ => (x - y) / 1 := (measurable_id.sub_const y).div_const 1
  have mz : Measurable fun z : ℂ => (z - (y : ℂ)) / ((1 : ℝ) : ℂ) := (measurable_id.sub_const _).div_const _
  rw [GeoC_aff one_pos h (dif_two M.fl fL), fv_map mx, fv_map mz]

/-- The state depends continuously on the mark. -/
theorem sta_cont (H : Fl h) (hf : ln 2 h univ < ⊤) : Continuous fun p : ℝ => Sta 2 p h :=
  continuous_iff_seqContinuous.2 fun p p₀ hp => tendsto_geoC tendsto_const_nhds two_ne_zero hp (fun φ => tendsto_const_nhds) (dif_two H hf) tendsto_const_nhds tendsto_const_nhds

variable {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞}

/-- **The marks chosen by length** are the points of the right bank, sampled by length. -/
theorem marks_JJ (M : P435.Mv h) (hχ : Continuous χ) (hG : Continuous G) :
    ∫⁻ t in Ioo 0 (sideLens 2 h).2, χ (t, (sideLens 2 h).2 - t) * G (state 2 (moveStart 2 .right t h)) = JJ χ G 2 h := by
  have fL := fin_univ M.fl.nice M.fin
  set m := S41.bank 2 h .right with hm
  have hmr : m = (ln 2 h).restrict (Ioi 0) := by
    show ((lenM 2 h).map fun x => (1 : ℝ) * x).restrict (Ioi 0) = _
    rw [show (fun x : ℝ => (1 : ℝ) * x) = id from funext one_mul, Measure.map_id]
  have hfm : IsFiniteMeasure m := by rw [hmr]; exact ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono (subset_univ _)).trans_lt fL⟩
  have hat : ∀ x, m {x} = 0 := fun x => P291.bank_atom M.fl.nice .right x
  have eR : (sideLens 2 h).2 = (m (Ioi 0)).toReal := by
    show (len 2 .right h).toReal = _
    rw [P291.len_bank]
    show (m univ).toReal = _
    rw [hmr, Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioi, inter_self]
  set R := (m (Ioi 0)).toReal with hR
  let f : ℝ × ℝ → ℝ≥0∞ := fun p => χ (p.2, R - p.2) * G (Sta 2 p.1 h)
  have mf : Measurable f := (hχ.measurable.comp (measurable_snd.prodMk (measurable_const.sub measurable_snd))).mul
    ((hG.comp (sta_cont M.fl fL)).measurable.comp measurable_fst)
  rw [eR]
  calc _ = ∫⁻ t in Ioo 0 R, f (P430.q m t, t) := setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
        show _ = χ (t, R - t) * G (Sta 2 (P430.q m t) h)
        rw [state_move M ht.1 (by rw [← show (sideLens 2 h).2 = (len 2 .right h).toReal from rfl, eR]; exact ht.2)]
    _ = ∫⁻ c, (if 0 < c then f (c, (m (Ioc 0 c)).toReal) else 0) ∂m := P430.quantile hat mf
    _ = ∫⁻ c in Ioi (0 : ℝ), f (c, (m (Ioc 0 c)).toReal) ∂ln 2 h := by
        rw [hmr]
        exact setLIntegral_congr_fun measurableSet_Ioi fun c hc => ite_eq_left hc
    _ = _ := setLIntegral_congr_fun measurableSet_Ioi fun c hc => by
        have hc : 0 < c := hc
        have e1 : m (Ioc 0 c) = ln 2 h (Ioo 0 c) := by
          rw [hmr, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self]
          have : Ioc 0 c =ᵐ[ln 2 h] Ioo 0 c := by
            have h1 : ln 2 h {c} = 0 := by rw [ln_cl M.fl, Measure.smul_apply, M.fl.atom, smul_zero]
            rw [← Ioo_union_right hc]
            exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 h1)
          exact measure_congr this
        have e2 : m (Ioi 0) = m (Ioc 0 c) + ln 2 h (Ioi c) := by
          have hd : Disjoint (Ioc 0 c) (Ioi c) := disjoint_left.2 fun x h1 h2 => absurd h1.2 (not_le.2 h2)
          rw [← Ioc_union_Ioi_eq_Ioi hc.le]
          refine (measure_union hd measurableSet_Ioi).trans ?_
          congr 1
          rw [hmr, Measure.restrict_apply measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hc.le)]
        have e3 : R - (m (Ioc 0 c)).toReal = (ln 2 h (Ioi c)).toReal := by
          rw [hR, e2, ENNReal.toReal_add (measure_ne_top _ _) ((measure_mono (subset_univ _)).trans_lt fL).ne, add_sub_cancel_left]
        show χ ((m (Ioc 0 c)).toReal, R - (m (Ioc 0 c)).toReal) * G (Sta 2 c h) = _
        rw [e3, e1]; rfl

end CriticalFK.P433

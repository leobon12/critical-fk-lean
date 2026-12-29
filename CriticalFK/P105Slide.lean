import CriticalFK.P105Atoms
import CriticalFK.P105Gauge
import MoT.SRO5A
import MoT.S06P1BShift
import MoT.S08HB

/-! P105: translations of the strip act on the fields; the lift law is an average over translations. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H cayley
open scoped ENNReal NNReal
namespace CriticalFK.P105
open MoT.Anc MoT.Pf.S24_N7
open CriticalFK.S05

variable {γ : ℝ}

theorem slide_slide (u v : ℝ) (h : S04.StripField) : slideF γ u (slideF γ v h) = slideF γ (v + u) h := by
  unfold slideF
  rw [chg_comp γ (S06P9.conf_add v) (S06P9.conf_add u)]
  refine S03S2.chg_congr' γ (fun z _ => ?_) h
  show z + (u : ℂ) + (v : ℂ) = z + ((v + u : ℝ) : ℂ)
  push_cast; ring

/-- Doubly marked half-planes which are the same come from strips which differ by a translation. -/
theorem slide_of_same {h h' : S04.StripField}
    (H : SameSrf γ (halfSrf (chg γ hWin Complex.log h)) (halfSrf (chg γ hWin Complex.log h'))) : ∃ u : ℝ, h' = slideF γ u h := by
  obtain ⟨ψ, hψ', e⟩ := H
  have hψ : ConfOnto ψ hWin hWin := hψ'
  unfold Srf.pull halfSrf at e
  injection e with e0 e1 e2
  have m0 : bdryMark hWin 0 = (bdryMark hWin 0).comap ψ ⊓ 𝓟 (points hWin) := by simpa using congrFun e2 0
  have m1 : inftyMark hWin = (inftyMark hWin).comap ψ ⊓ 𝓟 (points hWin) := by simpa using congrFun e2 1
  have t0 : Tendsto ψ (bdryMark hWin 0) (𝓝 0) := by
    have : Tendsto ψ (bdryMark hWin 0) (bdryMark hWin 0) := by
      conv_lhs => rw [m0]
      exact tendsto_comap.mono_left inf_le_left
    exact this.mono_right inf_le_left
  have t1 : Tendsto ψ (inftyMark hWin) (Bornology.cobounded ℂ) := by
    have : Tendsto ψ (inftyMark hWin) (inftyMark hWin) := by
      conv_lhs => rw [m1]
      exact tendsto_comap.mono_left inf_le_left
    exact this.mono_right inf_le_left
  obtain ⟨a, ha, E⟩ := SRO5.half_auto hψ t0 t1
  refine ⟨Real.log a, ?_⟩
  have e3 : chg γ hWin Complex.log h' = chg γ hWin ψ (chg γ hWin Complex.log h) := e1
  have hle : Conf (Complex.log ∘ Complex.exp) quantumStrip quantumStrip := S06P9.conf_log.comp S06O2.conf_exp
  have hid : EqOn (Complex.log ∘ Complex.exp) id (points quantumStrip) := fun z hz => by
    have := P106.mem_strip.1 hz
    exact Complex.log_exp (by linarith [Real.pi_pos]) this.2.le
  have e4 : ∀ k : S04.StripField, chg γ quantumStrip Complex.exp (chg γ hWin Complex.log k) = k := fun k => by
    rw [chg_comp γ S06P9.conf_log S06O2.conf_exp, S03S2.chg_congr' γ hid, S06P1B.chg_id_restrict γ le_rfl]
    exact S08H.rest_self k
  rw [← e4 h', e3, chg_comp γ hψ.conf S06O2.conf_exp, chg_comp γ S06P9.conf_log (hψ.conf.comp S06O2.conf_exp)]
  refine S03S2.chg_congr' γ (fun z hz => ?_) h
  have hz' : Complex.exp z ∈ points hWin := S06O2.conf_exp.maps hz
  show Complex.log (ψ (Complex.exp z)) = z + (Real.log a : ℂ)
  rw [E hz']
  show Complex.log ((a : ℂ) * Complex.exp z) = _
  rw [Complex.log_ofReal_mul ha (Complex.exp_ne_zero z), show Complex.log (Complex.exp z) = z from hid hz, add_comm]

theorem wedge_inv {F : S04.StripField → ℝ≥0∞} (h : ∀ u k, F (slideF γ u k) = F k) : WedgeInvariant γ F := by
  intro k k' H
  obtain ⟨u, rfl⟩ := slide_of_same H
  exact (h u k).symm

/-- The translation of a lift is the translation of its field. -/
theorem lift_slide (u : ℝ) (l : Lift) : liftField (translateLift u l) = slideF γ u (liftField l) := by
  have hc := S06P9.conf_add u
  have hd := S04L4.conf_dil Lat.strip u
  have he := S06O2.conf_exp
  have k1 : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points quantumStrip) := continuousOn_const
  have k2 : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points hWin) := continuousOn_const
  unfold slideF
  rw [S03S2.chg_eq γ hc, S06P1B.corr_add, show liftField l = S03F1.comp quantumStrip Complex.exp l.2 + regular quantumStrip (fun z => l.1 z.re) from rfl,
    S03S2.comp_add hc _ (cont_re l.1).continuousOn, add_assoc]
  have r0 : regular quantumStrip (fun _ : ℂ => (0 : ℝ)) = 0 := by
    refine S03S2.fext fun φ => ?_
    rw [S03S2.reg_apply (S03S2.loc_cont continuousOn_const)]
    simp
  rw [r0, add_zero]
  show S03F1.comp quantumStrip Complex.exp (S03F1.comp hWin (mulChart (Real.exp u)) l.2) + regular quantumStrip (fun z => l.1 (z.re + u)) = _
  congr 1
  · unfold S03F1.comp
    rw [Lib.N4_6FieldCompose.pullAdd_comp hd.diff hd.inj hd.maps k2 he.diff he.inj he.maps k1,
      Lib.N4_6FieldCompose.pullAdd_comp he.diff he.inj he.maps k1 hc.diff hc.inj hc.maps k1]
    refine Lib.N21_2Fin.pullAdd_congr_window _ (fun z _ => ?_) fun _ _ => rfl
    show ((Real.exp u : ℝ) : ℂ) * Complex.exp z = Complex.exp (z + u)
    rw [Complex.exp_add, Complex.ofReal_exp, mul_comm]

theorem meas_slide (γ : ℝ) : Measurable fun p : S04.StripField × ℝ => slideF γ p.2 p.1 :=
  MoT.S05M6.measurable_chg_family γ (U := quantumStrip) (V := quantumStrip) (F := fun (u : ℝ) (z : ℂ) => z + (u : ℂ))
    (fun u => S06P9.conf_add u) fun z _ => by fun_prop

/-- The law of the lift field. -/
def lawS (γ : ℝ) : Measure S04.StripField := (S05.sigmaW γ).map liftField

/-- **The law of the lift field is the average of the wedge over all translations.** -/
theorem lawS_eq (hγ : S05.Subcritical γ) :
    lawS γ = ENNReal.ofReal (S05.drift γ) • ((wedgeFieldLaw γ).prod volume).map fun p => slideF γ p.2 p.1 := by
  have ha := drift_pos hγ
  unfold lawS
  rw [← wedge_field hγ, sigmaW_eq]
  have h1 : MeasurePreserving (fun p : C(ℝ, ℝ) × ℝ => shiftC p.2 p.1) ((up (S05.drift γ)).prod volume)
      (((up (S05.drift γ)).prod volume).map fun p => shiftC p.2 p.1) := ⟨meas_shiftP, rfl⟩
  have h2 := mp_lat h1 (τ := fun p => p.2) measurable_snd
  rw [radW_eq ha, Measure.prod_smul_left, Measure.map_smul _ meas_liftField.aemeasurable, ← h2.map_eq,
    Measure.map_map meas_liftField h2.measurable]
  congr 1
  have h3 := S04B2.mp_rearr (up (S05.drift γ)) latLaw (volume : Measure ℝ)
  have h4 : (((up (S05.drift γ)).prod latLaw).map liftField).prod (volume : Measure ℝ) =
      (((up (S05.drift γ)).prod latLaw).prod volume).map (Prod.map liftField id) := by
    have := Measure.map_prod_map ((up (S05.drift γ)).prod latLaw) (volume : Measure ℝ) meas_liftField measurable_id
    rwa [Measure.map_id] at this
  rw [h4, Measure.map_map (meas_slide γ) (meas_liftField.prodMap measurable_id), ← h3.map_eq,
    Measure.map_map (meas_liftField.comp h2.measurable) h3.measurable]
  congr 1
  funext p
  exact lift_slide p.2 p.1

theorem exists_test : ∃ φ : Test quantumStrip, ∫ z, φ z ≠ 0 := by
  let β : ContDiffBump (Complex.I : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, ?_⟩, ?_⟩
  · rw [β.tsupport_normed_eq]
    intro z hz
    refine P106.mem_strip.2 ?_
    have h1 : ‖z - Complex.I‖ ≤ 1 / 2 := by rw [← dist_eq_norm]; exact hz
    have h2 := abs_le.1 ((Complex.abs_im_le_norm (z - Complex.I)).trans h1)
    simp only [Complex.sub_im, Complex.I_im] at h2
    constructor <;> linarith [Real.pi_gt_three, h2.1, h2.2]
  · exact (show ∫ z, β.normed volume z = 1 from β.integral_normed).trans_ne one_ne_zero

theorem line_finite {I : ℝ} (hI : I ≠ 0) (n : ℕ) (G : ℝ) : volume {x : ℝ | |x * I + G| ≤ n} = ENNReal.ofReal (2 * n / |I|) := by
  have h0 := abs_pos.2 hI
  have e : {x : ℝ | |x * I + G| ≤ n} = Metric.closedBall (-G / I) (n / |I|) := by
    ext x
    rw [Metric.mem_closedBall, Real.dist_eq, le_div_iff₀ h0, ← abs_mul]
    show |x * I + G| ≤ n ↔ _
    rw [show (x - -G / I) * I = x * I + G by field_simp; ring]
  rw [e, Real.volume_closedBall]
  congr 1; ring

/-- The law of the lift field is σ-finite: the pairing with one test function is spread like Lebesgue measure. -/
instance sigmaFinite_lawS (γ : ℝ) : SigmaFinite (lawS γ) := by
  obtain ⟨φ, hφ⟩ := exists_test
  have hP : IsProbabilityMeasure latLaw := (S03F3.gauss_self S03F3.exists_latH).1
  have hm : ∀ n : ℕ, MeasurableSet {h : S04.StripField | |h φ| ≤ n} := fun n =>
    measurableSet_le (S03A10B.meas_app φ).abs measurable_const
  refine ⟨⟨⟨fun n => {h | |h φ| ≤ n}, fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · have hm2 : MeasurableSet (liftField ⁻¹' {h | |h φ| ≤ n}) := meas_liftField (hm n)
    unfold lawS
    rw [Measure.map_apply meas_liftField (hm n), sigmaW_eq, Measure.prod_apply_symm hm2]
    have k : ∀ Y : HField, radW (S05.drift γ) ((fun X => (X, Y)) ⁻¹' (liftField ⁻¹' {h | |h φ| ≤ n})) = ENNReal.ofReal (2 * n / |∫ z, φ z|) := fun Y => by
      have hm3 : MeasurableSet ((fun X : C(ℝ, ℝ) => (X, Y)) ⁻¹' (liftField ⁻¹' {h | |h φ| ≤ n})) := measurable_prodMk_right hm2
      rw [radW, Measure.map_apply (meas_chi _) hm3, Measure.prod_apply_symm ((meas_chi _) hm3)]
      have k2 : ∀ w : C(ℝ, ℝ), volume ((fun x : ℝ => (x, w)) ⁻¹' (chi (lin (S05.drift γ)) ⁻¹' ((fun X : C(ℝ, ℝ) => (X, Y)) ⁻¹' (liftField ⁻¹' {h | |h φ| ≤ n})))) =
          ENNReal.ofReal (2 * n / |∫ z, φ z|) := fun w => by
        rw [← line_finite hφ n (S03F1.comp quantumStrip Complex.exp Y φ + ∫ z, chi (lin (S05.drift γ)) (0, w) z.re * φ z)]
        congr 1
        ext x
        show |liftField (chi (lin (S05.drift γ)) (x, w), Y) φ| ≤ n ↔ |x * (∫ z, φ z) + (S03F1.comp quantumStrip Complex.exp Y φ + ∫ z, chi (lin (S05.drift γ)) (0, w) z.re * φ z)| ≤ n
        rw [liftField_apply]
        have h1 : Integrable fun z => chi (lin (S05.drift γ)) (0, w) z.re * φ z := S03S2.int_test (S03S2.loc_cont (cont_re _).continuousOn) φ
        have h2 : Integrable fun z => x * φ z := S03S2.int_test (g := fun _ => x) (S03S2.loc_cont continuousOn_const) φ
        have e : ∫ z : ℂ, chi (lin (S05.drift γ)) (x, w) z.re * φ z = x * (∫ z, φ z) + ∫ z, chi (lin (S05.drift γ)) (0, w) z.re * φ z := by
          rw [← integral_const_mul, ← integral_add h2 h1]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          show (x + √2 * w z.re + _) * φ z = x * φ z + (0 + √2 * w z.re + _) * φ z
          ring
        rw [e, show S03F1.comp quantumStrip Complex.exp Y φ + (x * (∫ z, φ z) + ∫ z, chi (lin (S05.drift γ)) (0, w) z.re * φ z) =
          x * (∫ z, φ z) + (S03F1.comp quantumStrip Complex.exp Y φ + ∫ z, chi (lin (S05.drift γ)) (0, w) z.re * φ z) by ring]
      rw [lintegral_congr k2, lintegral_const]
      have : IsProbabilityMeasure muW := inferInstance
      rw [measure_univ, mul_one]
    rw [lintegral_congr k, lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  · refine eq_univ_of_forall fun h => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge |h φ|
    exact mem_iUnion.2 ⟨n, hn⟩

end CriticalFK.P105

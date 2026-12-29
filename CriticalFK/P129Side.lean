import CriticalFK.P129LatMom
import CriticalFK.P129StripMass
import CriticalFK.P129Chart
import CriticalFK.P126CovB
import CriticalFK.P124Proxy

/-! The sides of the strip which are holomorphic charts of the small half disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.S04

/-- The weight matters only on the window. -/
theorem wdist_congr {U : Set ℂ} {D : ℂ → ℂ → ℝ≥0∞} {w w' : ℂ → ℝ≥0∞} (h : EqOn w w' U) :
    weightedDistance U D w = weightedDistance U D w' := by
  funext x y
  unfold weightedDistance
  refine iInf_congr fun p => iInf_congr fun _ => iInf_congr fun _ => ?_
  unfold weightedLength
  refine iSup_congr fun n => iSup_congr fun t => iSup_congr fun ht => iSup_congr fun h0 => iSup_congr fun hn =>
    Finset.sum_congr rfl fun i hi => ?_
  congr 1
  refine iInf_congr fun u => iInf_congr fun hu => h (p.2 u ⟨?_, ?_⟩)
  · exact (h0.symm.le.trans (ht (Nat.zero_le i))).trans hu.1
  · exact hu.2.trans ((ht (Finset.mem_range.1 hi)).trans hn.le)

/-- The logarithm of the weight of the strip. -/
def lw (γ : ℝ) (z : ℂ) : ℝ := Real.log 2 * (xi0 * (Q0 - 2)) + Real.log (stripRadius z) * -chargeWeight γ

theorem radius_pos {z : ℂ} (hz : z ∈ points quantumStrip) : 0 < stripRadius z := by
  have := P130.mem_strip.1 hz
  exact lt_min one_pos (lt_min this.1 (by linarith [this.2]))

theorem radius_cont : Continuous stripRadius := by unfold stripRadius; fun_prop

theorem ex_lw (γ : ℝ) {z : ℂ} (hz : 0 < stripRadius z) : P126.ex (lw γ z) = upperWeight γ z := by
  unfold P126.ex lw upperWeight
  rw [Real.exp_add, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hz]

theorem lw_cont (γ : ℝ) : ContinuousOn (lw γ) (points quantumStrip) :=
  continuousOn_const.add ((radius_cont.continuousOn.log fun _ hz => (radius_pos hz).ne').mul continuousOn_const)

theorem strip_lat : LocGFF quantumStrip (latLaw.map (S03F1.comp quantumStrip Complex.exp)) := by
  have h := P130.loc_lat
  rwa [show P130.lat = S03F1.comp quantumStrip Complex.exp ∘ Prod.snd from rfl,
    ← Measure.map_map (S03F1.measurable_comp S06O2.conf_exp) measurable_snd, snd_law] at h

section Chart
variable {A σ : ℝ} {c : ℂ → ℂ} {c0 : ℂ}

theorem chart_conf (hσ : σ * σ = 1) (hc : ∀ z, c z = σ * z + c0) (hS : MapsTo c (points Vw) (points quantumStrip)) :
    Conf c Vw quantumStrip := by
  have hσ0 : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h => by simp [h] at hσ
  have e : c = fun z => σ * z + c0 := funext hc
  refine ⟨by rw [e]; fun_prop, fun z _ w _ h => ?_, hS⟩
  rw [hc, hc] at h
  exact mul_left_cancel₀ hσ0 (add_right_cancel h)

theorem chart_deriv (hσ : σ * σ = 1) (hc : ∀ z, c z = σ * z + c0) (z : ℂ) : Real.log ‖deriv c z‖ = 0 := by
  have e : c = fun z => σ * z + c0 := funext hc
  have h1 : HasDerivAt c σ z := by
    rw [e]; simpa using ((hasDerivAt_id z).const_mul (σ : ℂ)).add_const c0
  rw [h1.deriv, Complex.norm_real, Real.norm_eq_abs]
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> simp

theorem chart_field (γ : ℝ) (hσ : σ * σ = 1) (hc : ∀ z, c z = σ * z + c0) (hS : MapsTo c (points Vw) (points quantumStrip))
    (he : ∀ z, Complex.exp (c z) = ec A σ z) (h : HField) :
    chg γ Vw c (S03F1.comp quantumStrip Complex.exp h) = S03F1.comp Vw (ec A σ) h := by
  have h1 := chart_conf hσ hc hS
  have h2 := S06O2.conf_exp
  unfold chg S03F1.comp
  rw [Lib.N4_6FieldCompose.pullAdd_comp h2.diff h2.inj h2.maps continuousOn_const h1.diff h1.inj h1.maps (h1.corr_cont γ) h]
  refine Lib.N21_2Fin.pullAdd_congr_window h (fun z _ => he z) fun z _ => ?_
  simp only [corr, chart_deriv hσ hc, mul_zero, add_zero]

/-- **The metric of a side.** -/
theorem side_metric (γ : ℝ) (hσ : σ * σ = 1) (hc : ∀ z, c z = σ * z + c0) (hS : MapsTo c (points Vw) (points quantumStrip))
    (he : ∀ z, Complex.exp (c z) = ec A σ z) (hs : 0 < A * σ) (hr : ∀ z ∈ points Vw, stripRadius (c z) = min 1 z.im) :
    ∀ᵐ h ∂latLaw, Below (points Vw) 1
      (fun x y => weightedDistance (points quantumStrip) (localProxy quantumStrip (S03F1.comp quantumStrip Complex.exp h)) (upperWeight γ) (c x) (c y))
      (wP Vw (mWt γ) (S03F1.comp Vw (ec A σ) h)) := by
  have hV := P124.localProxy_version
  have hf := chart_conf hσ hc hS
  have mc := S03F1.measurable_comp S06O2.conf_exp
  have mz := S03F1.measurable_comp (ec_conf hs hσ)
  have i1 := ae_of_ae_map mc.aemeasurable (P126.fixed_map P124.normalizedProxy hV hf γ strip_lat)
  have i2 := ae_of_ae_map mc.aemeasurable (hV.2.1 _ _ strip_lat strip_connected)
  have i3 := ae_of_ae_map mz.aemeasurable (hV.2.1 _ _ (comp_local hs hσ S03S2.loc_latH S03S2.edge_latH).1 Vw_conn)
  filter_upwards [i1, i2, i3] with h i1 i2 i3
  rw [chart_field γ hσ hc hS he h] at i1
  have b := below_chart i3 i2 Vw.isOpen quantumStrip.isOpen hf.diff.continuousOn hS (e := fun _ => 0) continuousOn_const
    (fun z hz => by have := i1 z hz; rwa [chart_deriv hσ hc, mul_zero] at this) (lw_cont γ)
  have e1 : weightedDistance (points quantumStrip) (localProxy quantumStrip (S03F1.comp quantumStrip Complex.exp h)) (fun x => P126.ex (lw γ x)) =
      weightedDistance (points quantumStrip) (localProxy quantumStrip (S03F1.comp quantumStrip Complex.exp h)) (upperWeight γ) :=
    wdist_congr fun z hz => ex_lw γ (radius_pos hz)
  have e2 : weightedDistance (points Vw) (localProxy Vw (S03F1.comp Vw (ec A σ) h)) (fun x => P126.ex (0 + lw γ (c x))) =
      wP Vw (mWt γ) (S03F1.comp Vw (ec A σ) h) :=
    wdist_congr fun z hz => by
      show P126.ex (0 + lw γ (c z)) = mWt γ z
      rw [zero_add, ex_lw γ (radius_pos (hS hz)), upperWeight, hr z hz, mWt]
  rw [e1, e2] at b
  exact b

end Chart

/-! ### The masses -/

/-- The field of the half-plane which belongs to the lateral field of the strip. -/
def Hf (γ : ℝ) (h : HField) : HField := chg γ hWin Complex.log (S03F1.comp quantumStrip Complex.exp h)

theorem Hf_meas (γ : ℝ) : Measurable (Hf γ) := (measurable_chg γ S06P9.conf_log).comp (S03F1.measurable_comp S06O2.conf_exp)

theorem Hf_law (γ : ℝ) : LocGFFEdge hWin {0}ᶜ (latLaw.map (Hf γ)) := by
  have h := lat_law γ
  rwa [show (fun ω : StripNoise => chg γ hWin Complex.log (P130.lat ω)) = Hf γ ∘ Prod.snd from rfl,
    ← Measure.map_map (Hf_meas γ) measurable_snd, snd_law] at h

theorem Hf_chart (γ : ℝ) {A σ : ℝ} (hs : 0 < A * σ) (hσ : σ * σ = 1) (h : HField) :
    chg γ Vw (ec A σ) (Hf γ h) = S03F1.comp Vw (ec A σ) h := by
  have h1 := ec_conf hs hσ
  have h2 := S06O2.conf_exp
  have h3 := S06P9.conf_log
  have h4 : Conf (Complex.exp ∘ Complex.log) hWin hWin := h2.comp h3
  have hne : ∀ z ∈ points hWin, z ≠ 0 := fun z hz => S03S2.half_nz hz
  have hcc : ContinuousOn (fun z => 0 + corr γ Complex.log z) (points hWin) := continuousOn_const.add (h3.corr_cont γ)
  unfold Hf chg S03F1.comp
  rw [Lib.N4_6FieldCompose.pullAdd_comp h2.diff h2.inj h2.maps continuousOn_const h3.diff h3.inj h3.maps (h3.corr_cont γ) h,
    Lib.N4_6FieldCompose.pullAdd_comp h4.diff h4.inj h4.maps hcc h1.diff h1.inj h1.maps
      (h1.corr_cont γ) h]
  refine Lib.N21_2Fin.pullAdd_congr_window h (fun z hz => Complex.exp_log (hne _ (h1.maps hz))) fun z hz => ?_
  have hz0 : ‖ec A σ z‖ ≠ 0 := norm_ne_zero_iff.2 (hne _ (h1.maps hz))
  have d1 : deriv Complex.log (ec A σ z) = (ec A σ z)⁻¹ := (Complex.hasDerivAt_log (Or.inr (h1.maps hz).ne')).deriv
  have hn : ‖(σ : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> simp
  simp only [corr, d1, ec_deriv, norm_inv, norm_mul, hn, one_mul, Real.log_inv]
  ring

/-- **The mass of a side.** -/
theorem side_mass (hcov : U4_3_critical_covariance) {γ : ℝ} (hγ : Subcritical γ ∨ γ = 2) {A σ : ℝ} (hs : 0 < A * σ) (hσ : σ * σ = 1) :
    ∀ᵐ h ∂latLaw, ∀ a b : ℝ, -1 ≤ a → b ≤ 2 → boundaryInitial γ Jw (S03F1.comp Vw (ec A σ) h) (Ioo a b) =
      boundaryInitial γ {0}ᶜ (Hf γ h) ((fun x => A * Real.exp (σ * x)) '' Ioo a b) := by
  have hP : IsProbabilityMeasure (latLaw.map (Hf γ)) := (Measure.isProbabilityMeasure_map_iff (Hf_meas γ).aemeasurable).2 inferInstance
  have h1 := ae_of_ae_map (Hf_meas γ).aemeasurable
    (edge_cov hγ hcov S08L.flat_zero (ecCollar hs hσ) (ecCollar_meas hs hσ) hP (Hf_law γ))
  filter_upwards [h1] with h h1 a b ha hb
  have := h1 (Ioo a b) (Ioo_subset_Ioo (by linarith) (by linarith)) measurableSet_Ioo
  rwa [show (ecCollar hs hσ).map = ec A σ from rfl, Hf_chart γ hs hσ h] at this

theorem side_meas (k : ℤ) (r : Bool) : Measurable fun z : ℂ => if r then z.re - (k : ℝ) else (k : ℝ) - z.re := by
  cases r
  · simp only [Bool.false_eq_true, ite_false]; exact measurable_const.sub Complex.measurable_re
  · simp only [ite_true]; exact Complex.measurable_re.sub measurable_const

/-- The mass of a side as a mass of the half-plane. -/
theorem lateral_eq (γ : ℝ) (h : HField) (k : ℤ) (u r : Bool) (a b : ℝ) :
    lateralBoundary γ h k u r (Ioo a b) = boundaryInitial γ {0}ᶜ (Hf γ h)
      (stripBoundary ⁻¹' {z | z.im = (if u then Real.pi else 0) ∧ (if r then z.re - k else k - z.re) ∈ Ioo a b}) := by
  have m1 := side_meas k r
  have m2 : MeasurableSet {z : ℂ | z.im = if u then Real.pi else 0} := Complex.measurable_im (measurableSet_singleton _)
  have m3 : MeasurableSet ((fun z : ℂ => if r then z.re - (k : ℝ) else (k : ℝ) - z.re) ⁻¹' Ioo a b) := m1 measurableSet_Ioo
  show ((stripLengthInitial γ (S03F1.comp quantumStrip Complex.exp h)).restrict {z | z.im = if u then Real.pi else 0}).map
    (fun z : ℂ => if r then z.re - (k : ℝ) else (k : ℝ) - z.re) (Ioo a b) = _
  rw [Measure.map_apply m1 measurableSet_Ioo, Measure.restrict_apply m3, length_eq,
    Measure.map_apply P90.measurable_stripBoundary (m3.inter m2)]
  congr 1
  ext y
  exact and_comm

/-! ### The two sides -/

theorem alpha_nonneg {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 ≤ θ) : 0 ≤ alpha γ θ := by
  have := gamma0_spec.2.2.1.le
  unfold alpha S06.beta; positivity

theorem side_le (hcov : U4_3_critical_covariance) {γ θ : ℝ} (hγ : Subcritical γ ∨ γ = 2) (hγ0 : 0 < γ) (hθ : 0 ≤ θ) (k : ℤ) {u r : Bool}
    (hur : u = !r) : ∃ (A σ : ℝ) (_ : 0 < A * σ) (_ : σ * σ = 1), ∀ᵐ h ∂latLaw,
      slabMajorant γ θ (lateralProxy γ h k u r) (lateralBoundary γ h k u r) ≤ tS γ θ (S03F1.comp Vw (ec A σ) h) := by
  have hk := Real.exp_pos (k : ℝ)
  have hpi := Real.pi_gt_three
  have fin : ∀ (A σ : ℝ) (hs : 0 < A * σ) (hσ : σ * σ = 1),
      (∀ᵐ h ∂latLaw, Below (points Vw) 1 (lateralProxy γ h k u r) (wP Vw (mWt γ) (S03F1.comp Vw (ec A σ) h))) →
      (∀ a b x : ℝ, x ∈ Ioo a b → A * Real.exp (σ * x) ∈ stripBoundary ⁻¹'
        {z | z.im = (if u then Real.pi else 0) ∧ (if r then z.re - k else k - z.re) ∈ Ioo a b}) →
      ∀ᵐ h ∂latLaw, slabMajorant γ θ (lateralProxy γ h k u r) (lateralBoundary γ h k u r) ≤ tS γ θ (S03F1.comp Vw (ec A σ) h) := by
    intro A σ hs hσ hb hm
    filter_upwards [hb, side_mass hcov hγ hs hσ] with h h1 h2
    rw [← slabIn_coarseBox]
    refine (slabIn_anti Bx_coarse γ θ _).trans ?_
    have := slabIn_le (alpha_nonneg hγ0 hθ) h1 one_ne_zero ENNReal.one_ne_top Bx_readsV (m := lateralBoundary γ h k u r) one_ne_zero ENNReal.one_ne_top
      (m' := boundaryInitial γ Jw (S03F1.comp Vw (ec A σ) h)) fun a b ha _ hb => by
        rw [one_mul, h2 a b ha hb, lateral_eq]
        refine measure_mono ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hm a b x hx
    rwa [ENNReal.one_rpow, one_mul, one_mul] at this
  cases r
  · -- the upper side toward the left end
    simp only [Bool.not_false] at hur
    subst hur
    have hs : 0 < -Real.exp k * (-1 : ℝ) := by linarith
    refine ⟨-Real.exp k, -1, hs, by norm_num, fin _ _ hs (by norm_num) ?_ fun a b x hx => ?_⟩
    · have hc : ∀ z, orient k true false z = ((-1 : ℝ) : ℂ) * z + ((k : ℂ) + (Real.pi : ℂ) * Complex.I) := fun z => by
        apply Complex.ext <;> simp [orient] <;> ring
      refine side_metric γ (c := orient k true false) (by norm_num) hc (fun z hz => ?_) (fun z => ?_) hs fun z hz => ?_
      · have := Vw_im hz
        refine P130.mem_strip.2 ?_
        rw [show (orient k true false z).im = Real.pi - z.im by simp [orient]]
        constructor <;> linarith
      · rw [hc, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, ec]
        push_cast; ring
      · have := Vw_im hz
        rw [stripRadius, show (orient k true false z).im = Real.pi - z.im by simp [orient], sub_sub_cancel]
        rw [min_comm (Real.pi - z.im), ← min_assoc, min_eq_left]
        exact (min_le_left _ _).trans (by linarith)
    · have hy : -Real.exp k * Real.exp (-1 * x) = -Real.exp (k - x) := by rw [neg_mul, ← Real.exp_add]; congr 2; ring
      rw [mem_preimage, hy]
      have e : stripBoundary (-Real.exp (k - x)) = ((k - x : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
        unfold stripBoundary
        rw [ite_eq_left (neg_lt_zero.2 (Real.exp_pos _)), abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp]
      rw [e]
      refine ⟨by simp, ?_⟩
      simpa using hx
  · -- the lower side toward the right end
    simp only [Bool.not_true] at hur
    subst hur
    have hs : 0 < Real.exp k * (1 : ℝ) := by linarith
    refine ⟨Real.exp k, 1, hs, by norm_num, fin _ _ hs (by norm_num) ?_ fun a b x hx => ?_⟩
    · have hc : ∀ z, orient k false true z = ((1 : ℝ) : ℂ) * z + (k : ℂ) := fun z => by
        apply Complex.ext <;> simp [orient]; ring
      refine side_metric γ (c := orient k false true) (by norm_num) hc (fun z hz => ?_) (fun z => ?_) hs fun z hz => ?_
      · have := Vw_im hz
        refine P130.mem_strip.2 ?_
        rw [show (orient k false true z).im = z.im by simp [orient]]
        constructor <;> linarith
      · rw [hc, Complex.exp_add, ec]
        push_cast; ring
      · have := Vw_im hz
        rw [stripRadius, show (orient k false true z).im = z.im by simp [orient]]
        rw [← min_assoc, min_eq_left]
        exact (min_le_left _ _).trans (by linarith)
    · have hy : Real.exp k * Real.exp (1 * x) = Real.exp (k + x) := by rw [← Real.exp_add]; congr 1; ring
      rw [mem_preimage, hy]
      have e : stripBoundary (Real.exp (k + x)) = ((k + x : ℝ) : ℂ) := by
        unfold stripBoundary
        rw [ite_eq_right (not_lt.2 (Real.exp_pos _).le), abs_of_pos (Real.exp_pos _), Real.log_exp, add_zero]
      rw [e]
      refine ⟨by simp, ?_⟩
      simpa using hx

end CriticalFK.P129

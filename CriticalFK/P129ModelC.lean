import CriticalFK.P129CoarseP
import CriticalFK.P125Aem
import CriticalFK.P121Analytic
import CriticalFK.P88Canon

/-! The coarse costs of the pinned model, uniformly in the charge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.S04

/-- The weight of the model. -/
def mWt (γ : ℝ) (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (xi0 * (Q0 - 2)) * (min 1 z.im) ^ (-chargeWeight γ))

theorem mWt_cont (γ : ℝ) : ContinuousOn (mWt γ) (points hWin) :=
  ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
    (ContinuousOn.rpow_const (by fun_prop) fun z hz => Or.inl (lt_min one_pos hz).ne'))

theorem model_eq (γ : ℝ) (h : PlaneField) : modelProxy γ h = wP hWin (mWt γ) (restrictField hWin h) := rfl

/-- The bound of the weight away from the edge. -/
def mTop : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (xi0 * (Q0 - 2)) * 30)

theorem mTop_ne_zero : mTop ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
theorem mTop_ne_top : mTop ≠ ⊤ := ENNReal.ofReal_ne_top

theorem mWt_le {γ : ℝ} (hγ : γ ∈ Ioc gamma0 (2 : ℝ)) {z : ℂ} (hz : 1 / 30 < z.im) : mWt γ z ≤ mTop := by
  have h0 := P121.chargeWeight_nonneg hγ
  have h1 : chargeWeight γ ≤ 1 := by
    have h2 := P121.chargeWeight_le hγ
    have h3 := gamma0_spec
    nlinarith [h3.2.2.1, h3.2.2.2]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hm : (1 / 30 : ℝ) ≤ min 1 z.im := le_min (by norm_num) hz.le
  calc (min 1 z.im) ^ (-chargeWeight γ) ≤ (1 / 30 : ℝ) ^ (-chargeWeight γ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hm (by linarith)
    _ ≤ (1 / 30 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    _ = 30 := by rw [Real.rpow_neg_one]; norm_num

theorem coarse_model : ∀ᵐ h ∂pinnedLaw, ∀ γ ∈ Ioc gamma0 (2 : ℝ),
    coarseIn Bx (modelProxy γ h) ≤ mTop * cT (restrictField W0 h) := by
  have hr := Lib.N2_3R.measurable_restrictField (U := (⊤ : Window)) (V := hWin) (fun _ _ => mem_univ _)
  have hr' := Lib.N2_3R.measurable_restrictField (U := (⊤ : Window)) (V := W0) (fun _ _ => mem_univ _)
  have hV := P124.localProxy_version
  have i1 := ae_of_ae_map hr.aemeasurable (hV.2.1 hWin _ pinned_loc half_connected)
  have i2 := ae_of_ae_map hr.aemeasurable (hV.2.2 hWin W0 W0_half _ pinned_loc)
  have i3 := ae_of_ae_map hr'.aemeasurable (hV.2.1 W0 _ pinned_W0 W0_conn)
  filter_upwards [i1, i2, i3] with h i1 i2 i3 γ hγ
  refine Below.coarse0 (fun q => ?_) mTop_ne_zero mTop_ne_top
  let q' : InteriorPath (points hWin) := ⟨q.1, fun t ht => W0_half (q.2 t ht)⟩
  have e1 := length_weighted i1 hWin.isOpen (mWt_cont γ) q'
  have e2 := length_weighted i3 W0.isOpen (w := fun _ => 1) continuousOn_const q
  have e3 := i2 q
  rw [S03S2.rest_rest W0_half (fun _ _ => mem_univ _) h] at e3
  have e4 := le_weightedLength_piece (localProxy W0 (restrictField W0 h)) (fun _ => 1) q.1 (b := 1) (by norm_num)
  calc length (modelProxy γ h) q.1 0 1 = weightedLength (localProxy hWin (restrictField hWin h)) (mWt γ) q.1 := e1
    _ ≤ mTop * length (localProxy hWin (restrictField hWin h)) q.1 0 1 :=
        weightedLength_le_length fun t ht => mWt_le hγ (q.2 t ht).1
    _ = mTop * length (localProxy W0 (restrictField W0 h)) q.1 0 1 := by rw [e3]
    _ ≤ mTop * length (wP W0 (fun _ => 1) (restrictField W0 h)) q.1 0 1 := by
        refine mul_le_mul_right ?_ _
        refine le_trans ?_ (e4.trans e2.symm.le)
        refine le_mul_of_one_le_left zero_le ?_
        exact le_iInf fun _ => le_iInf fun _ => le_rfl

/-- **Uniform moments of the coarse costs of the model.** -/
theorem coarse_moment {p : ℝ} (hp : 0 < p) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ γ ∈ Ioc gamma0 (2 : ℝ),
    ∫⁻ h, coarseIn Bx (modelProxy γ h) ^ p ∂pinnedLaw ≤ C := by
  refine ⟨mTop ^ p * ∫⁻ h, cT (restrictField W0 h) ^ p ∂pinnedLaw,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le mTop_ne_top) (cT_pinned hp), fun γ hγ => ?_⟩
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le mTop_ne_top)]
  refine lintegral_mono_ae ?_
  filter_upwards [coarse_model] with h hh
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  exact ENNReal.rpow_le_rpow (hh γ hγ) hp.le

theorem Bx_reads : Reads (points hWin) Bx :=
  (reads_V Bx_V).mono fun _ hz => hz.1

theorem flat_all : FlatEdge hWin univ := P128.flat_univ

/-- Measurability of the mass of an interval. -/
theorem mass_meas (γ a b : ℝ) : Measurable fun h : PlaneField => modelBoundary γ h (Ioo a b) :=
  (Measure.measurable_coe measurableSet_Ioo).comp ((P88.measurable_boundaryInitial γ flat_all).comp
    (Lib.N2_3R.measurable_restrictField fun _ _ => mem_univ _))

theorem model_facts (γ : ℝ) : (∀ x y, AEMeasurable (fun h => modelProxy γ h x y) pinnedLaw) ∧
    ∀ᵐ h ∂pinnedLaw, InteriorMetric (points hWin) (localProxy hWin (restrictField hWin h)) ∧
      ContinuousOn (fun q : ℂ × ℂ => modelProxy γ h q.1 q.2) ((hWin : Set ℂ) ×ˢ (hWin : Set ℂ)) := by
  have := P128.pinned_gauss.prob
  exact wP_facts half_connected (mWt_cont γ) (fun _ _ => ENNReal.ofReal_ne_top)
    (Lib.N2_3R.measurable_restrictField fun _ _ => mem_univ _) pinned_loc

theorem model_aem {B : Set ℂ} (hB : IsOpen B) (hR : Reads (points hWin) B) (γ θ : ℝ) :
    AEMeasurable (fun h => slabIn B γ θ (modelProxy γ h) (modelBoundary γ h)) pinnedLaw := by
  have := P128.pinned_gauss.prob
  obtain ⟨h1, h2⟩ := model_facts γ
  exact aem_slabIn (fun x _ y _ => h1 x y) (h2.mono fun h k => k.2) hB hR (fun a b => (mass_meas γ a b).aemeasurable) γ θ

theorem coarse_aem (γ : ℝ) : AEMeasurable (fun h => coarseIn Bx (modelProxy γ h)) pinnedLaw := by
  have := P128.pinned_gauss.prob
  obtain ⟨h1, h2⟩ := model_facts γ
  exact aem_coarse (fun x _ y _ => h1 x y) (h2.mono fun h k => k.2) Bx_open Bx_reads.1 Bx_reads.2 Bx_reads.3 fun x hx => Bx_reads.4 0 x hx

end CriticalFK.P129

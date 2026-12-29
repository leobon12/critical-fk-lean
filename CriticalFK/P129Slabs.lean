import CriticalFK.P129Flip
import CriticalFK.P129LatTr
import CriticalFK.P129Model
import CriticalFK.P128GridOf
import CriticalFK.P128Ratio
import CriticalFK.P125Whitney
import CriticalFK.P96Final
import CriticalFK.P96Oscillation
import CriticalFK.P122Visits

/-! P129: `U4_10_slab`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.S04

theorem side_aem {γ : ℝ} (θ : ℝ) (k : ℤ) (u r : Bool) :
    AEMeasurable (fun h => slabMajorant γ θ (lateralProxy γ h k u r) (lateralBoundary γ h k u r)) latLaw := by
  have mc := S03F1.measurable_comp S06O2.conf_exp
  obtain ⟨h1, h2⟩ := wP_facts (w := upperWeight γ) strip_connected (upperWeight_cont γ) (fun _ _ => ENNReal.ofReal_ne_top) mc strip_lat
  let U : Window := ⟨coarseBox, box_open'⟩
  have oc : Continuous (orient k u r) := by
    unfold orient; cases u <;> cases r <;> simp <;> fun_prop
  have om : ∀ z ∈ coarseBox, orient k u r z ∈ points quantumStrip := fun z hz => P130.orient_strip.2 (P130.coarseBox_strip hz)
  refine aem_slabIn (U := U) (B := coarseBox) (fun x _ y _ => h1 _ _) (h2.mono fun h hh => ?_) box_open' reads_coarseBox (fun a b => ?_) γ θ
  · exact hh.2.comp (f := fun q : ℂ × ℂ => (orient k u r q.1, orient k u r q.2))
      ((oc.comp continuous_fst).prodMk (oc.comp continuous_snd)).continuousOn fun q hq => ⟨om _ hq.1, om _ hq.2⟩
  · have ms : MeasurableSet (stripBoundary ⁻¹' {z : ℂ | z.im = (if u then Real.pi else 0) ∧ (if r then z.re - k else k - z.re) ∈ Ioo a b}) := by
      refine P90.measurable_stripBoundary ?_
      exact (Complex.measurable_im (measurableSet_singleton _)).inter (side_meas k r measurableSet_Ioo)
    simp only [lateral_eq]
    exact ((Measure.measurable_coe ms).comp ((P88.measurable_boundaryInitial γ S08L.flat_zero).comp (Hf_meas γ))).aemeasurable

theorem sqrt_lt : √(8 / 3) < 2 := by
  rw [Real.sqrt_lt' two_pos]; norm_num

theorem lateral_part (hcov : U4_3_critical_covariance) {θ q : ℝ} (hθ : 0 ≤ θ) (hq : 0 < q) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ γ : ℝ, γ ∈ Ioc √(8 / 3) 2 → ∀ k : ℤ,
    AEMeasurable (fun h => lateralCoefficient γ θ h k) latLaw ∧
    ∫⁻ h, lateralCoefficient γ θ h k ^ q ∂latLaw ≤ C * ∫⁻ h, mT γ θ h ^ q ∂pinnedLaw := by
  obtain ⟨C₁, hC₁, h1⟩ := lat_moment hθ hq.le
  obtain ⟨C₂, hC₂, h2⟩ := sem_moment (θ := θ) hq.le
  refine ⟨((Finset.univ : Finset (Bool × Bool)).card : ℝ≥0∞) ^ q * (4 * (C₁ * C₂)), ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq.le (ENNReal.natCast_ne_top _))
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hC₁ hC₂)), fun γ hγ k => ?_⟩
  have hγ0 : γ ∈ Ioc (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg _).trans_lt hγ.1, hγ.2⟩
  have hγs : Subcritical γ ∨ γ = 2 := hγ.2.lt_or_eq.imp (fun h => ⟨hγ.1, h⟩) id
  have hα := alpha_nonneg hγ0.1 hθ
  have e : ∀ h, lateralCoefficient γ θ h k = ∑ p : Bool × Bool, slabMajorant γ θ (lateralProxy γ h k p.1 p.2) (lateralBoundary γ h k p.1 p.2) :=
    fun h => (Fintype.sum_prod_type (fun p : Bool × Bool => slabMajorant γ θ (lateralProxy γ h k p.1 p.2) (lateralBoundary γ h k p.1 p.2))).symm
  have m : ∀ p : Bool × Bool, AEMeasurable (fun h => slabMajorant γ θ (lateralProxy γ h k p.1 p.2) (lateralBoundary γ h k p.1 p.2)) latLaw :=
    fun p => side_aem θ k p.1 p.2
  have hmod : ∫⁻ h, tS γ θ (restrictField Vw h) ^ q ∂pinnedLaw ≤ ∫⁻ h, mT γ θ h ^ q ∂pinnedLaw :=
    lintegral_mono_ae ((tS_model hcov hγs hα).mono fun h hh => ENNReal.rpow_le_rpow hh hq.le)
  have one : ∀ p : Bool × Bool, ∫⁻ h, slabMajorant γ θ (lateralProxy γ h k p.1 p.2) (lateralBoundary γ h k p.1 p.2) ^ q ∂latLaw ≤
      C₁ * C₂ * ∫⁻ h, mT γ θ h ^ q ∂pinnedLaw := fun p => by
    refine (all_sides hcov hγs hγ0 hθ hq.le k p.1 p.2).trans ((h1 γ hγ0 hα).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_right ((h2 γ hγ0 hα).trans (mul_le_mul_right hmod _)) _
  simp only [e]
  refine ⟨Finset.aemeasurable_fun_sum _ fun p _ => m p, ?_⟩
  calc _ ≤ ∫⁻ h, ((Finset.univ : Finset (Bool × Bool)).card : ℝ≥0∞) ^ q * ∑ p : Bool × Bool,
        slabMajorant γ θ (lateralProxy γ h k p.1 p.2) (lateralBoundary γ h k p.1 p.2) ^ q ∂latLaw :=
        lintegral_mono fun h => P125.sum_rpow_le Finset.univ _ hq
    _ = ((Finset.univ : Finset (Bool × Bool)).card : ℝ≥0∞) ^ q * ∑ p : Bool × Bool,
        ∫⁻ h, slabMajorant γ θ (lateralProxy γ h k p.1 p.2) (lateralBoundary γ h k p.1 p.2) ^ q ∂latLaw := by
        rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun p _ => (m p).pow_const q),
          lintegral_finsetSum' _ fun p _ => (m p).pow_const q]
    _ ≤ ((Finset.univ : Finset (Bool × Bool)).card : ℝ≥0∞) ^ q * (4 * (C₁ * C₂ * ∫⁻ h, mT γ θ h ^ q ∂pinnedLaw)) := by
        refine mul_le_mul_right ((Finset.sum_le_sum fun p _ => one p).trans (le_of_eq ?_)) _
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 1
    _ = _ := by ring

/-- **U4.10-slab.** -/
theorem U4_10_slab_of (h : CriticalFK.S04.U4_2_local_chaos) : CriticalFK.S06.U4_10_slab := by
  have hct := P93.U4_2_coarse_tilt_of h
  have hcov := P87.U4_3_critical_covariance_of h
  have hratio := P128.U4_10_ratio_of (P125.U4_6_costs_whitney_of P124.D4_6_proxy_repaired_of) hct h
  have hg := P128.U4_10_grid_of hratio P96.L4_3_barrier_of P96.U4_2_oscillation_of
  have hv := P122.U4_10_visits_of hg
  intro θ hθ
  obtain ⟨γ₁, hγ₁, C, hC, b, hb, h1, h2⟩ := model_part hg hv hct h hθ
  refine ⟨max γ₁ √(8 / 3), ⟨lt_max_of_lt_left hγ₁.1, max_lt hγ₁.2 sqrt_lt⟩, C, hC, b, hb, fun γ hγ => h1 γ ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩,
    fun q hq hqd => ?_, fun q hq hqd => ?_⟩
  · obtain ⟨B, hB, h3⟩ := h2 q hq hqd
    refine ⟨B, hB, fun γ hγ => le_trans ?_ (h3 γ ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩)⟩
    exact lintegral_mono fun h => ENNReal.rpow_le_rpow (mT_ge γ θ h) hq.le
  · obtain ⟨B, hB, h3⟩ := h2 q hq (by linarith)
    obtain ⟨K, hK, h4⟩ := lateral_part hcov hθ.1.le hq
    have hKB : K * ENNReal.ofReal B ≠ ⊤ := ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top
    refine ⟨(K * ENNReal.ofReal B).toReal + 1, by positivity, fun γ hγ k => ?_⟩
    obtain ⟨m, h5⟩ := h4 γ ⟨(le_max_right _ _).trans_lt hγ.1, hγ.2⟩ k
    refine ⟨m, (h5.trans (mul_le_mul_right (h3 γ ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩) _)).trans ?_⟩
    refine (ENNReal.ofReal_toReal hKB).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))

end CriticalFK.P129
#print axioms CriticalFK.P129.U4_10_slab_of

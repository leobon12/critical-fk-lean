import CriticalFK.P348Patch
import CriticalFK.P56Kernel
import CriticalFK.P56Covariance
import IGBlueprint.Lib.N2_3Patch
import MoT.S03A2E

/-! P348: circle averages under the charts, and of a harmonic function plus a good field. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P348
open MoT.S03S2 IGBlueprint.Lib.N76_1Fin IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1ZeroWidth IGBlueprint.Lib.N76_1CircleIndex

theorem curve_aff (z : ℂ) {s : ℝ} (v : ℂ) (ρ : ℝ) : curve (aff z s) v ρ = curve id (aff z s v) (s * ρ) := by
  have e : (fun u : UnitCircle => aff z s (v + ρ • u.val)) = fun u : UnitCircle => id (aff z s v + (s * ρ) • u.val) := by
    funext u; unfold aff; simp only [id, Complex.real_smul]; push_cast; ring
  unfold curve
  simp only [e]

/-- The circle average of the zoomed field. -/
theorem circle_comp {U : Window} {r s : ℝ} {z : ℂ} {h : Fld U} (hh : ChartGood h) (hs : 0 < s)
    (hc : MoT.Conf (aff z s) (Dk r) U) {v : ℂ} {ρ : ℝ} (hv : (v, ρ) ∈ circleDomain (Dk r))
    (hv' : (aff z s v, s * ρ) ∈ circleDomain U) :
    quantumCircle (MoT.S03F1.comp (Dk r) (aff z s) h) v ρ = quantumCircle h (aff z s v) (s * ρ) := by
  have h1 := (raw_pull (V := Dk r) (F := aff z s) (b := fun _ => 0) hh hc.diff hc.inj hc.maps continuousOn_const).quantum hv
  have h2 := (raw_id hh).quantum hv'
  unfold MoT.S03F1.comp
  rw [h1, h2]
  simp only [curve_aff, Real.circleAverage_const, add_zero]

theorem domain_aff {r s : ℝ} (hs : 0 < s) {z v : ℂ} {ρ : ℝ} {U : Window} (hU : S01.diskWindow z (s * r) ≤ U)
    (hv : (v, ρ) ∈ circleDomain (Dk r)) : (aff z s v, s * ρ) ∈ circleDomain U := by
  refine ⟨mul_pos hs hv.1, fun y hy => hU ?_⟩
  have h1 : y ∈ aff z s '' points (Dk r) := by
    refine ⟨(y - z) / s, hv.2 ?_, aff_inv hs y⟩
    rw [Metric.mem_closedBall] at hy ⊢
    rw [← aff_inv (z := z) hs y, dist_aff hs] at hy
    exact le_of_mul_le_mul_left hy hs
  rwa [image_aff hs] at h1

/-- The circle average of a harmonic function plus a good field. -/
theorem circle_harm {U : Window} {h : Fld U} (hh : ChartGood h) {g : ℂ → ℝ} (hg : InnerProductSpace.HarmonicOnNhd g (points U))
    {v : ℂ} {ρ : ℝ} (hv : (v, ρ) ∈ circleDomain U) :
    quantumCircle (regular U g + h) v ρ = g v + quantumCircle h v ρ := by
  have hgc := harm_cont hg
  have h1 := (raw_pull (V := U) (F := id) (b := g) hh differentiableOn_id (injOn_id _) (mapsTo_id _) hgc).quantum hv
  have h2 := (raw_id hh).quantum hv
  have e : pullAdd U id g h = regular U g + h := by
    refine fext fun φ => ?_
    obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push (V := U) differentiableOn_id (injOn_id _) (mapsTo_id _) φ
    have h3 := Lib.N21_2Fin.IsPush.apply (U := U) (V := U) (f := id) differentiableOn_id (injOn_id _) (mapsTo_id _) hψ hgc h
    have h4 := Lib.N21_2Fin.IsPush.apply (U := U) (V := U) (f := id) differentiableOn_id (injOn_id _) (mapsTo_id _) hψ (g := fun _ => (0 : ℝ)) continuousOn_const h
    have h5 : pullAdd U id (fun _ => (0 : ℝ)) h = h := by
      rw [Lib.N21_2.pullAdd_id_restrict le_rfl]
      exact fext fun φ => by
        rw [MoT.S03F1.restrict_eval le_rfl]; congr 1; exact DFunLike.ext _ _ fun z => MoT.S03F1.asTest_apply le_rfl φ z
    rw [h5] at h4
    simp only [zero_mul, integral_zero, add_zero] at h4
    rw [h3, add_app, reg_apply (loc_cont hgc), h4]
    simp only [add_comm]
  rw [← e, h1, h2]
  have h6 : Real.circleAverage g v ρ = g v := by
    refine InnerProductSpace.HarmonicOnNhd.circleAverage_eq fun y hy => hg y (hv.2 ?_)
    rwa [abs_of_pos hv.1] at hy
  rw [h6, add_comm]

theorem disk_chart (R : ℝ) : ∀ᵐ h ∂S01.diskLaw 0 R, ChartGood h := step_chart (Dk R) Metric.isBounded_ball

theorem bump_zero {ε : ℝ} (hε : 0 < ε) {v y : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : ε < |dist y v - ρ|) :
    IGBlueprint.Lib.N76_1CircleRead.circleKernel ε (v, ρ) y = 0 := by
  unfold IGBlueprint.Lib.N76_1CircleRead.circleKernel
  have : ∀ u ∈ Metric.sphere v |ρ|, IGBlueprint.Lib.N76_1CircleRead.scaledBump ε (y - u) = 0 := by
    intro u hu
    rw [abs_of_pos hρ, Metric.mem_sphere] at hu
    refine IGBlueprint.Lib.N76_1CircleRead.scaledBump_zero hε ?_
    have h1 := abs_dist_sub_le y u v
    rw [hu, dist_eq_norm y u] at h1
    linarith
  exact Real.circleAverage_const_on_circle this

/-- Circles away from the inner disk do not see it. -/
theorem circle_out {U : Window} {h k : Fld U} {v : ℂ} {ρ : ℝ} {W : Window} (hWU : W ≤ U) (hv : (v, ρ) ∈ circleDomain U)
    {η : ℝ} (hη : 0 < η) (hW : ∀ y : ℂ, |dist y v - ρ| ≤ η → y ∈ points W) (he : restrictField W h = restrictField W k) :
    quantumCircle h v ρ = quantumCircle k v ρ := by
  refine MoT.S03A2.scalarLimit_congr ?_
  have t : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [t.eventually (gt_mem_nhds hη), eventually_ball hv.1 hv.2] with n hn hb
  unfold circleTerm
  by_cases hc : 0 < ρ ∧ Metric.closedBall v (ρ + ((n : ℝ) + 1)⁻¹) ⊆ points U
  swap
  · rw [if_neg hc, if_neg hc]
  rw [if_pos hc, if_pos hc]
  have hn0 : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  set φ : Test U := circleTest (U := U) v ρ n with hφ
  have hs : tsupport (φ : ℂ → ℝ) ⊆ (W : Set ℂ) := by
    have h1 : Function.support (φ : ℂ → ℝ) ⊆ {y | |dist y v - ρ| ≤ ((n : ℝ) + 1)⁻¹} := by
      intro y hy
      by_contra hh
      refine hy ?_
      rw [hφ, circleTest_apply hv.1 hb]
      exact bump_zero hn0 hv.1 (not_le.1 hh)
    have h2 : IsClosed {y : ℂ | |dist y v - ρ| ≤ ((n : ℝ) + 1)⁻¹} := isClosed_le (by fun_prop) continuous_const
    exact (closure_minimal h1 h2).trans fun y hy => hW y (le_trans hy hn.le)
  have e1 : (asTest W φ : ℂ → ℝ) = φ := Lib.N2_3.coe_asTest φ hs
  have e2 : asTest U (asTest W φ) = φ := DFunLike.ext _ _ fun y => by rw [MoT.S03F1.asTest_apply hWU, e1]
  have h3 := congrArg (fun T : Fld W => T (asTest W φ)) he
  simp only [MoT.S03F1.restrict_eval hWU, e2] at h3
  exact h3

/-- The variance of a circle average in the disk of radius R. -/
def cV (R : ℝ) (x : ℂ) (δ : ℝ) : ℝ := -Real.log δ - MoT.S03A1A.zbg 0 R x x

theorem cV_zero {R δ : ℝ} (hR : 0 < R) : cV R 0 δ = Real.log R - Real.log δ := by
  unfold cV MoT.S03A1A.zbg
  have : ‖(R : ℂ) ^ 2 - (0 - 0) * star ((0 : ℂ) - 0)‖ = R ^ 2 := by
    rw [sub_zero, zero_mul, sub_zero, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
  rw [this, Real.log_pow]; push_cast; ring

theorem cV_le {R δ : ℝ} (hR : 0 < R) {x : ℂ} (hx : ‖x‖ < R) : cV R x δ ≤ Real.log R - Real.log δ := by
  unfold cV MoT.S03A1A.zbg
  have e : (R : ℂ) ^ 2 - (x - 0) * star (x - 0) = ((R ^ 2 - ‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_zero, show star x = (starRingEnd ℂ) x from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have h1 : 0 < R ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [e, Complex.norm_real, Real.norm_of_nonneg h1.le]
  have h2 : Real.log (R ^ 2 - ‖x‖ ^ 2) ≤ Real.log (R ^ 2) := Real.log_le_log h1 (by nlinarith [sq_nonneg ‖x‖])
  rw [Real.log_pow] at h2; push_cast at h2
  linarith

/-- Law of the circle averages of the zero boundary field of a disk. -/
theorem circle_law {R : ℝ} (hR : 0 < R) {x : ℂ} {δ : ℝ} (hx : (x, δ) ∈ circleDomain (Dk R)) :
    0 ≤ cV R x δ ∧ (S01.diskLaw 0 R).map (fun h => quantumCircle h x δ) = gaussianReal 0 (cV R x δ).toNNReal := by
  have hP := P53.disk_probability 0 hR
  have hg := IGBlueprint.Lib.N76_1ProcessLaw.actual_process_limit (P40.disk_admissible 0 R)
    (fun n (_ : Unit) => circleTest (U := Dk R) x δ n) (fun _ h => quantumCircle h x δ) (fun _ => P40.measurable_circle _ _ _)
    (fun _ => (P40.disk_rawGood 0 R).mono fun h hh => hh _ _ hx)
  have h1 : HasGaussianLaw (fun h => quantumCircle h x δ) (S01.diskLaw 0 R) := hg.1.hasGaussianLaw_eval ()
  have h2 : ∫ h, quantumCircle h x δ ∂S01.diskLaw 0 R = 0 := hg.2.1 ()
  have h3 : Var[fun h => quantumCircle h x δ; S01.diskLaw 0 R] = cV R x δ := by
    rw [← covariance_self (P40.measurable_circle _ _ _).aemeasurable, P56.disk_circle_cov_exact 0 R hx.1 hx.1 hx.2 hx.2,
      P56.circle_cov_same hx.1 hx.1, max_self]
    rfl
  refine ⟨h3 ▸ variance_nonneg _ _, ?_⟩
  rw [h1.map_eq_gaussianReal, h2, h3]

end CriticalFK.P348

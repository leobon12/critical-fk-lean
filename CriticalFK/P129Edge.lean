import CriticalFK.P88Mobius
import CriticalFK.P88Pull
import CriticalFK.P87Critical
import CriticalFK.P91Field
import MoT.S03A9AE
import MoT.S03S2E

/-! The boundary mass through a chart, and the exponential charts of the half-plane. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.P129
open CriticalFK.S04

/-- **The boundary mass through a fixed chart.** -/
theorem edge_cov {γ : ℝ} (hγ : Subcritical γ ∨ γ = 2) (hc : U4_3_critical_covariance) {U V : Window} {I J : Set ℝ}
    (hJ : FlatEdge U J) (C : Collar U V I J) (mC : MeasurableCollar fun _ : Fld U => C) {P : Measure (Fld U)}
    (hP : IsProbabilityMeasure P) (hL : LocGFFEdge U J P) :
    ∀ᵐ k ∂P, ∀ B ⊆ I, MeasurableSet B →
      boundaryInitial γ I (chg γ V C.map k) B = boundaryInitial γ J k (C.edge '' B) := by
  have hf : Conf C.map V U := C.edge_chart.1
  have mK : Measurable (chg γ V C.map : Fld U → Fld V) := measurable_chg γ hf
  have hK : LocGFFEdge V I (P.map (chg γ V C.map)) := S03S2.locGFFEdge_chg γ hJ C.edge_chart hL
  have hL' : LocGFFEdge U J (P.map id) := by rw [Measure.map_id]; exact hL
  have hp : ∀ᵐ k ∂P, PullAdd C.map (corr γ C.map) (id k) (chg γ V C.map k) :=
    Eventually.of_forall fun k => P88.pullAdd_chg γ hf k
  have key : ∀ᵐ k ∂P, boundaryInitial γ I (chg γ V C.map k) = boundaryPull C (boundaryInitial γ J k) := by
    rcases hγ with hγ | rfl
    · filter_upwards [P88.L4_5_boundary_subcritical_of γ hγ (Fld U) _ P hP U V I J id (chg γ V C.map) (fun _ => C)
        hJ measurable_id mK mC hL' hK hp] with k hk
      have hb : 0 < boundaryScale γ := by
        rw [boundaryScale, ite_eq_right hγ.2.ne]; exact P91.scale_pos γ
      have h0 : ENNReal.ofReal (boundaryScale γ) ≠ 0 := (ENNReal.ofReal_pos.2 hb).ne'
      have e : boundaryPull C (ENNReal.ofReal (boundaryScale γ) • boundaryInitial γ J k) =
          ENNReal.ofReal (boundaryScale γ) • boundaryPull C (boundaryInitial γ J k) := by
        unfold boundaryPull
        rw [Measure.restrict_smul, Measure.map_smul, Measure.restrict_smul]
        exact (P88.collar_inv_cont C).aemeasurable (P88.collar_image_meas hJ C C.edge_chart.2.1.1.measurableSet subset_rfl)
      rw [show boundaryInitial γ J (id k) = boundaryInitial γ J k from rfl, e] at hk
      refine Measure.ext fun B _ => ?_
      have := congrArg (fun μ : Measure ℝ => μ B) hk
      simp only [Measure.smul_apply, smul_eq_mul] at this
      exact (ENNReal.mul_right_inj h0 ENNReal.ofReal_ne_top).1 this
    · have hq : corr 2 C.map = fun z => 2 * Real.log ‖deriv C.map z‖ := by
        funext z; unfold corr Q QuantumZipper.Qc; norm_num
      rw [hq] at hp
      have h2 := (hc (Fld U) _ P hP U V I J id (chg 2 V C.map) (fun _ => C) hJ measurable_id mK mC hL' hK hp).1
      have e2 : ∀ (W : Window) (I' : Set ℝ) (k' : Fld W), boundaryInitial 2 I' k' = boundaryCritical W I' k' := fun W I' k' => ite_eq_left rfl
      filter_upwards [h2] with k hk
      rw [e2, e2]; exact hk
  filter_upwards [key] with k hk B hB mB
  rw [hk]
  exact P88.boundaryPull_apply hJ C _ mB hB

/-! ### The window -/

abbrev Vw : Window := halfBallW (1 / 2) (19 / 10)
abbrev Jw : Set ℝ := Ioo (1 / 2 - 19 / 10) (1 / 2 + 19 / 10)

theorem Vw_flat : FlatEdge Vw Jw := S03A9A.flat_half _ _

theorem Vw_im {z : ℂ} (hz : z ∈ points Vw) : 0 < z.im ∧ z.im < 19 / 10 := by
  refine ⟨hz.2, ?_⟩
  have h1 : dist z ((1 / 2 : ℝ) : ℂ) < 19 / 10 := hz.1
  rw [dist_eq_norm] at h1
  have := (Complex.abs_im_le_norm _).trans_lt h1
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
  exact (abs_lt.1 this).2

theorem Vw_pi {z : ℂ} (hz : z ∈ points Vw ∪ onLine Jw) : -Real.pi < z.im ∧ z.im < Real.pi := by
  have := Real.pi_gt_three
  rcases hz with hz | ⟨x, -, rfl⟩
  · have := Vw_im hz; constructor <;> linarith
  · simp; exact Real.pi_pos

theorem Vw_conn : IsConnected (points Vw) := by
  have hc : Convex ℝ (Metric.ball ((1 / 2 : ℝ) : ℂ) (19 / 10) ∩ {z : ℂ | 0 < z.im}) := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  refine hc.isConnected ⟨((1 / 2 : ℝ) : ℂ) + Complex.I, ?_, ?_⟩
  · rw [mem_ball_iff_norm]; simp; norm_num
  · show 0 < (((1 / 2 : ℝ) : ℂ) + Complex.I).im; simp

/-! ### The exponential charts `A exp (σ z)` -/

section Exp
variable {A σ : ℝ}

def ec (A σ : ℝ) (z : ℂ) : ℂ := (A : ℂ) * Complex.exp ((σ : ℂ) * z)

theorem ec_im (z : ℂ) : (ec A σ z).im = A * (Real.exp (σ * z.re) * Real.sin (σ * z.im)) := by
  unfold ec; rw [Complex.im_ofReal_mul, Complex.exp_im]; simp

theorem ec_inv (hA : A ≠ 0) (hσ : σ * σ = 1) {z : ℂ} (hz : -Real.pi < z.im ∧ z.im < Real.pi) :
    (σ : ℂ) * Complex.log (ec A σ z / A) = z ∧ ec A σ z / A ∈ Complex.slitPlane := by
  have hA' : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA
  have e : ec A σ z / A = Complex.exp ((σ : ℂ) * z) := by unfold ec; field_simp
  have hs : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ
  have hi : ((σ : ℂ) * z).im = σ * z.im := by simp
  have hb : -Real.pi < ((σ : ℂ) * z).im ∧ ((σ : ℂ) * z).im < Real.pi := by
    rw [hi]
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
    · simpa using hz
    · constructor <;> linarith [hz.1, hz.2]
  rw [e, Complex.log_exp hb.1 hb.2.le]
  refine ⟨by rw [← mul_assoc, hs, one_mul], ?_⟩
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨?_, Complex.exp_ne_zero _⟩
  rw [← Complex.log_im, Complex.log_exp hb.1 hb.2.le]
  exact hb.2.ne

theorem ec_analytic (z : ℂ) : AnalyticAt ℂ (ec A σ) z :=
  analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp)

theorem ec_deriv (z : ℂ) : deriv (ec A σ) z = σ * ec A σ z := by
  have h1 : HasDerivAt (fun z : ℂ => (σ : ℂ) * z) σ z := by simpa using (hasDerivAt_id z).const_mul (σ : ℂ)
  have := (h1.cexp.const_mul (A : ℂ)).deriv
  unfold ec
  rw [this]; ring

theorem ec_real (x : ℝ) : ec A σ (x : ℂ) = ((A * Real.exp (σ * x) : ℝ) : ℂ) := by unfold ec; push_cast; rfl

theorem ec_conf (hs : 0 < A * σ) (hσ : σ * σ = 1) : Conf (ec A σ) Vw hWin where
  diff z _ := (ec_analytic z).differentiableAt.differentiableWithinAt
  inj z hz w hw h := by
    have hA : A ≠ 0 := fun h => by simp [h] at hs
    rw [← (ec_inv hA hσ (Vw_pi (Or.inl hz))).1, ← (ec_inv hA hσ (Vw_pi (Or.inl hw))).1, h]
  maps z hz := by
    show 0 < (ec A σ z).im
    have h1 := Vw_im hz
    have hsin := Real.sin_pos_of_pos_of_lt_pi h1.1 (by linarith [Real.pi_gt_three])
    rw [ec_im]
    have hx := Real.exp_pos (σ * z.re)
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
    · rw [one_mul] at hx ⊢; rw [one_mul]
      have : 0 < A := by linarith
      positivity
    · rw [neg_one_mul z.im, Real.sin_neg]
      have : 0 < -A := by linarith
      nlinarith [mul_pos (mul_pos this hx) hsin]

/-- The collar of the exponential chart. -/
def ecCollar (hs : 0 < A * σ) (hσ : σ * σ = 1) : Collar hWin Vw Jw {0}ᶜ where
  map := ec A σ
  inv := fun w => (σ : ℂ) * Complex.log (w / A)
  edge := fun x => A * Real.exp (σ * x)
  extension := {z | -Real.pi < z.im ∧ z.im < Real.pi}
  extension_open := (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)
  extension_contains := fun _ hz => Vw_pi hz
  analytic := fun z _ => ec_analytic z
  injective := fun z hz w hw h => by
    have hA : A ≠ 0 := fun h => by simp [h] at hs
    rw [← (ec_inv hA hσ hz).1, ← (ec_inv hA hσ hw).1, h]
  inverse := fun z hz => (ec_inv (fun h => by simp [h] at hs) hσ hz).1
  inverse_analytic := by
    rintro _ ⟨z, hz, rfl⟩
    have hA : A ≠ 0 := fun h => by simp [h] at hs
    exact analyticAt_const.mul ((analyticAt_id.div analyticAt_const (Complex.ofReal_ne_zero.2 hA)).clog (ec_inv hA hσ hz).2)
  edge_chart := by
    have hA : A ≠ 0 := fun h => by simp [h] at hs
    refine ⟨ec_conf hs hσ, Vw_flat, fun x _ => ⟨mul_ne_zero hA (Real.exp_pos _).ne', ?_⟩⟩
    have h := (ec_analytic (A := A) (σ := σ) (x : ℂ)).continuousAt.tendsto
    rw [ec_real] at h
    exact h.mono_left nhdsWithin_le_nhds
  edge_values := fun x _ => ec_real x
  edge_derivative := fun x _ => by
    rw [ec_deriv, ec_real, ← Complex.ofReal_mul]
    refine ⟨?_, Complex.ofReal_im _⟩
    rw [Complex.ofReal_re, ← mul_assoc, mul_comm σ A]
    exact mul_pos hs (Real.exp_pos _)

theorem ec_measurable : Measurable (ec A σ) := by unfold ec; fun_prop

theorem iter_meas {f : ℂ → ℂ} (hf : Measurable f) (k : ℕ) : Measurable (iteratedDeriv k f) := by
  induction k with
  | zero => rw [iteratedDeriv_zero]; exact hf
  | succ k _ => rw [iteratedDeriv_succ]; exact measurable_deriv _

theorem ecCollar_meas (hs : 0 < A * σ) (hσ : σ * σ = 1) {Ω : Type} [MeasurableSpace Ω] :
    MeasurableCollar fun _ : Ω => ecCollar hs hσ := by
  refine ⟨fun k => (iter_meas ec_measurable k).comp measurable_snd, ?_, ?_⟩
  · have : Measurable fun w : ℂ => (σ : ℂ) * Complex.log (w / A) := (Complex.measurable_log.comp (measurable_id.div_const _)).const_mul _
    exact this.comp measurable_snd
  · have : Measurable fun x : ℝ => A * Real.exp (σ * x) := by fun_prop
    exact this.comp measurable_snd

end Exp

theorem Vw_half : Vw ≤ hWin := fun _ hz => hz.2

/-- The collar of the inclusion. -/
def inclCollar : Collar hWin Vw Jw univ where
  map := id
  inv := id
  edge := id
  extension := univ
  extension_open := isOpen_univ
  extension_contains := subset_univ _
  analytic := fun _ _ => analyticAt_id
  injective := injOn_id _
  inverse := fun _ _ => rfl
  inverse_analytic := fun _ _ => analyticAt_id
  edge_chart := ⟨S03S2.conf_incl Vw_half, Vw_flat, fun x _ => ⟨mem_univ _, tendsto_id.mono_left nhdsWithin_le_nhds⟩⟩
  edge_values := fun _ _ => rfl
  edge_derivative := fun x _ => by rw [deriv_id]; simp

theorem inclCollar_meas {Ω : Type} [MeasurableSpace Ω] : MeasurableCollar fun _ : Ω => inclCollar :=
  ⟨fun k => (iter_meas measurable_id k).comp measurable_snd, measurable_snd, measurable_snd⟩

end CriticalFK.P129

import CriticalFK.P07OUBridge
import CriticalFK.P07GaussianProcess

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace CriticalFK.P07.OU
open MoT.S03F3

theorem endpoint_bridge_gaussian {n : ℕ} (hn : 0 < n) (w : ℝ) :
    IsGaussianProcess (Sum.elim (fun b Y => endpoint n w Y b)
      (fun t Y => bridge n w Y t)) (unitLaw n) := by
  let τ : Bool ⊕ ℝ → ℝ := Sum.elim (fun _ => 0) id
  let p : Bool ⊕ ℝ → ℝ := Sum.elim
    (fun b => if b then -correlation n w / scale n w else 1)
    (fun t => -coefficient n w t false +
      coefficient n w t true * correlation n w / scale n w)
  let q : Bool ⊕ ℝ → ℝ := Sum.elim (fun b => if b then (scale n w)⁻¹ else 0)
    (fun t => -coefficient n w t true / scale n w)
  let r : Bool ⊕ ℝ → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hg := Gaussian.three_values (unitLaw_spec hn).gauss
    (fun _ : Bool ⊕ ℝ => 0) (fun _ => w) τ p q r
  apply hg.congr
  intro i
  apply Eventually.of_forall
  intro Y
  cases i with
  | inl b => cases b <;> simp [p, q, r, τ, endpoint, div_eq_mul_inv]
             <;> ring
  | inr t => simp only [p, q, r, τ, Sum.elim_inr, id_eq, bridge,
               ContinuousMap.coe_mk, Fintype.sum_bool, endpoint, Bool.false_eq_true, ↓reduceIte]
             ring

theorem endpoint_gaussian {n : ℕ} (hn : 0 < n) (w : ℝ) :
    HasGaussianLaw (endpoint n w) (unitLaw n) := by
  exact Gaussian.finite_process ((endpoint_bridge_gaussian hn w).comp_right Sum.inl)

theorem endpoint_mean {n : ℕ} (hn : 0 < n) (w : ℝ) (b : Bool) :
    ∫ Y, endpoint n w Y b ∂unitLaw n = 0 := by
  have H := unitLaw_spec hn
  cases b
  · exact H.mean 0
  · simp only [endpoint, ↓reduceIte]
    rw [integral_div, integral_sub ((H.memLp w).integrable one_le_two)
      (((H.memLp 0).integrable one_le_two).const_mul _), integral_const_mul, H.mean, H.mean]
    ring

theorem endpoint_coordinate_law {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w) (b : Bool) :
    (unitLaw n).map (fun Y => endpoint n w Y b) = gaussianReal 0 1 := by
  have hg := (endpoint_gaussian hn w).eval b
  rw [IsGaussian.eq_gaussianReal _ hg.isGaussian_map]
  congr 1
  · rw [integral_map (measurable_endpoint n w b).aemeasurable aestronglyMeasurable_id]
    exact endpoint_mean hn w b
  · rw [variance_map aemeasurable_id (measurable_endpoint n w b).aemeasurable]
    change (Var[fun Y => endpoint n w Y b; unitLaw n]).toNNReal = 1
    rw [← ProbabilityTheory.covariance_self (measurable_endpoint n w b).aemeasurable,
      covariance_endpoints hn hw]
    simp

theorem endpoint_law {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w) :
    (unitLaw n).map (endpoint n w) = Measure.pi (fun _ : Bool => gaussianReal 0 1) := by
  have hi := (endpoint_gaussian hn w).iIndepFun_of_covariance_eq_zero
    (fun i j hij => by rw [covariance_endpoints hn hw, if_neg hij])
  have hh := hi.map_fun_eq_pi_map (fun i => (measurable_endpoint n w i).aemeasurable)
  simpa only [endpoint_coordinate_law hn hw] using hh

theorem endpoint_bridge_indep {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w) :
    IndepFun (endpoint n w) (bridge n w) (unitLaw n) := by
  apply Gaussian.indep_path_of_indep_evaluations
  apply (endpoint_bridge_gaussian hn w).indepFun_of_covariance_eq_zero
    (fun b => (measurable_endpoint n w b).aemeasurable)
    (fun t => ((measurable_coord t).comp (measurable_bridge n w)).aemeasurable)
  intro b t
  rw [covariance_comm]
  exact covariance_bridge_endpoint hn hw t b

def bridgeLaw (n : ℕ) (w : ℝ) : Measure C(ℝ, ℝ) := (unitLaw n).map (bridge n w)

instance bridgeLaw_probability (n : ℕ) (w : ℝ) : IsProbabilityMeasure (bridgeLaw n w) := by
  unfold bridgeLaw
  infer_instance

theorem endpoint_bridge_law {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w) :
    (unitLaw n).map (fun Y => (endpoint n w Y, bridge n w Y)) =
      (Measure.pi (fun _ : Bool => gaussianReal 0 1)).prod (bridgeLaw n w) := by
  rw [(endpoint_bridge_indep hn hw).map_prod_eq_prod_map_map
    (measurable_pi_iff.mpr (measurable_endpoint n w)).aemeasurable
    (measurable_bridge n w).aemeasurable, endpoint_law hn hw]
  rfl

def reconstruct (κ w : ℝ) (x : Bool → ℝ) (Z : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t => Z t + ∑ b : Bool, coefficient κ w t b * x b,
    Z.continuous.add (continuous_finsetSum _ fun b _ =>
      (continuous_coefficient κ w b).mul continuous_const)⟩

theorem measurable_reconstruct (κ w : ℝ) :
    Measurable fun p : (Bool → ℝ) × C(ℝ, ℝ) => reconstruct κ w p.1 p.2 := by
  apply measurable_pathMap
  intro t
  exact ((measurable_coord t).comp measurable_snd).add
    (Finset.measurable_sum _ fun b _ => ((measurable_pi_apply b).comp measurable_fst).const_mul _)

theorem reconstruct_endpoint_bridge (κ w : ℝ) (Y : C(ℝ, ℝ)) :
    reconstruct κ w (endpoint κ w Y) (bridge κ w Y) = Y := by
  ext t
  exact sub_add_cancel _ _

theorem reconstruct_law {n : ℕ} (hn : 0 < n) {w : ℝ} (hw : 0 < w) :
    ((Measure.pi (fun _ : Bool => gaussianReal 0 1)).prod (bridgeLaw n w)).map
      (fun p => reconstruct n w p.1 p.2) = unitLaw n := by
  rw [← endpoint_bridge_law hn hw,
    Measure.map_map (measurable_reconstruct n w)
      ((measurable_pi_iff.mpr (measurable_endpoint n w)).prodMk (measurable_bridge n w))]
  simp only [Function.comp_def, reconstruct_endpoint_bridge]
  exact Measure.map_id

end CriticalFK.P07.OU

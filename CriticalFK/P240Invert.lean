import CriticalFK.P60SphereChart
import MoT.Anc_3_text2

/-! The whole-plane field read in the charts `κ + 1/u`, and the ordinary sphere: on one event for countably
many centres `κ` the inverted field is again a field with bounded chart readings, up to a constant. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P240
open IGBlueprint IGBlueprint.Lib MoT MoT.Anc MoT.SRO3 MoT.S06O2
open MoT.S03F1 (kerC pinKer circ IsFree IsGauss)

def invChart (κ : ℂ) (u : ℂ) : ℂ := κ + 1 / u

theorem mem_deleted (z : ℂ) : z ∈ points deletedPlane ↔ z ≠ 0 := S03F3.mem_deleted z

theorem invChart_conf (κ : ℂ) : Conf (invChart κ) deletedPlane ⊤ := by
  refine ⟨?_, ?_, fun _ _ => trivial⟩
  · exact (differentiableOn_const κ).add S04C1.conf_inv_plane.diff
  · intro z hz w hw h
    exact S04C1.conf_inv_plane.inj hz hw (add_left_cancel h)

theorem kerC_invert (κ : ℂ) : ∀ z ∈ points deletedPlane, ∀ w ∈ points deletedPlane, z ≠ w →
    kerC (invChart κ z) (invChart κ w) = kerC z w + Real.log ‖z‖ + Real.log ‖w‖ := by
  intro z hz w hw hzw
  have hz' := (mem_deleted z).1 hz
  have hw' := (mem_deleted w).1 hw
  have e : invChart κ z - invChart κ w = (w - z) / (z * w) := by
    unfold invChart; field_simp; ring
  unfold kerC
  rw [e, norm_div, norm_mul, norm_sub_rev w z, Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 hzw))
    (mul_ne_zero (norm_ne_zero_iff.2 hz') (norm_ne_zero_iff.2 hw')),
    Real.log_mul (norm_ne_zero_iff.2 hz') (norm_ne_zero_iff.2 hw')]
  ring

theorem free_plane : IsFree ⊤ kerC S01.wholePlaneLaw (id : PlaneField → PlaneField) :=
  (S03S2.free_pinned .plane S03F1.circ_pin.1).2

/-- `g` read in the chart `κ + 1/u` is a field with chart readings, up to a constant. -/
def InvGood (κ : ℂ) (g : PlaneField) : Prop :=
  ∃ (k : PlaneField) (e : ℝ), P60.BallChart k ∧
    S03F1.comp deletedPlane (invChart κ) g =
      restrictField deletedPlane k + regular deletedPlane (fun _ => e)

theorem invGood_ae (κ : ℂ) : ∀ᵐ g ∂S01.wholePlaneLaw, InvGood κ g := by
  have hne : (points deletedPlane).Nonempty := ⟨1, (mem_deleted 1).2 one_ne_zero⟩
  obtain ⟨ρ, hρ⟩ := N30_2BoundaryHilbertSchmidt.exists_unit_anchor hne
  have hlog : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points deletedPlane) :=
    continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 ((mem_deleted z).1 hz)
  have f1 := S03F1.comp_free (invChart_conf κ) (S03F1.ker_kerC deletedPlane) hlog
    (kerC_invert κ) free_plane
  have f2 := S03F1.IsFree.restrict (V := deletedPlane) le_top free_plane
  have g1 := S03F1.free_pin_smooth_aux (S03F1.ker_kerC deletedPlane) ρ hρ f1
  have g2 := S03F1.free_pin_smooth_aux (S03F1.ker_kerC deletedPlane) ρ hρ f2
  have hlaw := g1.map_eq.trans g2.map_eq.symm
  have ha : ∀ᵐ x ∂S01.wholePlaneLaw.map (fun g : PlaneField =>
      shift (restrictField deletedPlane (id g)) (-(restrictField deletedPlane (id g) ρ))),
      ∃ k : PlaneField, P60.BallChart k ∧
        x = shift (restrictField deletedPlane k) (-(restrictField deletedPlane k ρ)) := by
    have : IsProbabilityMeasure S01.wholePlaneLaw := free_plane.prob
    apply S15O3.ae_map_law g2.meas
    filter_upwards [P60.ballChart_ae] with g hg
    exact ⟨g, hg, rfl⟩
  rw [← hlaw] at ha
  filter_upwards [ae_of_ae_map g1.meas ha] with g ⟨k, hk, he⟩
  let x := S03F1.comp deletedPlane (invChart κ) g
  let y := restrictField deletedPlane k
  refine ⟨k, x ρ - y ρ, hk, ?_⟩
  have he' : ∀ φ : Test deletedPlane, x φ + -(x ρ) * ∫ z, φ z = y φ + -(y ρ) * ∫ z, φ z := by
    intro φ
    have h := congrArg (fun F : Fld deletedPlane => F φ) he
    simp only [S03F1.shift_eval] at h
    exact h
  refine S03S2.fext fun φ => ?_
  rw [S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont continuousOn_const), integral_const_mul]
  have := he' φ
  change x φ = y φ + (x ρ - y ρ) * ∫ z, φ z
  linarith

/-- A dense sequence of centres. -/
def centre (n : ℕ) : ℂ := TopologicalSpace.denseSeq ℂ n

/-- Cubic growth in the logarithm. -/
def LogBound (b : ℂ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ w, |b w| ≤ C * (1 + |Real.log ‖w‖|) ^ 3

theorem LogBound.add {a b : ℂ → ℝ} (ha : LogBound a) (hb : LogBound b) :
    LogBound fun z => a z + b z := by
  obtain ⟨C, hC, h⟩ := ha
  obtain ⟨D, hD, h'⟩ := hb
  refine ⟨C + D, add_nonneg hC hD, fun w => (abs_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (h w) (h' w)

theorem logBound_path {X : ℝ → ℝ} (hX : GoodPath X) : LogBound fun z => X (Real.log ‖z‖) := by
  obtain ⟨-, C, hC, h⟩ := hX
  exact ⟨C, hC, fun w => h _⟩

theorem logBound_rad (γ : ℝ) {X : ℝ → ℝ} (hX : GoodPath X) : LogBound (rad γ X) := by
  have h : GoodPath fun x : ℝ => X x + -(Q γ * x) := by
    obtain ⟨hc, C, hC, h⟩ := hX
    refine ⟨hc.add (by fun_prop), C + |Q γ|, by positivity, fun x => (abs_add_le _ _).trans ?_⟩
    rw [abs_neg, abs_mul, add_mul]
    refine add_le_add (h x) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    nlinarith [abs_nonneg x, pow_nonneg (abs_nonneg x) 3, pow_nonneg (abs_nonneg x) 2]
  exact logBound_path h

theorem rad_continuousOn (γ : ℝ) {X : ℝ → ℝ} (hX : Continuous X) :
    ContinuousOn (rad γ X) ({0}ᶜ : Set ℂ) := by
  have hlog : ContinuousOn (fun z : ℂ => Real.log ‖z‖) ({0}ᶜ : Set ℂ) :=
    continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz
  exact (hX.comp_continuousOn hlog).sub (continuousOn_const.mul hlog)

theorem locInt_of_logBound {b : ℂ → ℝ} (hc : ContinuousOn b ({0}ᶜ : Set ℂ)) (hb : LogBound b) :
    LocallyIntegrable b := by
  obtain ⟨C, hC, h⟩ := hb
  have hg : LocallyIntegrable fun z : ℂ => C * 27 * (‖z‖ + ‖z‖⁻¹) := by
    have := (continuous_norm (E := ℂ)).locallyIntegrable (μ := volume) |>.add locInt_inv
    exact this.smul (C * 27)
  have hm : AEStronglyMeasurable b volume := by
    have h1 := hc.aestronglyMeasurable (μ := volume) (measurableSet_singleton (0 : ℂ)).compl
    rwa [restrict_compl_singleton] at h1
  refine hg.mono hm ?_
  filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z hz
  have hr := norm_pos_iff.2 hz
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  refine (h z).trans (le_trans ?_ (le_abs_self _))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((cube_le_exp (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (exp_abs_log_le hr) (by norm_num))) hC

/-- A reference field which is good in all the inverted charts, plus a function which is continuous off the
origin and has a cubic logarithmic growth at the origin and at infinity. -/
def SphereGood (h : PlaneField) : Prop :=
  ∃ (g : PlaneField) (b : ℂ → ℝ), (∀ n, InvGood (centre n) g) ∧
    ContinuousOn b ({0}ᶜ : Set ℂ) ∧ LogBound b ∧ h = g + regular ⊤ b

theorem SphereGood.add {h : PlaneField} (hh : SphereGood h) {b : ℂ → ℝ}
    (hc : ContinuousOn b ({0}ᶜ : Set ℂ)) (hb : LogBound b) : SphereGood (h + regular ⊤ b) := by
  obtain ⟨g, a, hg, hac, ha, rfl⟩ := hh
  refine ⟨g, fun z => a z + b z, hg, hac.add hc, ha.add hb, ?_⟩
  rw [S03S2.reg_add ((locInt_of_logBound hac ha).locallyIntegrableOn _)
    ((locInt_of_logBound hc hb).locallyIntegrableOn _), add_assoc]

theorem twoBM_good {b : TwoSided} (hb : GoodTwo b) : GoodPath (twoBM 1 b) := by
  have e : twoBM 1 b = fun x => if 0 ≤ x then (fun t : ℝ≥0 => b.1 t) x.toNNReal else
      (fun t : ℝ≥0 => b.2.1 0 t) (-x).toNNReal := by
    funext x
    simp only [twoBM, Real.sqrt_one, one_mul]
  rw [e]
  exact glue_good b.1.continuous (b.2.1 0).continuous hb.1.1 (hb.2.1 0).1 hb.1.2 (hb.2.1 0).2

theorem lateral_good_ae : ∀ᵐ Y ∂gaussField ⊤ latC, SphereGood Y := by
  have hall : ∀ᵐ g ∂S01.wholePlaneLaw, ∀ n, InvGood (centre n) g :=
    ae_all_iff.2 fun n => invGood_ae (centre n)
  obtain ⟨hm, hl⟩ := anc_3_text_radial.2
  have h1 : ∀ᵐ p ∂fieldSample ⊤ latC, ∀ n, InvGood (centre n)
      (p.2 + regular ⊤ fun z => twoBM 1 p.1 (Real.log ‖z‖)) := by
    refine ae_of_ae_map (p := fun g : PlaneField => ∀ n, InvGood (centre n) g) hm ?_
    rw [hl]
    exact hall
  have h2 : ∀ᵐ p ∂fieldSample ⊤ latC, GoodTwo p.1 ∧ ∀ n, InvGood (centre n)
      (p.2 + regular ⊤ fun z => twoBM 1 p.1 (Real.log ‖z‖)) := by
    filter_upwards [h1, ae_good_sample latC] with p hp hb using ⟨hb, hp⟩
  have h3 : ∀ᵐ q ∂(gaussField ⊤ latC).prod twoSided, GoodTwo q.2 ∧ ∀ n, InvGood (centre n)
      (q.1 + regular ⊤ fun z => twoBM 1 q.2 (Real.log ‖z‖)) :=
    (Measure.measurePreserving_swap (μ := gaussField ⊤ latC) (ν := twoSided)).quasiMeasurePreserving.ae h2
  filter_upwards [Measure.ae_ae_of_ae_prod h3] with Y hY
  obtain ⟨β, hβ, hg⟩ := hY.exists
  have hX := twoBM_good hβ
  have hcont : ContinuousOn (fun z : ℂ => twoBM 1 β (Real.log ‖z‖)) ({0}ᶜ : Set ℂ) :=
    hX.1.comp_continuousOn (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz)
  have hb := logBound_path hX
  refine ⟨_, fun z => -twoBM 1 β (Real.log ‖z‖), hg, hcont.neg, ?_, ?_⟩
  · obtain ⟨C, hC, h⟩ := hb
    exact ⟨C, hC, fun w => by rw [abs_neg]; exact h w⟩
  · rw [S03S2.reg_neg ((locInt_of_logBound hcont hb).locallyIntegrableOn _), add_neg_cancel_right]

theorem sphere_good_ae (γ W A : ℝ) : ∀ᵐ h ∂sphereAt γ W A, SphereGood h := by
  apply P11.withSize_ae (S04C3.meas_sphere γ)
  have hh : ∀ᵐ h ∂maxZeroC γ (coneDrift γ W), SphereGood h := by
    apply S15O3.ae_map_law (S04C3.aem_zero latC γ zero_le_one _)
    filter_upwards [ae_good_sample latC,
      Measure.quasiMeasurePreserving_snd.ae lateral_good_ae] with p hp hY
    have hX := GoodPath.add_const (hat_good zero_le_one (coneDrift γ W) hp) 0
    exact hY.add (rad_continuousOn γ hX.1) (logBound_rad γ hX)
  refine hh.mono fun h hh c => hh.add continuousOn_const ⟨|c|, abs_nonneg c, fun w => ?_⟩
  exact le_mul_of_one_le_right (abs_nonneg c)
    (one_le_pow₀ (by linarith [abs_nonneg (Real.log ‖w‖)]))

end CriticalFK.P240

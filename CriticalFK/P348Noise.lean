import CriticalFK.P348Circle
import CriticalFK.P348Gauss
import CriticalFK.P348Step

/-! P348: the noise of one scale: the coarse part of the field in the disk, its value at the centre, the exact Gaussian law of
that value, exponential moments, and the critical tilt. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P348
open MoT.S03S2 IGBlueprint.Lib.N76_1Fin IGBlueprint.Lib.N76_1CirclePatch

/-- The fixed data of the recursion: a disk of radius ϱ, the ratio m of the scales, the split at the centre, circles of radius Ro
around at most n₀ places v with ‖v‖ ≤ B. -/
structure Env where
  ϱ : ℝ
  κ : ℝ
  m : ℝ
  Ro : ℝ
  B : ℝ
  n₀ : ℕ
  M : ℝ → ℝ≥0∞
  w : Fld (Dk ϱ) → Fld (Dk ϱ)
  i : Fld (Dk ϱ) → Fld (Dk ϱ)
  Y : Fld (Dk ϱ) → ℝ
  hm : 32 ≤ m
  hκ : 1 < κ
  hκϱ : κ < ϱ
  hRo : 0 < Ro
  hB : 0 ≤ B
  hBϱ : B + Ro < ϱ
  hBm : B + ϱ / m < Ro
  hM : ∀ t, M t ≠ ⊤
  patch : Patch ϱ ϱ κ 0 (1 / m) M w i Y

/-- Circle averages of a harmonic function. -/
theorem circle_reg {U : Window} {g : ℂ → ℝ} (hg : InnerProductSpace.HarmonicOnNhd g (points U)) {v : ℂ} {ρ : ℝ}
    (hv : (v, ρ) ∈ circleDomain U) : quantumCircle (regular U g) v ρ = g v := by
  have h0 : ChartGood (0 : Fld U) := fun i B k l => ⟨1, one_pos, fun n => ⟨fun _ => 0, uniformContinuous_const, fun _ => rfl, fun x y _ => by
    rw [dist_self]; exact mul_nonneg zero_le_one (pow_nonneg (by unfold qq; positivity) n)⟩⟩
  have h1 := circle_harm h0 hg hv
  have h2 : quantumCircle (0 : Fld U) v ρ = 0 := by
    refine scalarLimit_eq (tendsto_const_nhds.congr fun n => ?_)
    unfold circleTerm; split_ifs <;> rfl
  rwa [add_zero, h2, add_zero] at h1

namespace Env
variable (e : Env)

abbrev D : Window := Dk e.ϱ
theorem mem_D {y : ℂ} : y ∈ e.D ↔ ‖y‖ < e.ϱ := mem_ball_zero_iff
theorem hϱ : 0 < e.ϱ := by linarith [e.hκ, e.hκϱ]
theorem m0 : 0 < e.m := by linarith [e.hm]
theorem logm : 0 < Real.log e.m := Real.log_pos (by linarith [e.hm])

/-- The variance of one step. -/
def T : ℝ≥0 := (Real.log e.m).toNNReal
theorem T_eq : (e.T : ℝ) = Real.log e.m := Real.coe_toNNReal _ e.logm.le
theorem T_pos : 0 < e.T := Real.toNNReal_pos.2 e.logm

/-- The value at the centre of the coarse part, seen at the next scale. -/
def a (h : Fld e.D) : ℝ := quantumCircle (MoT.S03F1.comp e.D (aff 0 (1 / e.m)) h) 0 1

theorem hsub : S01.diskWindow 0 (1 / e.m * e.ϱ) ≤ e.D := fun y hy => by
  have h1 : dist y 0 < 1 / e.m * e.ϱ := hy
  have h2 : 1 / e.m ≤ 1 := by rw [div_le_one e.m0]; linarith [e.hm]
  rw [e.mem_D, ← dist_zero_right]
  exact h1.trans_le (mul_le_of_le_one_left e.hϱ.le h2)

theorem conf : MoT.Conf (aff 0 (1 / e.m)) e.D e.D := conf_to (by have := e.m0; positivity) e.hsub

theorem unit_mem : ((0 : ℂ), (1 : ℝ)) ∈ circleDomain e.D := ⟨one_pos, fun y hy => by
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  refine e.mem_D.2 ?_
  linarith [e.hκ, e.hκϱ]⟩

theorem measurable_a : Measurable e.a := (P40.measurable_circle _ _ _).comp (MoT.S03F1.measurable_comp e.conf)

/-- The coarse part is harmonic at the next scale, and `a` is its value at the centre. -/
theorem harm : ∀ᵐ h ∂S01.diskLaw 0 e.ϱ, ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points e.D) ∧
    MoT.S03F1.comp e.D (aff 0 (1 / e.m)) (e.w h) = regular e.D g ∧ (∀ v : ℂ, ‖v‖ ≤ e.κ → |g v| ≤ e.Y (e.w h)) ∧ e.a (e.w h) = g 0 := by
  filter_upwards [e.patch.harm] with h ⟨g, hg, hr, hY⟩
  exact ⟨g, hg, hr, hY, by rw [a, hr, circle_reg hg e.unit_mem]⟩

/-- **The exact law of one increment.** -/
theorem law_a : (S01.diskLaw 0 e.ϱ).map (fun h => e.a (e.w h)) = gaussianReal 0 e.T := by
  have hP := P53.disk_probability 0 e.hϱ
  have hm0 := e.m0
  have hs : 0 < 1 / e.m := by positivity
  have mA : Measurable fun h => e.a (e.w h) := e.measurable_a.comp e.patch.mw
  have mB : Measurable fun h => quantumCircle (e.i h) 0 1 := (P40.measurable_circle _ _ _).comp e.patch.mi
  have hi : IndepFun (fun h => e.w h) (fun h => e.i h) (S01.diskLaw 0 e.ϱ) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map e.patch.mw.aemeasurable e.patch.mi.aemeasurable, e.patch.law_i e.hϱ e.hϱ]
    exact e.patch.law
  have hind : IndepFun (fun h => e.a (e.w h)) (fun h => quantumCircle (e.i h) 0 1) (S01.diskLaw 0 e.ϱ) :=
    hi.comp e.measurable_a (P40.measurable_circle _ _ _)
  have l1 := circle_law e.hϱ e.unit_mem
  have hd2 : ((0 : ℂ), 1 / e.m * 1) ∈ circleDomain e.D := by
    have := domain_aff hs (z := 0) (U := e.D) e.hsub e.unit_mem
    rwa [show aff 0 (1 / e.m) 0 = 0 by unfold aff; simp] at this
  have l2 := circle_law e.hϱ hd2
  rw [cV_zero e.hϱ, Real.log_one, sub_zero] at l1
  rw [cV_zero e.hϱ, mul_one, Real.log_div one_ne_zero hm0.ne', Real.log_one, zero_sub, sub_neg_eq_add] at l2
  refine gauss_div mA mB hind (v := (Real.log e.ϱ).toNNReal) ?_ ?_
  · have h1 := e.patch.law_i e.hϱ e.hϱ
    rw [show (fun h => quantumCircle (e.i h) 0 1) = (fun h => quantumCircle h 0 1) ∘ e.i from rfl,
      ← Measure.map_map (P40.measurable_circle _ _ _) e.patch.mi, h1]
    exact l1.2
  · have h2 : (fun h => e.a (e.w h)) + (fun h => quantumCircle (e.i h) 0 1) =ᵐ[S01.diskLaw 0 e.ϱ] fun h => quantumCircle h 0 (1 / e.m) := by
      have hci : ∀ᵐ h ∂S01.diskLaw 0 e.ϱ, ChartGood (e.i h) := by
        have := disk_chart e.ϱ
        rw [← e.patch.law_i e.hϱ e.hϱ] at this
        exact ae_of_ae_map e.patch.mi.aemeasurable this
      filter_upwards [e.harm, disk_chart e.ϱ, hci] with h ⟨g, hg, hr, _, ha⟩ hc hc'
      have h3 := circle_comp hc hs e.conf e.unit_mem (domain_aff hs e.hsub e.unit_mem)
      rw [Pi.add_apply, ha, ← circle_harm hc' hg e.unit_mem, ← hr, ← e.patch.split h, h3, mul_one]
      congr 1; unfold aff; simp
    rw [Measure.map_congr h2, l2.2]
    congr 1
    rw [T, ← Real.toNNReal_add e.logm.le l1.1, add_comm]

end Env
end CriticalFK.P348

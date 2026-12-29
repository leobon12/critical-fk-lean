import CriticalFK.P608Moment
import CriticalFK.P459Law
import CriticalFK.P459Mix
import CriticalFK.P170TwoPoint
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! P608: averaging the square moment over the two initial side lengths. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P608
open S07

abbrev MixPoint := (Side → ℝ) × CornerPath

def mixKernel : Kernel (Side → ℝ) CornerPath :=
  ⟨fun z => cornerLaw (z .left, z .right),
    (P165.measurable_cornerLaw P149.L5_1_of).comp
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _))⟩

instance : IsFiniteKernel mixKernel :=
  ⟨⟨1, ENNReal.one_lt_top, fun z => P165.cornerLaw_mass P149.L5_1_of _⟩⟩

lemma measurable_mix_pair : Measurable fun z : Side → ℝ =>
    (cornerLaw (z .left, z .right)).map fun v => (z, v) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have e : (fun z : Side → ℝ => ((cornerLaw (z .left, z .right)).map fun v => (z, v)) A) =
      fun z => mixKernel z (Prod.mk z ⁻¹' A) :=
    funext fun z => Measure.map_apply measurable_prodMk_left hA
  rw [e]
  exact Kernel.measurable_kernel_prodMk_left hA

theorem cornerMix_lintegral {F : MixPoint → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ q, F q ∂S42.cornerMix =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ),
        ENNReal.ofReal ((a + b) ^ (-2 : ℝ)) *
          ∫⁻ v, F (P459.both (a, b), v) ∂cornerLaw (a, b) := by
  have hi : Measurable fun z : Side → ℝ => ∫⁻ v, F (z, v) ∂cornerLaw (z .left, z .right) :=
    hF.lintegral_kernel_prod_right' (κ := mixKernel)
  have hd : Measurable fun z : Side → ℝ => ENNReal.ofReal ((z .left + z .right) ^ (-2 : ℝ)) := by fun_prop
  rw [S42.cornerMix, Measure.lintegral_bind measurable_mix_pair.aemeasurable hF.aemeasurable]
  simp_rw [lintegral_map hF measurable_prodMk_left]
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hi,
    P459.lintegral_side (hd.mul hi)]
  exact lintegral_prod _ ((hd.mul hi).comp P459.measurable_both).aemeasurable

lemma lint_scaled_interval {g : ℝ → ℝ≥0∞} (hg : Measurable g) {s : ℝ} (hs : 0 < s) :
    ∫⁻ b in Ioo 0 s, g b = ENNReal.ofReal s * ∫⁻ u in Ioo (0 : ℝ) 1, g (s * u) := by
  have him : (fun u : ℝ => s * u) '' Ioo (0 : ℝ) 1 = Ioo 0 s := by
    ext b
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨mul_pos hs hu.1, by simpa using mul_lt_mul_of_pos_left hu.2 hs⟩
    · intro hb
      refine ⟨b / s, ⟨div_pos hb.1 hs, (div_lt_one hs).2 hb.2⟩, ?_⟩
      exact mul_div_cancel₀ b hs.ne'
  have hc := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 1)
    (f := fun u : ℝ => s * u) (f' := fun _ => s) measurableSet_Ioo
    (fun u _ => by simpa using ((hasDerivAt_id u).const_mul s).hasDerivWithinAt)
    (fun a _ b _ h => mul_left_cancel₀ hs.ne' h) g
  rw [him, abs_of_pos hs, lintegral_const_mul _ (f := fun u => g (s * u)) (hg.comp (by fun_prop))] at hc
  exact hc

def mixPerim (q : MixPoint) : ℝ≥0∞ := ENNReal.ofReal (q.1 .left + q.1 .right)

lemma measurable_mixPerim : Measurable mixPerim := by unfold mixPerim; fun_prop

theorem cornerMix_square (f : ℝ≥0∞ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ q, f (mixPerim q) * offspringPower false 2 q.2 ∂S42.cornerMix =
      negativeMean 2 * ∫⁻ q, f (mixPerim q) * mixPerim q ^ 2 ∂S42.cornerMix := by
  let M : ℝ × ℝ → ℝ≥0∞ := fun z => ∫⁻ v, offspringPower false 2 v ∂cornerLaw z
  have mM : Measurable M := (Measure.measurable_lintegral (P156.measurable_offspring false 2)).comp
    (P165.measurable_cornerLaw P149.L5_1_of)
  let w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ (-2 : ℝ)) * f (ENNReal.ofReal s)
  have mw : Measurable w := by dsimp [w]; fun_prop
  have first : ∫⁻ q, f (mixPerim q) * offspringPower false 2 q.2 ∂S42.cornerMix =
      ∫⁻ s in Ioi (0 : ℝ), w s * (ENNReal.ofReal s *
        (negativeMean 2 * ENNReal.ofReal (s ^ 2))) := by
    rw [cornerMix_lintegral (F := fun q => f (mixPerim q) * offspringPower false 2 q.2) ((hf.comp measurable_mixPerim).mul
      ((P156.measurable_offspring false 2).comp measurable_snd))]
    simp_rw [mixPerim, P459.both, coordinate, lintegral_const_mul _ (P156.measurable_offspring false 2), ← mul_assoc]
    change (∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), w (a + b) * M (a, b)) = _
    rw [← P170.lint_times (h := fun z => w (z.1 + z.2) * M z) ((mw.comp (measurable_fst.add measurable_snd)).mul mM)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [show ∀ b : ℝ, b + (s - b) = s from fun b => by ring]
    rw [lintegral_const_mul _ (f := fun b => M (b, s - b)) (mM.comp (by fun_prop)),
      lint_scaled_interval (g := fun b => M (b, s - b)) (mM.comp (by fun_prop)) hs]
    simp only [mul_assoc]
    congr 2
    rw [← negative_square_scale hs, P156.uniform_lint P149.L5_1_of s (P156.measurable_offspring false 2)]
    apply lintegral_congr
    intro u
    congr 2
    ring
  have second : ∫⁻ q, f (mixPerim q) * mixPerim q ^ 2 ∂S42.cornerMix =
      ∫⁻ s in Ioi (0 : ℝ), w s * (ENNReal.ofReal s * ENNReal.ofReal (s ^ 2)) := by
    rw [cornerMix_lintegral (F := fun q => f (mixPerim q) * mixPerim q ^ 2) ((hf.comp measurable_mixPerim).mul (measurable_mixPerim.pow_const 2))]
    have hq : ∀ a ∈ Ioi (0 : ℝ), ∀ b ∈ Ioi (0 : ℝ),
        ENNReal.ofReal ((a + b) ^ (-2 : ℝ)) *
          (∫⁻ v, f (mixPerim (P459.both (a, b), v)) * mixPerim (P459.both (a, b), v) ^ 2 ∂cornerLaw (a, b)) =
        w (a + b) * ENNReal.ofReal ((a + b) ^ 2) := by
      intro a ha b hb
      have := (P149.L5_1_of.2 (a, b) ⟨ha, hb⟩).1.1
      simp [mixPerim, P459.both, coordinate, w, ENNReal.ofReal_pow (add_pos ha hb).le, mul_assoc]
    rw [setLIntegral_congr_fun measurableSet_Ioi fun a ha =>
      setLIntegral_congr_fun measurableSet_Ioi fun b hb => hq a ha b hb]
    rw [← P170.lint_times (h := fun z => w (z.1 + z.2) * ENNReal.ofReal ((z.1 + z.2) ^ 2)) ((mw.comp (measurable_fst.add measurable_snd)).mul
      (((measurable_fst.add measurable_snd).pow_const 2).ennreal_ofReal))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [show ∀ b : ℝ, b + (s - b) = s from fun b => by ring]
    simp [mul_assoc, mul_comm, mul_left_comm]
  rw [first, second, ← lintegral_const_mul _ (f := fun s => w s * (ENNReal.ofReal s * ENNReal.ofReal (s ^ 2))) (mw.mul
    (measurable_id.ennreal_ofReal.mul ((measurable_id.pow_const 2).ennreal_ofReal)))]
  exact lintegral_congr fun s => by ring

end CriticalFK.P608

#print axioms CriticalFK.P608.cornerMix_square

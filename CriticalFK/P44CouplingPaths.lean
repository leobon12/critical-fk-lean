import CriticalFK.S01StatementsCylinder
import MoT.S04C3B

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P44
open S01

theorem measurable_condPos_general {A : Type} [MeasurableSpace A]
    (a : A → ℝ) (w : A → VectorPath) (t : A → ℝ≥0)
    (ha : Measurable a) (hw : Measurable w) (ht : Measurable t) :
    Measurable (fun x => MoT.condPos 1 (a x) (w x) (t x)) := by
  have he (i : Fin 3) : Measurable (fun x => w x i (t x)) := by
    have hg : Measurable (fun x => (w x i, t x)) :=
      ((measurable_pi_apply i).comp hw).prodMk ht
    exact MoT.measurable_eval_path.comp hg
  have ht' : Measurable (fun x => (t x : ℝ)) := measurable_coe_nnreal_real.comp ht
  unfold MoT.condPos
  exact (((((he 0).const_mul _).add (ha.mul ht')).pow_const 2).add
    (((he 1).pow_const 2).const_mul 1) |>.add (((he 2).pow_const 2).const_mul 1)).sqrt

/-- Evaluation of the radial path is jointly measurable in drift, sample and time. -/
theorem measurable_radialDeficit :
    Measurable (fun x : ℝ × ShapeSample × ℝ => radialDeficit x.1 x.2.1 x.2.2) := by
  have hp : Measurable (fun x : ℝ × ShapeSample × ℝ => MoT.condPos 1 x.1 x.2.1.1 x.2.2.toNNReal) :=
    measurable_condPos_general _ _ _ measurable_fst measurable_snd.fst.fst measurable_snd.snd.real_toNNReal
  have hn : Measurable (fun x : ℝ × ShapeSample × ℝ => MoT.condPos 1 x.1 x.2.1.2.1 (-x.2.2).toNNReal) :=
    measurable_condPos_general _ _ _ measurable_fst measurable_snd.fst.snd.fst measurable_snd.snd.neg.real_toNNReal
  exact hp.ite (measurableSet_le measurable_const measurable_snd.snd) hn

/-- Brownian starting values vanish simultaneously in all six coordinates. -/
theorem radial_starts_ae : ∀ᵐ ω ∂shapeLaw,
    (∀ i, ω.1 i 0 = 0) ∧ ∀ i, ω.2.1 i 0 = 0 := by
  have hv : ∀ᵐ w ∂vectorWiener, ∀ i, w i 0 = 0 :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 3 => MoT.wiener) i).ae
      MoT.isWiener_wiener.toIsPreBrownianReal.eval_zero_ae_eq_zero
  exact (Measure.quasiMeasurePreserving_fst.ae hv).and
    (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hv))

/-- Starting at zero makes the two continuous halves join at the origin. -/
theorem radial_continuous {ω : ShapeSample}
    (hω : (∀ i, ω.1 i 0 = 0) ∧ ∀ i, ω.2.1 i 0 = 0) (a : ℝ) :
    Continuous (radialDeficit a ω) ∧ radialDeficit a ω 0 = 0 := by
  constructor
  · unfold radialDeficit
    apply ((MoT.continuous_condPos 1 a ω.1).comp continuous_real_toNNReal).if_le
      ((MoT.continuous_condPos 1 a ω.2.1).comp (continuous_real_toNNReal.comp continuous_neg))
      continuous_const continuous_id
    intro t ht
    change 0 = t at ht
    subst t
    simp [MoT.condPos, hω.1, hω.2]
  · simp [radialDeficit, MoT.condPos, hω.1]

/-- Reverse triangle inequality with two fixed transverse coordinates. -/
theorem sqrt_coord_lipschitz (x y z w : ℝ) :
    |Real.sqrt (x ^ 2 + z ^ 2 + w ^ 2) - Real.sqrt (y ^ 2 + z ^ 2 + w ^ 2)| ≤ |x - y| := by
  let c := Real.sqrt (z ^ 2 + w ^ 2)
  have hc : c ^ 2 = z ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hn (r : ℝ) : ‖(⟨r, c⟩ : ℂ)‖ = Real.sqrt (r ^ 2 + z ^ 2 + w ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    dsimp only
    rw [← sq, ← sq, hc, ← add_assoc]
  have hd : (⟨x, c⟩ : ℂ) - ⟨y, c⟩ = ((x - y : ℝ) : ℂ) := by apply Complex.ext <;> simp
  simpa only [hn, hd, Complex.norm_real, Real.norm_eq_abs] using
    abs_norm_sub_norm_le (⟨x, c⟩ : ℂ) (⟨y, c⟩ : ℂ)

/-- Changing the vector drift changes its norm by at most drift times time. -/
theorem condPos_drift_lipschitz (w : VectorPath) (a b : ℝ) (t : ℝ≥0) :
    |MoT.condPos 1 a w t - MoT.condPos 1 b w t| ≤ |a - b| * (t : ℝ) := by
  simpa only [MoT.condPos, Real.sqrt_one, one_mul, add_sub_add_left_eq_sub,
    ← sub_mul, abs_mul, NNReal.abs_eq] using
    sqrt_coord_lipschitz (w 0 t + a * t) (w 0 t + b * t) (w 1 t) (w 2 t)

/-- The deterministic Lipschitz estimate holds even outside the Wiener full set. -/
theorem radial_drift_lipschitz (ω : ShapeSample) (a b t : ℝ) :
    |radialDeficit a ω t - radialDeficit b ω t| ≤ |a - b| * |t| := by
  unfold radialDeficit
  split_ifs with ht
  · simpa [Real.toNNReal_of_nonneg ht, abs_of_nonneg ht] using condPos_drift_lipschitz ω.1 a b t.toNNReal
  · have hn : 0 ≤ -t := by linarith
    simpa [Real.toNNReal_of_nonneg hn, abs_of_neg (lt_of_not_ge ht)] using
      condPos_drift_lipschitz ω.2.1 a b (-t).toNNReal

end CriticalFK.P44

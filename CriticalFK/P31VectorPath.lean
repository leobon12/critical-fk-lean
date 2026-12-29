import CriticalFK.P31JumpStopping

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

def vectorPath (w : Fin 2 → Path) : GMCTilings.CadlagPath 2 where
  toFun t := WithLp.toLp 2 ![eval (w 0) t, eval (w 1) t]
  cadlag := (cadlag_eval (w 0)).continuous_comp₂ (φ := fun a b : ℝ =>
    WithLp.toLp 2 (![a, b] : Fin 2 → ℝ)) (cadlag_eval (w 1)) (by
      apply (PiLp.continuous_toLp 2 _).comp
      apply continuous_pi
      intro i
      fin_cases i <;> fun_prop)

@[simp] lemma vectorPath_apply (w : Fin 2 → Path) (t : ℝ≥0) (i : Fin 2) :
    vectorPath w t i = eval (w i) t := by
  fin_cases i <;> rfl

lemma measurable_eval_path (t : ℝ≥0) : Measurable (fun w : Path => eval w t) :=
  (measurable_pi_apply 0).comp ((WithLp.measurable_ofLp 2 _).comp
    (GMCTilings.CadlagPath.measurable_eval t))

lemma measurable_vectorPath {Ω : Type*} [MeasurableSpace Ω] {Y : Fin 2 → Ω → Path}
    (hY : ∀ i, Measurable (Y i)) : Measurable (fun ω => vectorPath (fun i => Y i ω)) := by
  apply GMCTilings.CadlagPath.measurable_of_forall_eval
  intro t
  apply (WithLp.measurable_toLp 2 _).comp
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i <;> exact (measurable_eval_path t).comp (hY _)

lemma vector_norm_bound {x y : EuclideanSpace ℝ (Fin 2)} {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ i, |x i - y i| ≤ u) : ‖x - y‖ ≤ 2 * u := by
  have h0 := (sq_le_sq₀ (abs_nonneg (x 0 - y 0)) hu).mpr (h 0)
  have h1 := (sq_le_sq₀ (abs_nonneg (x 1 - y 1)) hu).mpr (h 1)
  simp only [sq_abs] at h0 h1
  have he := EuclideanSpace.real_norm_sq_eq (x - y)
  simp only [Fin.sum_univ_two, PiLp.sub_apply] at he
  nlinarith [norm_nonneg (x - y)]

lemma vector_edist_bound {x y : GMCTilings.CadlagPath 2} {N : ℕ} {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ t ≤ (N : ℝ≥0), ∀ i, |x t i - y t i| ≤ u) :
    edist x y ≤ ENNReal.ofReal (2 * u) + (2 : ℝ≥0∞)⁻¹ ^ N := by
  apply (GMCTilings.CadlagPath.edist_le_luDist x y).trans
  apply GMCTilings.CadlagPath.luDist_le_of_forall_le
  intro t ht
  rw [edist_dist, dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (vector_norm_bound hu (h t ht))

end CriticalFK.P31

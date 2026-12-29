import CriticalFK.S12StatementsPrimary
import CriticalFK.I01StandardPaths
import BrownianMotion.StochasticIntegral.Cadlag

/-! D7.1: the standard Borel primary carrier and the measurable stopped,
rescaled path cylinders. These facts hold independently of any experiment. -/

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Classical

namespace CriticalFK.P444
open S12

/-- Countable products, cemetery sums, and all the numerical and discrete
coordinates preserve the standard Borel property. -/
theorem D7_1_borel_of : CriticalFK.S12.D7_1_borel :=
  I01.primaryInput_standard

/-- Evaluation remains measurable when both the J1 path and time vary. -/
lemma measurable_path_eval : Measurable (fun p : SidePath × ℝ≥0 => p.1 p.2) := by
  have hm : Measurable (fun w : SidePath =>
      (⟨w.toFun, w.cadlag⟩ : MoT.Lev.CadPath (EuclideanSpace ℝ (Fin 2)))) :=
    (Measurable.of_eval GMCTilings.CadlagPath.measurable_eval).subtype_mk
  exact MoT.Lev.measurable_cadEval.comp ((hm.comp measurable_fst).prodMk measurable_snd)

/-- The stopped rescaling is càdlàg even at horizon zero and when the
original path jumps at the horizon. -/
lemma cylinder_cadlag (w : SidePath) (h : ℝ≥0) :
    IsCadlag (fun u : ℝ≥0 => w (h * min u 1)) := by
  apply w.cadlag.comp_of_monotone_of_continuous
  · intro u v huv
    exact mul_le_mul_of_nonneg_left (min_le_min_right 1 huv) zero_le
  · fun_prop

/-- The fallback in the total definition is never used. -/
lemma cylinderPath_eval (w : SidePath) (h u : ℝ≥0) :
    cylinderPath w h u = w (h * min u 1) := by
  have H : ∃ p : SidePath, ∀ u : ℝ≥0, p u = w (h * min u 1) :=
    ⟨⟨fun u => w (h * min u 1), cylinder_cadlag w h⟩, fun _ => rfl⟩
  simpa only [cylinderPath, dite_eq_left H] using H.choose_spec u

lemma measurable_cylinderPath :
    Measurable (fun p : SidePath × ℝ≥0 => cylinderPath p.1 p.2) := by
  apply GMCTilings.CadlagPath.measurable_of_forall_eval
  intro u
  simp only [cylinderPath_eval]
  exact measurable_path_eval.comp
    (measurable_fst.prodMk (measurable_snd.mul_const (min u 1)))

/-- Exact stopped evaluations and joint measurability, without testing
terminal lifetimes. -/
theorem D7_1_cylinders_of : CriticalFK.S12.D7_1_cylinders :=
  ⟨measurable_cylinderPath, cylinderPath_eval⟩

end CriticalFK.P444

import CriticalFK.P162Adapters
import CriticalFK.P34Reduce

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P421
open S08

def coordinateMaximum (x : VectorPath) (a : Fin 2) (T : ℝ≥0) : ℝ :=
  S22.pathMaximum (fun t => x t a) T

def vectorSurvives (x : VectorPath) (b : Finset (Fin 2)) (σ : ℝ)
    (T : ℝ≥0) (u : ℝ) : Prop :=
  ∀ a ∈ b, ∀ t ≤ T, -u ≤ σ * x t a

lemma coordinate_cadlag (x : VectorPath) (a : Fin 2) :
    IsCadlag (fun t => x t a) :=
  x.cadlag.continuous_comp (PiLp.continuous_apply 2 _ a)

lemma coordinate_abs_cadlag (x : VectorPath) (a : Fin 2) :
    IsCadlag (fun t => |x t a|) :=
  (coordinate_cadlag x a).continuous_comp continuous_abs

lemma coordinateMaximum_nonneg (x : VectorPath) (a : Fin 2) (T : ℝ≥0) :
    0 ≤ coordinateMaximum x a T :=
  (abs_nonneg _).trans (P34.le_sup (coordinate_abs_cadlag x a) (s := 0) zero_le)

lemma abs_coordinate_le_maximum (x : VectorPath) (a : Fin 2) {t T : ℝ≥0}
    (ht : t ≤ T) : |x t a| ≤ coordinateMaximum x a T :=
  P34.le_sup (coordinate_abs_cadlag x a) ht

lemma measurable_coordinateMaximum (a : Fin 2) (T : ℝ≥0) :
    Measurable (fun x => coordinateMaximum x a T) :=
  P34.measurable_sup (fun t =>
    (((PiLp.continuous_apply 2 _ a).measurable).comp
      (GMCTilings.CadlagPath.measurable_eval t)).abs)
    (fun x => coordinate_abs_cadlag x a) T

lemma measurableSet_vectorSurvives (b : Finset (Fin 2)) (σ : ℝ) (T : ℝ≥0) (u : ℝ) :
    MeasurableSet {x | vectorSurvives x b σ T u} := by
  have he : {x | vectorSurvives x b σ T u} =
      ⋂ a ∈ b, {x | S22.pathSupremum (fun t => -σ * x t a) T ≤ u} := by
    ext x
    simp only [mem_setOf_eq, vectorSurvives, mem_iInter]
    constructor
    · intro h a ha
      exact P34.sup_le (fun t ht => by have := h a ha t ht; linarith)
    · intro h a ha t ht
      have hc : IsCadlag (fun t => -σ * x t a) :=
        (coordinate_cadlag x a).continuous_comp (continuous_const.mul continuous_id)
      have := (P34.le_sup hc ht).trans (h a ha)
      linarith
  rw [he]
  refine .iInter fun a => .iInter fun _ => measurableSet_le ?_ measurable_const
  apply P34.measurable_sup
  · intro t
    exact measurable_const.mul ((PiLp.continuous_apply 2 _ a).measurable.comp
      (GMCTilings.CadlagPath.measurable_eval t))
  · intro x
    exact (coordinate_cadlag x a).continuous_comp (continuous_const.mul continuous_id)

lemma coordinate_dist_le (x y : EuclideanSpace ℝ (Fin 2)) (a : Fin 2) :
    |x a - y a| ≤ dist x y := by
  simpa only [dist_eq_norm, Real.norm_eq_abs, PiLp.sub_apply] using
    PiLp.norm_apply_le (x - y) a

/-- A fixed enlargement of the horizon absorbs the time changes in local J1. -/
lemma eventually_path_comparison {z : ℕ → VectorPath} {x : VectorPath}
    (hz : Tendsto z atTop (𝓝 x)) {s S t : ℝ≥0} (hs : s < S)
    {u : ℝ} (hu : 0 < u) (b : Finset (Fin 2)) {σ : ℝ} (hσ : |σ| = 1) :
    ∀ᶠ n in atTop,
      (vectorSurvives (z n) b σ S u → vectorSurvives x b σ s (2*u)) ∧
      ∀ a, coordinateMaximum (z n) a t ≤ coordinateMaximum x a (t+1) + 1 := by
  let ε := min u (min ((S : ℝ) - s) 1)
  have hε : 0 < ε := lt_min hu (lt_min (sub_pos.mpr (by exact_mod_cast hs)) zero_lt_one)
  have hεu : ε ≤ u := min_le_left _ _
  have hεs : ε ≤ (S : ℝ) - s := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [(GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp hz)
    ε hε (max s (t+1))] with n hn
  obtain ⟨l, hl, hclose⟩ := hn
  constructor
  · intro h a ha r hr
    have hlr : l r ≤ S := by
      have h1 := (abs_le.mp (hl r)).2
      have h2 : (r : ℝ) ≤ s := by exact_mod_cast hr
      have : (l r : ℝ) ≤ S := by linarith
      exact_mod_cast this
    have hc := (coordinate_dist_le (z n (l r)) (x r) a).trans
      (hclose r (hr.trans (le_max_left _ _)))
    have hc' : |σ * (z n (l r) a - x r a)| ≤ ε := by rwa [abs_mul, hσ, one_mul]
    have h1 := (abs_le.mp hc').2
    have h2 := h a ha (l r) hlr
    nlinarith
  · intro a
    apply P34.sup_le
    intro r hr
    let v := l.symm r
    have hv : v ≤ t+1 := by
      have h1 := (abs_le.mp (hl v)).1
      have he : l v = r := l.apply_symm_apply r
      rw [he] at h1
      have h2 : (r : ℝ) ≤ t := by exact_mod_cast hr
      have : (v : ℝ) ≤ (t : ℝ)+1 := by linarith
      exact_mod_cast this
    have hc := (coordinate_dist_le (z n (l v)) (x v) a).trans
      (hclose v (hv.trans (le_max_right _ _)))
    rw [l.apply_symm_apply] at hc
    have h1 := abs_sub_abs_le_abs_sub (z n r a) (x v a)
    have h2 := abs_coordinate_le_maximum x a hv
    linarith

end CriticalFK.P421

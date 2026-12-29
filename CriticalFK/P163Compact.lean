import CriticalFK.P163Stopping
import Mathlib.Topology.Sequences

/-! The positive compact-survival condition persists at a continuous cut.
This is the support calculation needed for arbitrary Borel continuity tests. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08

lemma tendsto_vector_eval {X : ℕ → VectorPath} {x : VectorPath} {h : ℝ≥0}
    (hX : Tendsto X atTop (𝓝 x)) (hc : ContinuousAt (fun t => x t) h) :
    Tendsto (fun n => X n h) atTop (𝓝 (x h)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp hX
      (min (ε / 4) (min (δ / 2) (1 / 2))) (by positivity) (h + 1))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨l, hl, hx⟩ := hN n hn
  have hu : dist (l.symm h) h < δ := by
    rw [NNReal.dist_eq, abs_sub_comm]
    have hb := hl (l.symm h)
    rw [l.apply_symm_apply] at hb
    exact hb.trans_lt ((min_le_right _ _).trans_lt
      ((min_le_left _ _).trans_lt (by linarith)))
  have hs : l.symm h ≤ h + 1 := by
    have hb := (abs_le.mp (hl (l.symm h))).2
    have hb' := (abs_le.mp (hl (l.symm h))).1
    rw [l.apply_symm_apply] at hb hb'
    have hh : min (ε / 4) (min (δ / 2) (1 / 2)) ≤ 1 / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
    linarith
  have ha := hx (l.symm h) hs
  rw [l.apply_symm_apply] at ha
  calc
    dist (X n h) (x h) ≤ dist (X n h) (x (l.symm h)) +
        dist (x (l.symm h)) (x h) := dist_triangle _ _ _
    _ < ε := by
      have := min_le_left (ε / 4) (min (δ / 2) (1 / 2))
      linarith [hd hu]

lemma compact_limit_before {X : ℕ → VectorPath} {x : VectorPath}
    {h t : ℝ≥0} {δ M : ℝ} (hX : Tendsto X atTop (𝓝 x))
    (hbox : ∀ n, CompactSurvival h δ M (X n)) (ht : t < h) (i : Fin 2) :
    x t i ∈ Icc δ M := by
  have hth : (t : ℝ) < h := by exact_mod_cast ht
  have hb : ∀ ε : ℝ, 0 < ε → δ - ε ≤ x t i ∧ x t i ≤ M + ε := by
    intro ε hε
    obtain ⟨n, l, hl, hx⟩ := (GMCTilings.CadlagPath.tendsto_iff_forall_timeChange.mp hX
      (min ε (((h : ℝ) - t) / 2)) (by positivity) h).exists
    have hlt : l t ≤ h := by
      have ha := (abs_le.mp (hl t)).2
      have hh := min_le_right ε (((h : ℝ) - t) / 2)
      rw [← NNReal.coe_le_coe]
      linarith
    have hd := (PiLp.dist_apply_le (X n (l t)) (x t) i).trans
      ((hx t ht.le).trans (min_le_left _ _))
    rw [Real.dist_eq, abs_le] at hd
    have hh := hbox n (l t) hlt i
    constructor <;> linarith [hh.1, hh.2.1]
  constructor
  · exact le_of_forall_pos_le_add fun ε hε => by linarith [(hb ε hε).1]
  · exact le_of_forall_pos_le_add fun ε hε => (hb ε hε).2

lemma compact_closure_values {A : Set VectorPath} {x : VectorPath}
    {h : ℝ≥0} {δ M : ℝ}
    (ha : A ⊆ {p | CompactSurvival h δ M p}) (hx : x ∈ closure A)
    (hc : ContinuousAt (fun t => x t) h) :
    ∀ t ≤ h, ∀ i : Fin 2, x t i ∈ Icc δ M := by
  obtain ⟨X, hXA, hX⟩ := mem_closure_iff_seq_limit.mp hx
  intro t ht i
  rcases ht.eq_or_lt with rfl | ht
  · have hlim := (PiLp.continuous_apply 2 _ i).continuousAt.tendsto.comp
      (tendsto_vector_eval hX hc)
    exact isClosed_Icc.mem_of_tendsto hlim
      (Eventually.of_forall fun n => ⟨(ha (hXA n) t le_rfl i).1,
        (ha (hXA n) t le_rfl i).2.1⟩)
  · exact compact_limit_before hX (fun n => ha (hXA n)) ht i

#print axioms compact_closure_values
end CriticalFK.P163

import CriticalFK.P163PathRecords
import CriticalFK.P165Coalesce

/-! Positive compact-prefix boxes cover every preterminal part of a regular
corner path. The horizon is chosen below the particular path's lifetime. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08
attribute [local instance] vectorMetric

lemma regular_prefix_bounds {v : S07.CornerPath} (hv : S07.CornerRegular v)
    {h : ℝ≥0} (hh : (h : ℝ≥0∞) < v.1) :
    ∃ δ > (0 : ℝ), ∃ B : ℝ, ∀ t, ∀ i : Fin 2,
      (stopVector h (vectorVersion v.2)) t i ∈ Icc δ B := by
  obtain ⟨d₀, hd₀, h₀⟩ := P165.away_of_regular hv .left h hh
  obtain ⟨d₁, hd₁, h₁⟩ := P165.away_of_regular hv .right h hh
  obtain ⟨B, -, hB⟩ := GMCTilings.CadlagPath.exists_bound (vectorVersion v.2) h
  refine ⟨min d₀ d₁, lt_min hd₀ hd₁, B, fun t i => ?_⟩
  rw [P162.stopVector_eval]
  constructor
  · have he : vectorVersion v.2 (min t h) = P162.pairVector (v.2.val (min t h)) := by
      rw [P162.vector_eq_pair, P162.vectorVersion_eval]
    rw [he]
    fin_cases i
    · exact (min_le_left _ _).trans (h₀ _ (min_le_right _ _))
    · exact (min_le_right _ _).trans (h₁ _ (min_le_right _ _))
  · exact (le_abs_self _).trans ((PiLp.norm_apply_le _ i).trans (hB _ (min_le_right _ _)))

lemma regular_record_box {v : S07.CornerPath} (hv : S07.CornerRegular v)
    (q : ℚ) (hh : (Real.toNNReal (q : ℝ) : ℝ≥0∞) < v.1) :
    ∃ k : ℕ, 0 < boxBump (Real.toNNReal (q : ℝ)) ((k : ℝ) + 2)⁻¹ ((k : ℝ) + 2)
      (stopVector (Real.toNNReal (q : ℝ)) (vectorVersion v.2)) := by
  let h := Real.toNNReal (q : ℝ)
  obtain ⟨δ, hδ, B, hb⟩ := regular_prefix_bounds hv hh
  obtain ⟨k, hk⟩ := exists_nat_gt (max (2 / δ) (B + δ))
  have hk₀ : 0 < (k : ℝ) + 2 := by positivity
  have hk₁ : 2 / δ < (k : ℝ) + 2 := by
    have := (le_max_left (2 / δ) (B + δ)).trans_lt hk
    linarith
  have hk₂ : B + δ < (k : ℝ) + 2 := by
    have := (le_max_right (2 / δ) (B + δ)).trans_lt hk
    linarith
  have hlow : ((k : ℝ) + 2)⁻¹ < δ / 2 := by
    rw [inv_eq_one_div]
    apply (div_lt_iff₀ hk₀).mpr
    have := (div_lt_iff₀ hδ).mp hk₁
    nlinarith
  refine ⟨k, boxBump_pos (inv_pos.mpr hk₀) ?_⟩
  apply compact_interior (H := h + 1) (a := δ / 2) (lt_add_one h) (half_pos hδ)
  intro t ht i
  have ht' := hb t i
  constructor <;> linarith [ht'.1, ht'.2]

#print axioms regular_record_box
end CriticalFK.P163

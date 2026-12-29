import CriticalFK.P1759Defs

/-! P1759: the levels of a spot lie inside it and exhaust it; the levels of a shell are images of those of the prototype. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1759
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P557 CriticalFK.P701 CriticalFK.P1602

theorem room_compl {U : Window} (h : LeavesRoom U) : ((U : Set ℂ)ᶜ).Nonempty := by
  obtain ⟨V, -, ⟨z, hz⟩, hd⟩ := h
  exact ⟨z, fun hU => hd.le_bot ⟨hz, hU⟩⟩

theorem inner_inside {U : Window} (_ : LeavesRoom U) (k : ℕ) : P598.Inside (inner U k) U := by
  have hc : closure (inner U k : Set ℂ) ⊆ {z : ℂ | ‖z‖ ≤ k + 1 ∧ 1 / ((k : ℝ) + 1) ≤ Metric.infDist z (U : Set ℂ)ᶜ} :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const (Metric.continuous_infDist_pt _)))
  refine ⟨(isCompact_closedBall (0 : ℂ) (k + 1)).of_isClosed_subset isClosed_closure fun z hz => ?_, fun z hz => ?_⟩
  · simpa using (hc hz).1
  · by_contra hU
    have h1 := (hc hz).2
    rw [Metric.infDist_zero_of_mem (show z ∈ (U : Set ℂ)ᶜ from hU)] at h1
    have : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith

theorem inner_exhausts {U : Window} (h : LeavesRoom U) {O : Window} (hO : P598.Inside O U) :
    ∃ K, ∀ k ≥ K, closure (O : Set ℂ) ⊆ inner U k := by
  obtain ⟨hc, hs⟩ := hO
  rcases (closure (O : Set ℂ)).eq_empty_or_nonempty with he | hne
  · exact ⟨0, fun k _ => by rw [he]; exact empty_subset _⟩
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  obtain ⟨z, hz, hmin⟩ := hc.exists_isMinOn hne (Metric.continuous_infDist_pt (U : Set ℂ)ᶜ).continuousOn
  have hpos : 0 < Metric.infDist z (U : Set ℂ)ᶜ :=
    (U.isOpen.isClosed_compl.notMem_iff_infDist_pos (room_compl h)).1 fun hc => hc (hs hz)
  obtain ⟨K₁, h1⟩ := exists_nat_gt R
  obtain ⟨K₂, h2⟩ := exists_nat_one_div_lt hpos
  refine ⟨max K₁ K₂, fun k hk w hw => ⟨?_, ?_⟩⟩
  · have : (K₁ : ℝ) ≤ k := by exact_mod_cast (le_max_left _ _).trans hk
    linarith [hR w hw]
  · have h3 : (K₂ : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
    exact ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt h2).trans_le (hmin hw)

theorem radius_pos (c : GridCode) : 0 < (ringAt c).radius := by
  change (0 : ℝ) < (ringGeometry.base : ℝ) ^ (-(c.1 : ℤ))
  exact zpow_pos (by norm_num [ringGeometry]) _

theorem level_shell (c : GridCode) (k : ℕ) :
    (level (.shell c) k : Set ℂ) = (fun w => shellShift c + ((ringAt c).radius : ℂ) * w) '' (level .proto k : Set ℂ) := by
  have hr : ((ringAt c).radius : ℂ) ≠ 0 := by exact_mod_cast (radius_pos c).ne'
  ext w
  constructor
  · intro hw
    exact ⟨_, hw, by field_simp; ring⟩
  · rintro ⟨v, hv, rfl⟩
    change (shellShift c + ((ringAt c).radius : ℂ) * v - shellShift c) / ((ringAt c).radius : ℂ) ∈ (inner protoWindow k : Set ℂ)
    have e : (shellShift c + ((ringAt c).radius : ℂ) * v - shellShift c) / ((ringAt c).radius : ℂ) = v := by
      field_simp; ring
    rw [e]; exact hv

end CriticalFK.P1759

import CriticalFK.P2130Count
import CriticalFK.P2051Plan

/-! P2130: `P2051.Gap4` (rims carry large loops) and `P1856.Gap6` (most contacts see a large loop). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2130
open I01 S03 P1856

/-- One bound for all rings of a list of requests. -/
theorem cut_exists (l : List MosaicRequest) : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ r ∈ l, ∀ a κ, P1481.FaceLike r a κ → 0 < κ → κ₀ ≤ κ := by
  induction l with
  | nil => exact ⟨1, one_pos, fun r h => by simp at h⟩
  | cons r l ih =>
    obtain ⟨κ₀, h0, h1⟩ := ih
    by_cases h : ∃ a κ, P1481.FaceLike r a κ ∧ 0 < κ
    · obtain ⟨a, κ, h2, h3⟩ := h
      refine ⟨min κ₀ κ, lt_min h0 (by exact_mod_cast h3), fun r' hr' a' κ' h4 h5 => ?_⟩
      rcases List.mem_cons.1 hr' with rfl | hr'
      · have : κ' = κ := by
          rcases h2 with h2 | ⟨t, u, h2⟩ <;> rcases h4 with h4 | ⟨t', u', h4⟩ <;> cases h2.symm.trans h4 <;> rfl
        rw [this]; exact min_le_right _ _
      · exact (min_le_left _ _).trans (h1 r' hr' a' κ' h4 h5)
    · refine ⟨κ₀, h0, fun r' hr' a' κ' h4 h5 => ?_⟩
      rcases List.mem_cons.1 hr' with rfl | hr'
      · exact absurd ⟨a', κ', h4, h5⟩ h
      · exact h1 r' hr' a' κ' h4 h5

/-- Both counts in one scene. -/
def Good (S : Scene) (ε δ : ℝ) : Prop :=
  ({a | S.LooseAt δ a}.encard : ℝ≥0∞) ≤ ENNReal.ofReal (ε * S.real.scale) ∧
  ({a | ∃ t, S.flag a = some t ∧ (∃ y p, P2051.Rim S a y p) ∧ (S.loopSize t : ℝ≥0∞) ≤ ENNReal.ofReal (δ * S.real.scale)}.encard : ℝ≥0∞) ≤ ENNReal.ofReal (ε * S.real.scale)

theorem encard_real {s : Set Spot} {n : ℕ} {b : ℝ} (h1 : s.encard ≤ n) (h2 : (n : ℝ) ≤ b) : (s.encard : ℝ≥0∞) ≤ ENNReal.ofReal b := by
  have h3 : (s.encard : ℝ≥0∞) ≤ ((n : ℕ∞) : ℝ≥0∞) := by exact_mod_cast h1
  refine h3.trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal h2

theorem sep_subset_right' (p q : Spot → Prop) : {a | p a ∧ q a} ⊆ {a | q a} := fun _ h => h.2

/-- **Outside a small mass both counts are small**: no covering is needed. -/
theorem central (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (C : Case) (bound : ℕ) {ε : ℝ} (hε : 0 < ε) {θ : ℝ≥0∞} (hθ : θ ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, C.stage bound j {s | ¬ Good (C.scene j s) ε δ} ≤ θ := by
  set K : ℕ := (C.c.groups.getD C.b.val []).length + 1 with hK
  have hK0 : (0 : ℝ) < K := by exact_mod_cast Nat.succ_pos _
  set ε' : ℝ := ε / (208 * K) with hε'
  have h0 : 0 < ε' := by positivity
  obtain ⟨n, hn⟩ := poor_likely h1 h3 C bound h0 hθ
  obtain ⟨κ₀, hκ, hcut⟩ := cut_exists (mosaicRequests C.c.key.requests)
  obtain ⟨mf, -⟩ := P865.Products.surface_measurable C.blocks.1
  obtain ⟨X, -, -⟩ := P1468.kind_ae h1 h3 (P599.marked_of_surface C.kind C.x C.blocks.1)
  refine ⟨min κ₀ (1 / (n + 1)), by positivity, ?_⟩
  filter_upwards [hn, X.scale.eventually_ge_atTop (max 1 (1 / ε'))] with j q1 q2
  have hP : 1 ≤ C.x.primary.scale j := (le_max_left _ _).trans q2
  have hP0 : 0 < C.x.primary.scale j := one_pos.trans_le hP
  have hP1 : 1 ≤ ε' * C.x.primary.scale j := by
    have := (le_max_right _ _).trans q2
    rwa [div_le_iff₀ h0, mul_comm] at this
  have hE := P1115.event_measurable C.x.primary C.c bound j (mf j)
  have key : {s | ¬ Good (C.scene j s) ε (min κ₀ (1 / (n + 1)))} ⊆ Poor C.x.primary C.c.key.requests ε' n j ∪ (finiteChartEvent C.x.primary C.c bound j)ᶜ := by
    intro s hs
    by_contra hn'
    rw [mem_union, not_or, notMem_compl_iff] at hn'
    obtain ⟨b1, b2⟩ := hn'
    apply hs
    obtain ⟨b3, b4⟩ := not_or.1 b1
    have hS : Sound (C.scene j s) := ⟨C.sep, b2.2⟩
    have hd : min κ₀ (1 / (n + 1)) * C.x.primary.scale j ≤ C.x.primary.scale j / (n + 1) := by
      calc _ ≤ 1 / (n + 1) * C.x.primary.scale j := by gcongr; exact min_le_right _ _
        _ = _ := by ring
    set N := ⌊ε' * C.x.primary.scale j⌋₊
    have hR : Rich (C.scene j s) (min κ₀ (1 / (n + 1)) * (C.scene j s).real.scale) N := by
      refine ⟨mul_nonneg (by positivity) hP0.le, fun r hr a κ h4 h5 => ?_, ?_, fun p hp hr s' => ?_⟩
      · exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hcut r hr a κ h4 h5)) hP0.le
      · exact hd.trans_lt (not_le.1 b4)
      · refine Nat.le_floor ?_
        by_contra h
        exact b3 (heavy_mono hd ⟨p, hp, hr, s', not_le.1 h⟩)
    have hN : (N : ℝ) ≤ ε' * C.x.primary.scale j := Nat.floor_le (by positivity)
    have hg : (grp (C.scene j s)).length ≤ K := Nat.le_succ _
    have hb : (((grp (C.scene j s)).length * ((2 * N + 2) * 4) * 13 : ℕ) : ℝ) ≤ ε * (C.scene j s).real.scale := by
      push_cast
      calc ((grp (C.scene j s)).length : ℝ) * ((2 * N + 2) * 4) * 13 ≤ K * ((2 * (ε' * C.x.primary.scale j) + 2 * (ε' * C.x.primary.scale j)) * 4) * 13 := by
            gcongr
            linarith
        _ = ε * C.x.primary.scale j := by rw [hε']; field_simp; ring
    refine ⟨encard_real (loose_count hS hR) hb, encard_real ((encard_le_encard (rims_edge hS hR)).trans ((edge_count hS hR).trans ?_)) hb⟩
    exact_mod_cast Nat.le_mul_of_pos_right _ (by norm_num)
  calc C.stage bound j _ ≤ C.stage bound j (Poor C.x.primary C.c.key.requests ε' n j) + C.stage bound j (finiteChartEvent C.x.primary C.c bound j)ᶜ :=
        (measure_mono key).trans (measure_union_le _ _)
    _ = C.stage bound j (Poor C.x.primary C.c.key.requests ε' n j) := by
        rw [Measure.restrict_apply hE.compl, compl_inter_self, measure_empty, add_zero]
    _ ≤ θ := q1

/-- **Most contacts see a large loop.** -/
theorem Gap6_of : CriticalFK.P1856.Gap6 := by
  intro hB C Z _ ε bound θ hε hθ
  obtain ⟨δ, h0, h⟩ := central hB.1 hB.2.1 C bound hε hθ
  refine ⟨δ, h0, h.mono fun j hj => (measure_mono ?_).trans hj⟩
  rintro s ⟨-, hs⟩ hg
  exact hs (le_trans (ENat.toENNReal_le.2 (encard_le_encard (sep_subset_right' _ _))) hg.1)

/-- **Rims carry large loops.** -/
theorem Gap4_of : CriticalFK.P2051.Gap4 := by
  intro hB _ C _ Z _ ε hε bound θ hθ
  obtain ⟨δ, h0, h⟩ := central hB.1 hB.2.1 C bound hε hθ
  refine ⟨δ, h0, h.mono fun j hj => (measure_mono ?_).trans hj⟩
  rintro s ⟨-, hs⟩ hg
  exact hs (le_trans (ENat.toENNReal_le.2 (encard_le_encard (sep_subset_right' _ _))) hg.2)

end CriticalFK.P2130
#print axioms CriticalFK.P2130.Gap6_of
#print axioms CriticalFK.P2130.Gap4_of

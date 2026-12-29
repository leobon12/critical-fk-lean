import CriticalFK.P1311Match
import CriticalFK.P1374Base

/-! P1336: the side of the step at a fixed jump of the limit path is constant from some size on. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1336
open S08 I01 P1153 P1374

def sideOf : F14.Step → F14.Side
  | .bridge s _ => s
  | .face s _ => s

/-- A step on one side leaves the other length unchanged. -/
theorem other_side {b c : SideLengths} {e : F14.Step} (h : lengthStep b e = some c) :
    (sideOf e = .right → c.left = b.left) ∧ (sideOf e = .left → c.right = b.right) := by
  cases e with
  | bridge s j =>
    simp only [lengthStep] at h
    split_ifs at h
    cases h
    cases s <;> simp [sideOf, SideLengths.set]
  | face s runs =>
    simp only [lengthStep] at h
    split_ifs at h
    cases h
    cases s <;> simp [sideOf, SideLengths.set]

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The matching with the path of the caller. -/
theorem linked (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ (c : _) (l : ℝ≥0 ≃o ℝ≥0), finiteCaller (p.finite j ω) a = some c ∧
      (∀ t ≤ top v, dist (callerPath (p.finite j ω).2.1 c (p.scale j) (l t)) (path v t) ≤ ε) ∧
      Matched (p.finite j ω) a (p.scale j) (G (path v)) (top v) ε (P1311.Link (p.finite j ω) a (p.scale j) (top v) l) := by
  obtain ⟨h1, h2, h3⟩ := node_parts g.scale hv (g.node a) (g.life a v hv)
  set δ : ℝ := min (ε / 10) (1 / 2) with hδd
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ ε / 10 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have h4 : ∀ᶠ j in atTop, 4 / p.scale j < ε / 2 :=
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop g.scale).eventually_lt_const (by positivity)
  have h5 : ∀ᶠ j in atTop, 1 / T p j ≤ δ :=
    (((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop g.scale)).eventually_lt_const hδ).mono fun _ h => h.le
  filter_upwards [h1, h2.eventually_lt_const (show (life v).toReal < (life v).toReal + 1 by linarith),
    h3 δ hδ (top v), h4, h5, g.ring a δ hδ, g.scale.eventually_gt_atTop 1]
    with j ⟨c, hc⟩ h2 h3 h4 h5 h6 h7
  obtain ⟨l, l1, l2⟩ := h3 c hc
  refine ⟨c, l, hc, fun t ht => (l2 t ht).trans (by linarith), P1311.matched_link hc h7 hδ (by linarith) l1 h5 l2 ?_ h6⟩
  unfold top
  rw [Real.coe_toNNReal _ (by positivity)]
  linarith

/-- The jump of the sum is the sum of the jumps of the two sides. -/
theorem G_sides (w : S12.SidePath) {τ : ℝ≥0} (h : G w τ ≠ 0) :
    P1311.cd w 0 τ - Function.leftLim (P1311.cd w 0) τ ≠ 0 ∨ P1311.cd w 1 τ - Function.leftLim (P1311.cd w 1) τ ≠ 0 := by
  have h0 : 0 < τ := by
    refine pos_iff_ne_zero.mpr ?_
    rintro rfl; exact h (G_zero w)
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have e := tendsto_nhds_unique (tot_left w τ) ((P1311.cd_left w 0 τ).add (P1311.cd_left w 1 τ))
  by_contra hn
  push Not at hn
  refine h ?_
  unfold G
  rw [e]
  have : tot w τ = P1311.cd w 0 τ + P1311.cd w 1 τ := rfl
  rw [this]
  linarith [hn.1, hn.2]

/-- **The side of the step at a jump of the limit is eventually constant.** -/
theorem side_ev (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {I : ℕ → ℕ} {τ : ℝ≥0}
    (h0 : G (path v) τ ≠ 0) (hI : At p ω a v I τ) : ∃ s : F14.Side, ∀ᶠ j in atTop, ∀ e,
      (requestTrace (p.finite j ω) a)[I j]? = some e → sideOf e.step = s := by
  obtain ⟨ε₀, h1, h2⟩ := hI
  have key : ∀ (k : Fin 2), P1311.cd (path v) k τ - Function.leftLim (P1311.cd (path v) k) τ ≠ 0 →
      ∀ᶠ j in atTop, ∀ e, (requestTrace (p.finite j ω) a)[I j]? = some e → ∃ b c : SideLengths,
        lengthStep b e.step = some c ∧ P1311.sd c k ≠ P1311.sd b k := by
    intro k hk
    have hd := abs_pos.2 hk
    set d := |P1311.cd (path v) k τ - Function.leftLim (P1311.cd (path v) k) τ|
    filter_upwards [h2 _ (min_le_left ε₀ (d / 4)), linked g hv (lt_min h1 (show 0 < d / 4 by positivity)),
      g.scale.eventually_gt_atTop 1] with j k1 ⟨c, l, hc, k2, k3⟩ hP e he
    have k4 := k1 _ k3
    obtain ⟨k5, k6⟩ := P1311.link_sides hP k2 k4 k
    have ht : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, hc]
    rw [ht] at he
    refine ⟨_, _, sides_step _ c he, fun h => ?_⟩
    rw [h] at k5
    have k7 := min_le_right ε₀ (d / 4)
    have k8 : d ≤ d / 4 + d / 4 := by
      have := abs_sub_le (P1311.cd (path v) k τ) ((P1311.sd (P661.callerSides (p.finite j ω).2.1 c (I j)) k : ℝ) / p.scale j)
        (Function.leftLim (P1311.cd (path v) k) τ)
      rw [abs_sub_comm] at k5
      exact this.trans (add_le_add (k5.trans k7) (k6.trans k7))
    linarith
  rcases G_sides _ h0 with h | h
  · refine ⟨.left, (key 0 h).mono fun j hj e he => ?_⟩
    obtain ⟨b, c, h3, h4⟩ := hj e he
    cases hs : sideOf e.step with
    | left => rfl
    | right => exact (h4 (by simpa [P1311.sd] using (other_side h3).1 hs)).elim
  · refine ⟨.right, (key 1 h).mono fun j hj e he => ?_⟩
    obtain ⟨b, c, h3, h4⟩ := hj e he
    cases hs : sideOf e.step with
    | right => rfl
    | left => exact (h4 (by simpa [P1311.sd] using (other_side h3).2 hs)).elim

end CriticalFK.P1336

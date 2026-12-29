import CriticalFK.P210Nodes
import IGBlueprint.S05
import IGBlueprint.S06
import IGBlueprint.S07
import IGBlueprint.Lib.N5_3GeneralPaste
import IGBlueprint.Lib.N6_6Pocket

/-! P210 (Lemma 6.5): contacts of the curves with the boundary. The root curve touches both rays
near both ends; the curve of a node of type `side s` misses the ray of the other side. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N3_2

/-- The curve touches the ray of `s` near both ends. -/
def Near (c : Curve) (s : Side) : Prop :=
  (∀ r > 0, ∃ x ∈ s.ray, |x| < r ∧ realPt x ∈ c.trace) ∧ ∀ r : ℝ, ∃ x ∈ s.ray, r < |x| ∧ realPt x ∈ c.trace

/-- The contacts of the curve of a node. -/
def Touch : Ty → Curve → Prop
  | .root, c => ∀ s, Near c s
  | .side s, c => Disjoint c.realTrace s.opp.ray ∧ Near c s
  | .cell _, _ => True

theorem near_zero {w : Word} (hw : w.ready) {s : Side} (h : w.cum s 0 < avoid 4) :
    ∀ᵐ c ∂chordal 4 w, halfChord c → ∀ r > 0, ∃ x ∈ s.ray, |x| < r ∧ realPt x ∈ c.trace := by
  filter_upwards [n6_2 4 w s Ty.ordinary_four hw h] with c hc h0 r hr
  have h1 : pt '' Metric.ball 0 r ∈ 𝓝 (c.run 0) := by
    rw [show c.run 0 = pt 0 from h0.1]
    exact (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds ⟨0, Metric.mem_ball_self hr, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ((N17_2Window.continuous_run c).continuousAt.preimage_mem_nhds h1)
  obtain ⟨t, ht, x, hx, e⟩ := hc ε hε
  have h2 : c.run t ∈ pt '' Metric.ball 0 r := hb (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2.trans_le (min_le_right _ _))
  obtain ⟨y, hy, hy'⟩ := h2
  have h3 : y = (x : ℂ) := OnePoint.coe_injective (hy'.trans e.symm)
  refine ⟨x, hx, ?_, ?_⟩
  · rw [h3, mem_ball_zero_iff, Complex.norm_real] at hy; exact hy
  · show realPt x ∈ c.trace
    rw [e]; exact N9_8.run_mem_trace c t

theorem near_adj {a b : ℝ} (ha : -2 < a) (hb : -2 < b) (s : Side) (h : s.select a b < 0) :
    ∀ᵐ c ∂chordal 4 (.adjacent a b), halfChord c → Near c s := by
  have av : avoid 4 = 0 := by unfold avoid; norm_num
  have rd : ∀ {a b : ℝ}, -2 < a → -2 < b → (Word.adjacent a b).ready := fun h1 h2 => N37_3.adjacent_ready h1 h2
  have cu : ∀ a b : ℝ, (Word.adjacent a b).cum s 0 = s.select a b := fun a b => by
    cases s
    · exact N7_1.cum_adj_left a b le_rfl
    · exact N7_1.cum_adj_right a b le_rfl
  have cu' : (Word.adjacent b a).cum s.opp 0 = s.select a b := by
    cases s
    · exact N7_1.cum_adj_right b a le_rfl
    · exact N7_1.cum_adj_left b a le_rfl
  have h1 := near_zero (rd ha hb) (s := s) (by rw [cu, av]; exact h)
  have h2 := near_zero (rd hb ha) (s := s.opp) (by rw [cu', av]; exact h)
  have h3 : reverseLaw (chordal 4 (.adjacent a b)) = chordal 4 (.adjacent b a) := by
    rw [(n7_1.2.1 _ (N15_5.legal_adjacent ha hb) (N7_1.atMostOne_adj a b)).2, N7_1.check_adj]
  rw [← h3] at h2
  have h4 := ae_of_ae_map N17_2Rev.measurable_changeEnds.aemeasurable h2
  have h5 := ae_legal_chord Ty.ordinary_four (N15_5.legal_adjacent ha hb)
  filter_upwards [h1, h4, h5] with c c1 c2 c3 hc
  refine ⟨c1 hc, fun r => ?_⟩
  have hce : halfChord (changeEnds c) := N6_5.halfChord_changeEnds hc
  obtain ⟨x, hx, hxr, hxc⟩ := c2 hce (|r| + 1)⁻¹ (by positivity)
  have hx0 : x ≠ 0 := by rintro rfl; have h : 0 < s.opp.sign * (0 : ℝ) := hx; simp at h
  rw [N6_6Pocket.trace_changeEnds] at hxc
  obtain ⟨q, hq, e⟩ := hxc
  have e2 : q = realPt (-x⁻¹) := by
    rw [← N6_5.exchange_realPt hx0, ← e, N3_2.exchange_exchange]
  refine ⟨-x⁻¹, ?_, ?_, e2 ▸ hq⟩
  · have h : 0 < s.opp.sign * x := hx
    rw [N6_6.opp_sign] at h
    show 0 < s.sign * -x⁻¹
    have h6 : s.sign * -x⁻¹ = (-s.sign * x) * (x⁻¹) ^ 2 := by field_simp
    rw [h6]; positivity
  · rw [abs_neg, abs_inv]
    have h7 : 0 < |x| := abs_pos.2 hx0
    have h8 := (inv_lt_inv₀ (by positivity) (by positivity)).2 hxr
    rw [inv_inv] at h8
    exact (le_abs_self r).trans_lt ((lt_add_one _).trans h8)

theorem side_miss {a b : ℝ} (ha : -2 < a) (hb : -2 < b) (s : Side) (h : s.select a b = 0) :
    ∀ᵐ c ∂chordal 4 (.adjacent a b), Disjoint c.realTrace s.ray := by
  refine n5_1 4 (.adjacent a b) s s.ray 0 Ty.ordinary_four (N37_3.adjacent_ready ha hb) ⟨?_, ?_, Subset.rfl, fun x _ => ?_⟩ (by unfold avoid; norm_num)
  · exact N3_2.ray_open s
  · exact ⟨⟨s.sign, by show 0 < s.sign * s.sign; rw [N6_6.sign_mul_self]; exact one_pos⟩, (N4_5ZE.convex_ray s).isPreconnected⟩
  · cases s
    · rw [N7_1.cum_adj_left a b (abs_nonneg x)]; exact h
    · rw [N7_1.cum_adj_right a b (abs_nonneg x)]; exact h

theorem ae_touch (τ : Ty) : ∀ᵐ c ∂clw τ, Touch τ c := by
  have hch : ∀ τ : Ty, τ.live → ∀ᵐ c ∂clw τ, halfChord c := fun τ h => by
    rw [clw_live h]; exact (ae_legal_chord Ty.ordinary_four τ.word_legal).mono fun c h => h.2
  rcases τ with _ | s | s
  · have h0 := hch .root trivial
    rw [clw_live (τ := .root) trivial] at h0 ⊢
    have h1 := near_adj (a := -1) (b := -1) (by norm_num) (by norm_num) .left (by show (-1 : ℝ) < 0; norm_num)
    have h2 := near_adj (a := -1) (b := -1) (by norm_num) (by norm_num) .right (by show (-1 : ℝ) < 0; norm_num)
    filter_upwards [h0, h1, h2] with c c0 c1 c2 s
    cases s
    · exact c1 c0
    · exact c2 c0
  · have h0 := hch (.side s) trivial
    rw [clw_live (τ := .side s) trivial] at h0 ⊢
    cases s
    · have h1 := near_adj (a := -1) (b := 0) (by norm_num) (by norm_num) .left (by show (-1 : ℝ) < 0; norm_num)
      have h2 := side_miss (a := -1) (b := 0) (by norm_num) (by norm_num) .right rfl
      filter_upwards [h0, h1, h2] with c c0 c1 c2 using ⟨c2, c1 c0⟩
    · have h1 := near_adj (a := 0) (b := -1) (by norm_num) (by norm_num) .right (by show (-1 : ℝ) < 0; norm_num)
      have h2 := side_miss (a := 0) (b := -1) (by norm_num) (by norm_num) .left rfl
      filter_upwards [h0, h1, h2] with c c0 c1 c2 using ⟨c2, c1 c0⟩
  · exact ae_of_all _ fun _ => trivial

variable {c : Curve} {p : Pocket} {s : Side}

theorem contact_of {x : ℝ} (hx : x ∈ s.ray) (h : realPt x ∈ c.trace) : ∃ t ∈ sideContacts s c, c.run t = realPt x := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨t, ⟨ht, by show c.run t ∈ closure s.physicalRay; rw [e]; exact subset_closure ⟨x, hx, rfl⟩⟩, e⟩

/-- A pocket on a side which is not touched has the whole ray as base. -/
theorem whole_base (hc : Good c) (h : Disjoint c.realTrace s.ray) (hp : p.ofChord c) (hs : p.side = s) :
    p.first = 0 ∧ p.last = 1 ∧ ∀ x ∈ s.ray, realPt x ∈ p.base := by
  have key : ∀ t ∈ sideContacts s c, t = 0 ∨ t = 1 := by
    intro t ht
    rcases shore_cases ht.2 with e | ⟨x, hx, e⟩
    · exact Or.inr (hc.1 ht.1 ⟨zero_le_one, le_rfl⟩ (e.trans hc.2.2.1.symm))
    · left
      refine hc.1 ht.1 ⟨le_rfl, zero_le_one⟩ (e.trans ?_)
      rcases hx.lt_or_eq with hx | hx
      · exact (disjoint_left.1 h (show x ∈ c.realTrace from by show realPt x ∈ c.trace; rw [← e]; exact N9_8.run_mem_trace c t) hx).elim
      · have : x = 0 := (mul_eq_zero.1 hx.symm).resolve_left (by cases s <;> norm_num [Side.sign])
        rw [this]; exact hc.2.1.symm
  obtain ⟨h1, h2⟩ := side_contacts hp hs
  have hlt := hp.2.1
  have e1 : p.first = 0 := (key _ h1).resolve_right fun h => by have := hp.2.2.1; linarith
  have e2 : p.last = 1 := (key _ h2).resolve_left fun h => by have := hp.1; linarith
  refine ⟨e1, e2, fun x hx => ?_⟩
  have h3 := height_base hc hp hs
  rw [e1, e2, show c.run 1 = pole from hc.2.2.1, show c.run 0 = realPt 0 from hc.2.1, height_infty] at h3
  have hx0 : x ≠ 0 := by rintro rfl; have h : 0 < s.sign * (0 : ℝ) := hx; simp at h
  have h4 : heightOf (realPt x) ∈ heightOf '' p.base := by
    rw [h3]; exact ⟨height_radius_order (by rw [abs_zero]; exact abs_pos.2 hx0), real_height_lt x⟩
  obtain ⟨w, hw, e⟩ := h4
  rwa [shore_height_inj (side_base hp hs hw) (subset_closure ⟨x, hx, rfl⟩) e] at hw

/-- The pockets of a curve with contacts near the ends stay away from the ends. -/
theorem ends_ne (hc : Good c) (h : Near c s) (hp : p.ofChord c) (hs : p.side = s) : 0 < p.first ∧ p.last < 1 := by
  obtain ⟨h1, h2⟩ := side_contacts hp hs
  constructor
  · refine lt_of_le_of_ne hp.1 fun e => ?_
    rcases shore_cases h2.2 with e2 | ⟨y, hy, e2⟩
    · obtain ⟨x, hx, -, hxc⟩ := h.1 1 one_pos
      obtain ⟨t, ht, e3⟩ := contact_of hx hxc
      refine side_height_not_base hp hs ht ?_
      rw [height_base hc hp hs, e2, ← e, show c.run 0 = realPt 0 from hc.2.1, height_infty, e3]
      have hx0 : x ≠ 0 := by rintro rfl; have h : 0 < s.sign * (0 : ℝ) := hx; simp at h
      exact ⟨height_radius_order (by rw [abs_zero]; exact abs_pos.2 hx0), real_height_lt x⟩
    · have hy0 : y ≠ 0 := by
        rintro rfl
        have := hc.1 h2.1 ⟨le_rfl, zero_le_one⟩ (e2.trans hc.2.1.symm)
        have h3 := hp.2.1; have h4 := hp.1; linarith
      obtain ⟨x, hx, hxy, hxc⟩ := h.1 |y| (abs_pos.2 hy0)
      obtain ⟨t, ht, e3⟩ := contact_of hx hxc
      refine side_height_not_base hp hs ht ?_
      rw [height_base hc hp hs, e2, ← e, show c.run 0 = realPt 0 from hc.2.1, e3]
      have hx0 : x ≠ 0 := by rintro rfl; have h : 0 < s.sign * (0 : ℝ) := hx; simp at h
      exact ⟨height_radius_order (by rw [abs_zero]; exact abs_pos.2 hx0), height_radius_order hxy⟩
  · refine lt_of_le_of_ne hp.2.2.1 fun e => ?_
    rcases shore_cases h1.2 with e2 | ⟨y, hy, e2⟩
    · have := hc.1 h1.1 ⟨zero_le_one, le_rfl⟩ (e2.trans hc.2.2.1.symm)
      have h3 := hp.2.1; linarith
    · obtain ⟨x, hx, hxy, hxc⟩ := h.2 |y|
      obtain ⟨t, ht, e3⟩ := contact_of hx hxc
      refine side_height_not_base hp hs ht ?_
      rw [height_base hc hp hs, e2, e, show c.run 1 = pole from hc.2.2.1, e3, height_infty]
      exact ⟨height_radius_order hxy, real_height_lt x⟩

end CriticalFK.P210

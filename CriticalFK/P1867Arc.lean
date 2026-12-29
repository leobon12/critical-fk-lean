import CriticalFK.P1823Defs
import CriticalFK.P1480

/-! P1867: a slice of a ring with converging ends follows an arc (`P1823.FollowsArc`): a label strictly inside has its edge in the slice, and finitely
many labels come near to every point of the slice, as short slices are small and the labels are dense. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1867
open I01 P1823 P1377
open P560 (labelAt)
open P1480 (turnTo finite_net slice_point slice_mono)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- The interval of labels over the outer interval (u,w). -/
def ends (left : Bool) (u w : ℝ) : ℝ × ℝ := if left then (1 - w, 1 - u) else (u, w)

theorem ends_mem {left : Bool} {u w X : ℝ} (h1 : (ends left u w).1 < X) (h2 : X < (ends left u w).2) : turnTo left X ∈ Ioo u w := by
  cases left <;> simp only [ends, turnTo, Bool.false_eq_true, ite_false, ite_true] at * <;> constructor <;> linarith

theorem mem_ends {left : Bool} {u w X : ℝ} (h : turnTo left X ∈ Ioo u w) : (ends left u w).1 < X ∧ X < (ends left u w).2 := by
  obtain ⟨h1, h2⟩ := h
  cases left <;> simp only [ends, turnTo, Bool.false_eq_true, ite_false, ite_true] at * <;> constructor <;> linarith

/-- The rings of one sequence, with everything which is needed of them. -/
structure RingRun (p : PrimaryData Ω) (ω : Ω) (b : S12.Address) (left : Bool) (ρ : ℝ)
    (R : ∀ j, RingPanel (ST1.representative (p.finite j ω).2.1.1.1)) : Prop where
  scale : Tendsto p.scale atTop atTop
  pos : 0 < ρ
  outer : Tendsto (fun j => ((R j).outer : ℝ) / p.scale j) atTop (𝓝 ρ)
  base : ∀ᶠ j in atTop, ∀ i, (R j).baseIndex i < (R j).outer
  mesh : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∀ᶠ j in atTop, ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ s * p.scale j →
    Small ε (p.placement ω j '' (R j).slice lo hi)
  entry : ∀ n, labelAt (p.limit ω).tree b n ∈ Ioo (0 : ℝ) 1 → ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∃ o < (R j).outer,
    |(o : ℝ) / (R j).outer - turnTo left (labelAt (p.limit ω).tree b n)| < δ ∧
      listEdge (p.finite j ω) b n ⊆ (R j).slice o (o + 1) ∧ (listEdge (p.finite j ω) b n).Nonempty
  dense : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ n, labelAt (p.limit ω).tree b n ∈ Ioo u v
  sign : b = [] ∨ b = [0] ∨ SignAt (p.limit ω).tree b

variable {b : S12.Address} {left : Bool} {ρ : ℝ} {R : ∀ j, RingPanel (ST1.representative (p.finite j ω).2.1.1.1)}

theorem RingRun.outer_top (H : RingRun p ω b left ρ R) : Tendsto (fun j => ((R j).outer : ℝ)) atTop atTop := by
  refine (H.outer.pos_mul_atTop H.pos H.scale).congr' ?_
  filter_upwards [H.scale.eventually_gt_atTop 0] with j hj using div_mul_cancel₀ _ hj.ne'

/-- **A slice with converging ends is an arc.** -/
theorem RingRun.arc (H : RingRun p ω b left ρ R) {lo hi : ℕ → ℕ} {u v : ℝ}
    (hlo : Tendsto (fun j => (lo j : ℝ) / (R j).outer) atTop (𝓝 u)) (hhi : Tendsto (fun j => (hi j : ℝ) / (R j).outer) atTop (𝓝 v))
    (hu : 0 ≤ u) (hu1 : u < 1) (huv : u < v) {A : Parts p ω} (hA : ∀ᶠ j in atTop, A j = (R j).slice (lo j) (hi j)) :
    FollowsArc p ω A b (ends left u (min v 1)).1 (ends left u (min v 1)).2 := by
  set w := min v 1 with hw
  have huw : u < w := lt_min huv hu1
  have hw1 : w ≤ 1 := min_le_right _ _
  have hwv : w ≤ v := min_le_left _ _
  have hO := H.outer_top
  have inside : ∀ n, turnTo left (labelAt (p.limit ω).tree b n) ∈ Ioo u w → labelAt (p.limit ω).tree b n ∈ Ioo (0 : ℝ) 1 := by
    rintro n ⟨h1, h2⟩
    cases left <;> simp only [turnTo, Bool.false_eq_true, ite_false, ite_true] at h1 h2 <;> constructor <;> linarith
  -- a label inside sits in the slice, near to its place
  have seat : ∀ n, turnTo left (labelAt (p.limit ω).tree b n) ∈ Ioo u w → ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∃ o < (R j).outer,
      |(o : ℝ) / (R j).outer - turnTo left (labelAt (p.limit ω).tree b n)| < δ ∧ lo j ≤ o ∧ o < hi j ∧
      listEdge (p.finite j ω) b n ⊆ (R j).slice o (o + 1) ∧ (listEdge (p.finite j ω) b n).Nonempty := by
    intro n hn δ hδ
    obtain ⟨h1, h2⟩ := hn
    set Y := turnTo left (labelAt (p.limit ω).tree b n)
    have hd : 0 < min δ (min ((Y - u) / 2) ((w - Y) / 2)) := lt_min hδ (lt_min (by linarith) (by linarith))
    filter_upwards [H.entry n (inside n ⟨h1, h2⟩) _ hd, hlo.eventually_lt_const (show u < (u + Y) / 2 by linarith),
      hhi.eventually_const_lt (show (Y + w) / 2 < v by linarith), hO.eventually_gt_atTop 0] with j ⟨o, o1, o2, o3, o4⟩ g1 g2 g3
    obtain ⟨k1, k2⟩ := lt_min_iff.1 o2
    obtain ⟨k2, k3⟩ := lt_min_iff.1 k2
    have k2 := (abs_lt.1 k2).1
    have k3 := (abs_lt.1 k3).2
    refine ⟨o, o1, k1, ?_, ?_, o3, o4⟩
    · have : (lo j : ℝ) / (R j).outer < o / (R j).outer := by linarith
      rw [div_lt_div_iff_of_pos_right g3] at this
      exact_mod_cast this.le
    · have : (o : ℝ) / (R j).outer < hi j / (R j).outer := by linarith
      rw [div_lt_div_iff_of_pos_right g3] at this
      exact_mod_cast this
  refine ⟨H.sign, fun n h1 h2 => ?_, fun ε hε => ?_⟩
  · filter_upwards [seat n (ends_mem h1 h2) 1 one_pos, hA] with j ⟨o, _, _, o1, o2, o3, y, hy⟩ hj
    refine ⟨y, hy, ?_⟩
    rw [hj]
    exact slice_mono o1 (Nat.succ_le_of_lt o2) (o3 hy)
  · obtain ⟨s, hs, hm⟩ := H.mesh ε hε
    have hρ := H.pos
    set h := s / (12 * ρ) with hh
    have hhp : 0 < h := by positivity
    obtain ⟨F, hF1, hF2⟩ := finite_net huw hhp (fun n => turnTo left (labelAt (p.limit ω).tree b n)) (fun c d h1 h2 h3 => by
      cases left
      · obtain ⟨n, hn⟩ := H.dense c d (hu.trans h1) h2 (h3.trans hw1)
        exact ⟨n, hn⟩
      · obtain ⟨n, h4, h5⟩ := H.dense (1 - d) (1 - c) (by linarith) (by linarith) (by linarith)
        exact ⟨n, by simp only [turnTo, ite_true]; constructor <;> linarith⟩)
    refine ⟨F, fun n hn => mem_ends (hF1 n hn), ?_⟩
    filter_upwards [(Finset.eventually_all F).2 fun n hn => seat n (hF1 n hn) h hhp, hA, hm, H.base,
      hlo.eventually_const_lt (show u - h < u by linarith), hhi.eventually_lt_const (show v < v + h by linarith), hO.eventually_gt_atTop 0,
      H.outer.eventually_lt_const (show ρ < 2 * ρ by linarith), H.scale.eventually_gt_atTop (4 / s), H.scale.eventually_gt_atTop 0]
      with j g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 z hz
    rw [g2] at hz
    obtain ⟨o, o1, o2, hzo⟩ := slice_point hz
    have o3 : o < (R j).outer := by
      obtain ⟨t, ⟨i, i1, i2, -⟩, -⟩ := mem_iUnion₂.1 hzo
      have := g4 i; omega
    have c1 : u - h < (o : ℝ) / (R j).outer := g5.trans_le ((div_le_div_iff_of_pos_right g7).2 (by exact_mod_cast o1))
    have c2 : (o : ℝ) / (R j).outer < v + h := ((div_le_div_iff_of_pos_right g7).2 (by exact_mod_cast o2.le)).trans_lt g6
    have c3 : (o : ℝ) / (R j).outer < 1 := (div_lt_one g7).2 (by exact_mod_cast o3)
    have c4 : (o : ℝ) / (R j).outer < w + h := by
      rcases min_choice v 1 with k | k <;> rw [hw, k] <;> linarith
    obtain ⟨c, hc, hc'⟩ : ∃ c ∈ Icc u w, |(o : ℝ) / (R j).outer - c| < h := by
      rcases lt_or_ge ((o : ℝ) / (R j).outer) u with k | k
      · exact ⟨u, ⟨le_rfl, huw.le⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
      · rcases lt_or_ge w ((o : ℝ) / (R j).outer) with k' | k'
        · exact ⟨w, ⟨huw.le, le_rfl⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
        · exact ⟨_, ⟨k, k'⟩, by simpa using hhp⟩
    obtain ⟨n, hn, hn'⟩ := hF2 c hc
    obtain ⟨o', p1, p2, -, -, p5, y, hy⟩ := g1 n hn
    refine ⟨n, hn, y, hy, ?_⟩
    have d1 : |(o : ℝ) - o'| < 3 * h * (R j).outer := by
      have d0 : |((o : ℝ) - o') / (R j).outer| < 3 * h := by
        rw [sub_div, abs_lt]
        rw [abs_lt] at hc' hn' p2
        constructor <;> linarith [hc'.1, hc'.2, hn'.1, hn'.2, p2.1, p2.2]
      rwa [abs_div, abs_of_pos g7, div_lt_iff₀ g7] at d0
    have d2 : 3 * h * ((R j).outer : ℝ) ≤ s * p.scale j / 2 := by
      rw [div_lt_iff₀ g10] at g8
      calc 3 * h * ((R j).outer : ℝ) ≤ 3 * h * (2 * ρ * p.scale j) := by gcongr
        _ = s * p.scale j / 2 := by rw [hh]; field_simp; ring
    have d3 : 2 < s * p.scale j / 2 := by rw [div_lt_iff₀ hs] at g9; linarith
    refine g3 (min o o') (max o o' + 1) ?_ _ (mem_image_of_mem _ (slice_mono (min_le_left _ _) (by omega) hzo)) _
      (mem_image_of_mem _ (slice_mono (min_le_right _ _) (by omega) (p5 hy)))
    push_cast
    rcases le_total (o : ℝ) o' with k | k
    · rw [min_eq_left k, max_eq_right k]; rw [abs_of_nonpos (by linarith)] at d1; linarith
    · rw [min_eq_right k, max_eq_left k]; rw [abs_of_nonneg (by linarith)] at d1; linarith

end CriticalFK.P1867
#print axioms CriticalFK.P1867.RingRun.arc

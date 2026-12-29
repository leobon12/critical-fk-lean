import CriticalFK.P1250Core
import CriticalFK.P1209Chart

/-! P1250: the deterministic bound if a point lies in neither side, with all data written
out. The common chart has its pole at that point. This file does not import the
probabilistic part of P1209. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open IGBlueprint hiding H
open scoped ENNReal
open QuantumZipper (H)
namespace CriticalFK.P1250
open S10 P801 P1209
open P1183 hiding dsk
open P1187 (up)
open P25 (Cell dens part)

/-- The change between the charts with poles `a` and `a'`. -/
def tr (a a' w : ℂ) : ℂ := w / (1 + (a - a') * w)

theorem tr_ne {a a' w : ℂ} (h : 1 + (a - a') * w ≠ 0) : tr a a' w ≠ 0 ↔ w ≠ 0 := by
  rw [tr, Ne, div_eq_zero_iff, not_or]
  exact ⟨fun k => k.1, fun k => ⟨k, h⟩⟩

theorem bk_tr {a a' w : ℂ} (h0 : w ≠ 0) : bk a' (tr a a' w) = bk a w := by
  rw [bk, bk, tr, inv_div, add_div, mul_div_cancel_right₀ _ h0, one_div]; ring

theorem tr_tr {a a' w : ℂ} (h : 1 + (a - a') * w ≠ 0) : tr a' a (tr a a' w) = w := by
  have e : 1 + (a' - a) * (w / (1 + (a - a') * w)) = 1 / (1 + (a - a') * w) := by
    rw [eq_div_iff h, add_mul, mul_assoc, div_mul_cancel₀ _ h]; ring
  rw [tr, tr, e, div_div_div_cancel_right₀ h, div_one]

theorem diff_tr {a a' w : ℂ} (h : 1 + (a - a') * w ≠ 0) : DifferentiableAt ℂ (tr a a') w := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 + (a - a') * w) w := by fun_prop
  exact differentiableAt_id.div h1 h

theorem mem_zero (a : ℂ) {W : S10.Wall} (hW : W.Valid) (s : Side) :
    (0 : ℂ) ∈ points (sid a W s) ↔ pole ∈ W.side s := by
  rw [sid, P206.points_side, mv_side a hW]; exact zero_mem_iff a _

theorem mem_tr {a a' w : ℂ} {W : S10.Wall} (hW : W.Valid) (s : Side)
    (h : 1 + (a - a') * w ≠ 0) : tr a a' w ∈ points (sid a' W s) ↔ w ∈ points (sid a W s) := by
  by_cases h0 : w = 0
  · subst h0
    rw [show tr a a' 0 = 0 by simp [tr], mem_zero a' hW, mem_zero a hW]
  · rw [match_sid a' hW s _ ((tr_ne h).2 h0), bk_tr h0, ← match_sid a hW s _ h0]

/-- On a side off the new pole the change of chart is regular. -/
theorem den_ne {a a' w : ℂ} {W : S10.Wall} (hW : W.Valid) {s : Side} (ha' : pt a' ∉ W.side s)
    (hw : w ∈ points (sid a W s)) : 1 + (a - a') * w ≠ 0 := by
  intro h
  have h0 : w ≠ 0 := fun h0 => by rw [h0, mul_zero, add_zero] at h; exact one_ne_zero h
  have h1 := (match_sid a hW s w h0).1 hw
  have e : bk a w = a' := by
    have h2 : w⁻¹ = -(a - a') := by
      refine inv_eq_of_mul_eq_one_left ?_
      linear_combination -h
    rw [bk, h2]; ring
  rw [e, P206.points_side] at h1
  exact ha' h1

theorem bi_tr {a a' : ℂ} {W : S10.Wall} (hW : W.Valid) {s : Side} (ha : pt a ∉ W.side s)
    (ha' : pt a' ∉ W.side s) :
    Bi (points (sid a W s)) (points (sid a' W s)) (tr a a') (tr a' a) where
  oU := (sid a W s).isOpen
  oV := (sid a' W s).isOpen
  d := fun _ hw => (diff_tr (den_ne hW ha' hw)).differentiableWithinAt
  t := fun _ hw => (mem_tr hW s (den_ne hW ha' hw)).2 hw
  d' := fun _ hw => (diff_tr (den_ne hW ha hw)).differentiableWithinAt
  t' := fun _ hw => (mem_tr hW s (den_ne hW ha hw)).2 hw
  left := fun _ hw => tr_tr (den_ne hW ha' hw)
  right := fun _ hw => tr_tr (den_ne hW ha hw)

/-- The change from the plane to the chart with pole `a`, on a side off both poles. -/
theorem bi_plane {a : ℂ} {W : S10.Wall} (hW : W.Valid) {s : Side} (hp : pole ∉ W.side s)
    (ha : pt a ∉ W.side s) :
    Bi (points (sideWindow W s)) (points (sid a W s)) (fun y => (y - a)⁻¹) (bk a) := by
  have h1 : ∀ y ∈ points (sideWindow W s), y - a ≠ 0 := fun y hy h => ha (by
    rw [P206.points_side, sub_eq_zero.1 h] at hy; exact hy)
  have h2 : ∀ w ∈ points (sid a W s), w ≠ 0 := fun w hw h =>
    hp ((mem_zero a hW s).1 (h ▸ hw))
  exact
    { oU := (sideWindow W s).isOpen
      oV := (sid a W s).isOpen
      d := fun y hy => ((differentiableAt_id.sub_const a).inv (h1 y hy)).differentiableWithinAt
      t := fun y hy => (match_sid a hW s _ (inv_ne_zero (h1 y hy))).2 (by rwa [bk_inv])
      d' := fun w hw => ((differentiableAt_inv (h2 w hw)).add_const a).differentiableWithinAt
      t' := fun w hw => (match_sid a hW s _ (h2 w hw)).1 hw
      left := fun y _ => bk_inv a
      right := fun w _ => by simp only [bk, add_sub_cancel_right, inv_inv] }

/-- A side off the pole is a simply connected plane window. -/
theorem simply_side {W : S10.Wall} (hW : W.Valid) {s : Side} (hp : pole ∉ W.side s) :
    IsSimplyConnected (points (sideWindow W s)) ∧ (points (sideWindow W s))ᶜ.Nonempty := by
  constructor
  · have e : onSphere (sideWindow W s) = W.side s := by
      show pt '' points _ = _
      rw [P206.points_side, P1086.image_preimage_pt, sdiff_eq_left, disjoint_singleton_right]
      exact hp
    exact P1132.simply ⟨_, e.symm ▸ (P205.sideChart_spec hW s).1.1⟩
  · obtain ⟨a, ha⟩ := exists_pole hW s
    exact ⟨a, fun h => ha (subset_closure (by rw [P206.points_side] at h; exact h))⟩

/-- The mean in the chart with pole `a`, also at the image of the old pole. -/
theorem harm_chart {a : ℂ} {A A' : Window} (hA : Match a A A') {v : ℂ → ℝ}
    (hv : Harmonic (points A) v)
    (hb : (0 : ℂ) ∈ points A' → ∃ R B : ℝ, ∀ y : ℂ, R < ‖y‖ → |v y| ≤ B) :
    Harmonic (points A') (vx a v) := by
  intro w hw
  by_cases h0 : w = 0
  swap
  · exact vx_harm_ne hA hv h0 hw
  subst h0
  obtain ⟨R, B, hB⟩ := hb hw
  set r : ℝ := (|R| + ‖a‖ + 1)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  let D : Window := A ⊓ ⟨{y | 1 < r * ‖y - a‖}, isOpen_lt continuous_const (by fun_prop)⟩
  let D' : Window := A' ⊓ ⟨ball 0 r, isOpen_ball⟩
  have hD : ∀ w, w ≠ 0 → (w ∈ points D' ↔ bk a w ∈ points D) := fun w hw => by
    refine and_congr (hA w hw) ?_
    show w ∈ ball (0 : ℂ) r ↔ 1 < r * ‖bk a w - a‖
    rw [mem_ball_zero_iff, bk, add_sub_cancel_right, norm_inv, ← div_eq_mul_inv,
      one_lt_div (norm_pos_iff.2 hw)]
  refine vx_harm (A := D) (A' := D') hD (fun y hy => hv y hy.1) (M := B) (fun y hy => ?_) 0
    ⟨hw, mem_ball_self hr0⟩
  have h1 : 1 < r * ‖y - a‖ := hy.2
  rw [hr, inv_mul_eq_div, one_lt_div (by positivity)] at h1
  have h2 := norm_sub_le y a
  exact hB y (by linarith [le_abs_self R])

/-- The averaged error; this is `P1209.Err`, written out. -/
def Er (k n : ℕ) (W W₂ : S10.Wall) (s s₂ : Side) (c : ℝ) (v : ℂ → ℝ) (z : ℂ) (t ρ : ℝ) : ℝ≥0∞ :=
  P1187.J t t⁻¹ ρ (up (lft n) (sid (rationalPoint k) W s))
    (up (lft n) (punct (sid (rationalPoint k) W s ⊓ sid (rationalPoint k) W₂ s₂)))
    ((z - rationalPoint k)⁻¹ + lft n) fun y => v (bk (rationalPoint k) (y - lft n)) - c

/-- **The bound**, if `p` lies in neither side. -/
theorem bound {W W₂ : S10.Wall} {s s₂ : Side} {k n k' n' : ℕ} {c e : ℝ} {v : ℂ → ℝ} {z : ℂ}
    (valid : W.Valid) (valid₂ : W₂.Valid) (chart : sid (rationalPoint k) W s ≤ dsk n)
    (chart₂ : sid (rationalPoint k') W₂ s₂ ≤ dsk n')
    (mem : z ∈ points (sideWindow W s ⊓ sideWindow W₂ s₂))
    (harm : Harmonic (points (sideWindow W s ⊓ sideWindow W₂ s₂)) v)
    (bdd : pole ∈ W.side s → pole ∈ W₂.side s₂ → ∃ R B : ℝ, ∀ y : ℂ, R < ‖y‖ → |v y| ≤ B)
    (small : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∃ᶠ j in atTop,
      Er k n W W₂ s s₂ c v z t (P25.rn j) + Er k' n' W₂ W s₂ s e v z t (P25.rn j) ≤
        ENNReal.ofReal ε * P25.Disc.mass (ball 0 (P25.rn j)))
    {p : ST3.Sphere} (hp : p ∉ W.side s) (hp₂ : p ∉ W₂.side s₂) : v z ≤ max c e := by
  have hk := off_of_dsk valid chart
  have hk' := off_of_dsk valid₂ chart₂
  have l1 := lifts_of_dsk chart
  have l2 := lifts_of_dsk chart₂
  have hz1 : pt z ∈ W.side s := by
    have : z ∈ points (sideWindow W s) := mem.1
    rwa [P206.points_side] at this
  induction p using OnePoint.rec with
  | infty =>
    obtain ⟨s1, n1⟩ := simply_side valid hp
    obtain ⟨s2, n2⟩ := simply_side valid₂ hp₂
    have mm : ∀ {W W₂ : S10.Wall} {s s₂ : Side} {a : ℂ}, W₂.Valid → pt a ∉ W.side s →
        ∀ y ∈ points (sideWindow W s), (y - a)⁻¹ ∈ points (sid a W₂ s₂) ↔
          y ∈ points (sideWindow W₂ s₂) := by
      intro W W₂ s s₂ a hW₂ ha y hy
      have h1 : y - a ≠ 0 := fun h => ha (by
        rw [P206.points_side, sub_eq_zero.1 h] at hy; exact hy)
      rw [match_sid a hW₂ s₂ _ (inv_ne_zero h1), bk_inv]
    refine core s1 s2 n1 n2 mem harm (fun φ f φ' f' hO hV t ρ hρ => ?_)
      (fun φ f φ' f' hO hV t ρ hρ => ?_) small
    · refine side_le l1 (bi_plane valid hp hk) (mm valid₂ hk) hO rfl hV
        (fun y _ _ => ?_) hρ _
      simp only [add_sub_cancel_right, bk_inv]
    · refine side_le l2 (bi_plane valid₂ hp₂ hk') (mm valid hk') hO
        (by rw [inter_comm]) hV (fun y _ _ => ?_) hρ _
      simp only [add_sub_cancel_right, bk_inv]
  | coe a =>
    have hp : pt a ∉ W.side s := hp
    have hp₂ : pt a ∉ W₂.side s₂ := hp₂
    have po : ∀ {W : S10.Wall} {s : Side}, W.Valid → pt a ∉ W.side s →
        pole ∉ (mv a W).side s := fun hW h => by rwa [mv_side a hW, pole_mem_iff]
    obtain ⟨s1, n1⟩ := simply_side (mv_valid a valid) (po valid hp)
    obtain ⟨s2, n2⟩ := simply_side (mv_valid a valid₂) (po valid₂ hp₂)
    have hza : z - a ≠ 0 := fun k => hp (by rw [← sub_eq_zero.1 k]; exact hz1)
    have hz0 : (z - a)⁻¹ ≠ 0 := inv_ne_zero hza
    have hM := (match_sid a valid s).inf (match_sid a valid₂ s₂)
    have hz' : (z - a)⁻¹ ∈ points (sid a W s ⊓ sid a W₂ s₂) :=
      (hM _ hz0).2 (by rw [bk_inv]; exact mem)
    have hu := harm_chart hM harm fun k =>
      bdd ((mem_zero a valid s).1 k.1) ((mem_zero a valid₂ s₂).1 k.2)
    have base : ∀ a', tr a a' (z - a)⁻¹ = (z - a')⁻¹ := fun a' => by
      have := bk_tr (a := a) (a' := a') hz0
      rw [bk_inv] at this
      calc _ = (bk a' (tr a a' (z - a)⁻¹) - a')⁻¹ := by rw [bk, add_sub_cancel_right, inv_inv]
        _ = _ := by rw [this]
    have val : ∀ (a' y : ℂ), tr a a' y ≠ 0 → v (bk a' (tr a a' y)) = vx a v y := fun a' y hy => by
      have h0 : y ≠ 0 := fun h0 => hy (by rw [h0, tr, zero_div])
      rw [bk_tr h0, vx_ne a v h0]
    have := core s1 s2 n1 n2 hz' hu (c := c) (e := e)
      (E₁ := fun t ρ => Er k n W W₂ s s₂ c v z t ρ)
      (E₂ := fun t ρ => Er k' n' W₂ W s₂ s e v z t ρ)
      (fun φ f φ' f' hO hV t ρ hρ => ?_) (fun φ f φ' f' hO hV t ρ hρ => ?_) small
    · rwa [vx_ne a v hz0, bk_inv] at this
    · rw [Er, ← base (rationalPoint k)]
      refine side_le l1 (bi_tr valid hp hk) (fun y hy => mem_tr valid₂ s₂ (den_ne valid hk hy))
        hO rfl hV (fun y _ hy => ?_) hρ _
      simp only [add_sub_cancel_right, val _ y hy]
    · rw [Er, ← base (rationalPoint k')]
      refine side_le l2 (bi_tr valid₂ hp₂ hk')
        (fun y hy => mem_tr valid s (den_ne valid₂ hk' hy))
        hO (by rw [inter_comm]; rfl) hV (fun y _ hy => ?_) hρ _
      simp only [add_sub_cancel_right, val _ y hy]

end CriticalFK.P1250

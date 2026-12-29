import CriticalFK.P1854Facts
import CriticalFK.P1864Chart

/-! P1946: the change of clock and units in `P1854.Follows`: jumps, order of the jumps, composition. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Side
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1946
open S07 P1854

variable {X : Type} {r : ℝ} {f f' : ℂ → X} {t : ℝ≥0} {b b' : CriticalBranch}

/-- The time which belongs to u. -/
def clk (r : ℝ) (t u : ℝ≥0) : ℝ≥0 := t + Real.toNNReal r * u

theorem clk_lt (hr : 0 < r) {u v : ℝ≥0} : clk r t u < clk r t v ↔ u < v := by
  unfold clk
  rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ (Real.toNNReal_pos.2 hr)]

theorem clk_zero : clk r t 0 = t := by simp [clk]

theorem clk_onto (hr : 0 < r) {s : ℝ≥0} (hs : t ≤ s) : ∃ u, clk r t u = s := by
  refine ⟨(Real.toNNReal r)⁻¹ * (s - t), ?_⟩
  unfold clk
  rw [mul_inv_cancel_left₀ (Real.toNNReal_pos.2 hr).ne', add_tsub_cancel_of_le hs]

theorem clk_comp {r' : ℝ} (hr : 0 ≤ r) (t' u : ℝ≥0) : clk r t (clk r' t' u) = clk (r * r') (clk r t t') u := by
  unfold clk
  rw [Real.toNNReal_mul hr]; ring

theorem left_tendsto (v : CornerPath) (a : Side) (s : ℝ≥0) : Tendsto (sidePath v a) (𝓝[<] s) (𝓝 (sideLeft v a s)) :=
  (P164.coord_cadlag a v.2).tendsto_nhdsLT_leftLim s

theorem lt_bot {u : ℝ≥0} (hu : 0 < u) : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩

/-- Left limits, if the paths correspond before the time. -/
theorem left_of {v v' : CornerPath} {a a' : Side} {c : ℝ} (hr : 0 < r) {u : ℝ≥0} (hu : 0 < u)
    (h : ∀ s < u, sidePath v' a' (clk r t s) = r * sidePath v a s + c) : sideLeft v' a' (clk r t u) = r * sideLeft v a u + c := by
  have := lt_bot hu
  have hm : Tendsto (clk r t) (𝓝[<] u) (𝓝[<] (clk r t u)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Continuous (clk r t) := by unfold clk; fun_prop
      exact this.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with s hs using (clk_lt hr).2 hs
  refine tendsto_nhds_unique ((left_tendsto v' a' _).comp hm) ?_
  refine (((left_tendsto v a u).const_mul r).add_const c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using (h s hs).symm

section
variable (F : Follows r f f' t b b')
include F

theorem side (a : Side) (u : ℝ≥0) : sidePath (branchPath b') a (clk r t u) = r * sidePath (branchPath b) a u := F.sides a u

theorem left (hr : 0 < r) (a : Side) {u : ℝ≥0} (hu : 0 < u) : sideLeft (branchPath b') a (clk r t u) = r * sideLeft (branchPath b) a u := by
  have := left_of (t := t) (c := 0) (v := branchPath b) (v' := branchPath b') (a := a) (a' := a) hr hu fun s _ => by rw [side F, add_zero]
  rwa [add_zero] at this

theorem jump (hr : 0 < r) (a : Side) {u : ℝ≥0} (hu : 0 < u) : sideJump (branchPath b') a (clk r t u) = r * sideJump (branchPath b) a u := by
  unfold sideJump
  rw [side F, left F hr a hu]; ring

theorem life_iff (hr : 0 < r) (u : ℝ≥0) : ((clk r t u : ℝ≥0) : ℝ≥0∞) < (branchPath b').1 ↔ (u : ℝ≥0∞) < (branchPath b).1 := by
  rw [F.life]
  unfold clk
  rw [ENNReal.coe_add, ENNReal.coe_mul]
  rw [ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top]
  exact ENNReal.mul_lt_mul_iff_right (by exact_mod_cast (Real.toNNReal_pos.2 hr).ne') ENNReal.coe_ne_top

/-- **The jumps after the time t are the jumps of b.** -/
theorem jump_iff (hr : 0 < r) (a : Side) {u : ℝ≥0} (hu : 0 < u) : IsJump (branchPath b') (clk r t u,a) ↔ IsJump (branchPath b) (u,a) := by
  have h0 : 0 < clk r t u := lt_of_le_of_lt zero_le ((clk_lt (t := t) hr).2 hu)
  unfold IsJump
  rw [life_iff F hr, jump F hr a hu]
  simp [h0, hu, hr.ne']

theorem later_iff (hr : 0 < r) (a : Side) {s : ℝ≥0} : (IsJump (branchPath b') (s,a) ∧ t < s) ↔ ∃ u, clk r t u = s ∧ IsJump (branchPath b) (u,a) := by
  constructor
  · rintro ⟨h, hs⟩
    obtain ⟨u, rfl⟩ := clk_onto hr hs.le
    have hu : 0 < u := (clk_lt (t := t) hr).1 (by rwa [clk_zero])
    exact ⟨u, rfl, (jump_iff F hr a hu).1 h⟩
  · rintro ⟨u, rfl, h⟩
    refine ⟨(jump_iff F hr a h.1).2 h, ?_⟩
    have := (clk_lt (t := t) hr).2 h.1
    rwa [clk_zero] at this

/-- Composition: b₀ is followed by b from the time t₁ on, and b by b'. The charts have to agree on trunk points and pieces only. -/
theorem comp {b₀ : CriticalBranch} {r₁ : ℝ} {f₁ : ℂ → ℂ} {t₁ : ℝ≥0} {g : ℂ → X} (hr : 0 < r) (hr₁ : 0 < r₁) (G : Follows r₁ f₁ id t₁ b₀ b)
    (ht : ∀ u a, IsJump (branchPath b₀) (u,a) → g (b₀.exploration.geometry.trunk u) = f (f₁ (b₀.exploration.geometry.trunk u)))
    (hp : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = f (f₁ z)) : Follows (r * r₁) g f' (clk r t t₁) b₀ b' := by
  have e : ∀ u, clk r t (clk r₁ t₁ u) = clk r t t₁ + Real.toNNReal (r * r₁) * u := fun u => clk_comp hr.le t₁ u
  refine ⟨?_, fun a u => ?_, fun u a hj => ?_, fun u a c hj hc => ?_⟩
  · rw [F.life, G.life, ENNReal.ofReal_mul hr.le, mul_add, ← add_assoc, ← mul_assoc]
    unfold clk
    rw [ENNReal.coe_add, ENNReal.coe_mul]; rfl
  · rw [← e, side F, side G]; ring
  · have h1 := (jump_iff G hr₁ a hj.1).2 hj
    rw [← e]
    refine (F.trunk _ a h1).trans ?_
    rw [ht u a hj, ← G.trunk u a hj]; rfl
  · have h1 := (jump_iff G hr₁ a hj.1).2 hj
    obtain ⟨c₁, a1, a2, a3, a4⟩ := G.parts u a c hj hc
    obtain ⟨c₂, b1, b2, b3, b4⟩ := F.parts _ a c₁ h1 a1
    refine ⟨c₂, by rw [← e]; exact b1, a2, b3, ?_⟩
    rw [b4, ← image_id (c₁.chart '' Metric.ball 0 1), a4, image_image]
    exact image_congr fun z hz => (hp z (a2 hz)).symm
end

/-- A jump has its component. -/
theorem component_some {b : CriticalBranch} (h : MatchedJumps b) {j : ℝ≥0 × Side} (hj : IsJump (branchPath b) j) :
    ∃ c, jumpComponent b j.1 j.2 = some c := by
  obtain ⟨n, ⟨c, h1, h2, h3⟩, -⟩ := h.2 j hj
  have h4 : ∃ n c, b.exploration.offspring n = some c ∧ c.time = j.1 ∧ c.side = toBool j.2 := ⟨n, c, h1, h2, h3⟩
  obtain ⟨c', h5, -⟩ := Nat.find_spec h4
  refine ⟨c', ?_⟩
  unfold jumpComponent
  rw [dite_eq_left h4, h5]

end CriticalFK.P1946

import CriticalFK.P2179Rim
import CriticalFK.P2232

/-! P2252, part 1: **limits of numbered slots.** If the slots of a family with numbers near r (over the scale) are near the point f r, for every r of a window (`Near`), and every number of the window has a slot (`Filled`),
then the part of the family in the window tends to the image of the window (`limit_arc`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2252
open I01
open P2178 (trace)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

/-- Slots with a number near r are near q. -/
def Near (y : RawSurfaceData Ω) (ω : Ω) (S : ℕ → ℕ → ℕ → Prop) (r : ℝ) (q : ST1.Sphere) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ᶠ j in atTop, ∀ x ℓ, S j x ℓ → |(x : ℝ) / y.primary.scale j - r| < δ → ∀ p ∈ trace y ω j ℓ, dist p q < ε

/-- Every number between u and w has a slot, with an edge. -/
def Filled (y : RawSurfaceData Ω) (ω : Ω) (S : ℕ → ℕ → ℕ → Prop) (u w : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ x : ℕ, u * y.primary.scale j ≤ x → (x : ℝ) ≤ w * y.primary.scale j → ∃ ℓ, S j x ℓ ∧ (trace y ω j ℓ).Nonempty

theorem limit_arc {S : ℕ → ℕ → ℕ → Prop} (hs : Tendsto y.primary.scale atTop atTop) {f : ℝ → ST1.Sphere} (hf : Continuous f) {u w : ℝ} (h0 : 0 ≤ u) (h1 : u < w)
    (hN : ∀ r ∈ Icc u w, Near y ω S r (f r)) (hF : Filled y ω S u w) :
    (spatialUpperLimit fun j => ⋃ a ∈ {a : ℕ × ℕ | S j a.2 a.1 ∧ u * y.primary.scale j ≤ a.2 ∧ (a.2 : ℝ) ≤ w * y.primary.scale j}, trace y ω j a.1) = f '' Icc u w := by
  have hK : IsClosed (f '' Icc u w) := (isCompact_Icc.image hf).isClosed
  refine Subset.antisymm ((P1848.of_upper fun ε hε => ?_).trans hK.closure_subset) ?_
  · have hN' : ∀ r : ℝ, ∃ δ > 0, r ∈ Icc u w → ∀ᶠ j in atTop, ∀ x ℓ, S j x ℓ → |(x : ℝ) / y.primary.scale j - r| < δ → ∀ p ∈ trace y ω j ℓ, dist p (f r) < ε := fun r => by
      by_cases hr : r ∈ Icc u w
      · obtain ⟨δ, h, h'⟩ := hN r hr ε hε; exact ⟨δ, h, fun _ => h'⟩
      · exact ⟨1, one_pos, fun h => absurd h hr⟩
    choose δ d0 d1 using hN'
    obtain ⟨t, t1, t2⟩ := (isCompact_Icc (a := u) (b := w)).elim_nhds_subcover (fun r => Metric.ball r (δ r)) fun r _ => Metric.ball_mem_nhds r (d0 r)
    filter_upwards [(Filter.eventually_all_finset t).2 fun r hr => d1 r (t1 r hr), hs.eventually_gt_atTop 0] with j k1 k2 p hp
    obtain ⟨a, ⟨a1, a2, a3⟩, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨r, r1, r2⟩ := mem_iUnion₂.1 (t2 ⟨(le_div_iff₀ k2).2 a2, (div_le_iff₀ k2).2 a3⟩)
    exact ⟨f r, mem_image_of_mem f (t1 r r1), k1 r r1 _ _ a1 (by rwa [Metric.mem_ball, Real.dist_eq] at r2) p hp⟩
  · rintro _ ⟨r, hr, rfl⟩
    refine P1848.mem_upper fun ε hε => ?_
    obtain ⟨δ, d0, d1⟩ := hN r hr ε hε
    have a1 : max u (r - δ / 2) < min w (r + δ / 2) := max_lt (lt_min h1 (by linarith [hr.1])) (lt_min (by linarith [hr.2]) (by linarith))
    filter_upwards [d1, hF, P2179.nat_in hs (h0.trans (le_max_left u (r - δ / 2))) a1, hs.eventually_gt_atTop 0] with j k1 k2 ⟨x, x1, x2⟩ k3
    have b1 := (mul_le_mul_of_nonneg_right (le_max_left u (r - δ / 2)) k3.le).trans x1
    have b2 := x2.trans (mul_le_mul_of_nonneg_right (min_le_left w (r + δ / 2)) k3.le)
    have b3 := (mul_le_mul_of_nonneg_right (le_max_right u (r - δ / 2)) k3.le).trans x1
    have b4 := x2.trans (mul_le_mul_of_nonneg_right (min_le_right w (r + δ / 2)) k3.le)
    obtain ⟨ℓ, l1, p, hp⟩ := k2 x b1 b2
    refine ⟨p, mem_iUnion₂.2 ⟨(ℓ, x), ⟨l1, b1, b2⟩, hp⟩, k1 x ℓ l1 ?_ p hp⟩
    rw [← le_div_iff₀ k3] at b3
    rw [← div_le_iff₀ k3] at b4
    rw [abs_lt]; constructor <;> linarith

/-! ### Slots of a whole rim -/

/-- From `P2185.Sits`. -/
theorem near_rim {b : S12.Address} {r : ℝ} {q : ST1.Sphere} (h : P2185.Sits y ω b r q) : Near y ω (fun j x ℓ => P2178.RimAt y ω j b x ℓ) r q := by
  intro ε hε
  obtain ⟨δ, h1, h2⟩ := h ε hε
  refine ⟨δ, h1, ?_⟩
  filter_upwards [h2] with j j1 x ℓ ⟨c, c1, c2⟩ hx p hp
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨s, s1, s2⟩ := mem_iUnion₂.1 hp'
  exact j1 c c1 x ℓ c2 hx s s1 p' s2

/-- All numbers below the length of the rim are used. -/
theorem fill_rim (S : P1860.Fit y ω) {b : S12.Address} {p : S12.PrimaryNode} (hp : P598.nodeAt (surfaceInput y ω) b = some p) {u w : ℝ} (hw : w < P598.perimOf p) :
    Filled y ω (fun j x ℓ => P2178.RimAt y ω j b x ℓ) u w := by
  obtain ⟨⟨F, F1, F2⟩, -⟩ := P2232.rim_length S hp
  have g := S.sam.fine.base
  filter_upwards [P1374.call_ev g (P2036.nodeAt_inr hp), F1.eventually_const_lt hw, g.scale.eventually_gt_atTop 0] with j ⟨c, hc⟩ j1 j2 x _ x2
  rw [F2 j c hc, lt_div_iff₀ j2] at j1
  have hx : x < c.disk.boundary.length := by rw [P656.boundary_length]; exact_mod_cast x2.trans_lt j1
  refine ⟨_, ⟨c, hc, List.getElem?_eq_getElem hx⟩, ?_⟩
  obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 (List.getElem_mem hx)
  exact Set.Nonempty.image _ ⟨_, mem_iUnion₂.2 ⟨_, hd, P506.sideOrigin_mem_trace _ _⟩⟩

end CriticalFK.P2252

import CriticalFK.P2252Outer
import CriticalFK.P2203Port

/-! P2271, part 4: **limits of numbered slots.** `near_lim`: limits of places are places; `near_one`: a number has one place; `rims_of`: if every number below the length has a place and different numbers have different places, then disjoint windows
of the interface have disjoint parts, and no part is empty. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2271
open I01
open P2178 (trace Even)
open P2252 (Near Filled)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {S : ℕ → ℕ → ℕ → Prop}

/-- A slot with a number close to c. -/
theorem slot_near (hP : Tendsto y.primary.scale atTop atTop) {u w c δ : ℝ} (h0 : 0 ≤ u) (h1 : u < c) (h2 : c < w) (hF : Filled y ω S u w) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∃ x ℓ, S j x ℓ ∧ |(x : ℝ) / y.primary.scale j - c| < δ ∧ (trace y ω j ℓ).Nonempty := by
  have a1 : max u (c - δ / 2) < min w (c + δ / 2) := max_lt (lt_min (h1.trans h2) (by linarith)) (lt_min (by linarith) (by linarith))
  filter_upwards [hF, P2179.nat_in hP (h0.trans (le_max_left u (c - δ / 2))) a1, hP.eventually_gt_atTop 0] with j k2 ⟨x, x1, x2⟩ k3
  have b1 := (mul_le_mul_of_nonneg_right (le_max_left u (c - δ / 2)) k3.le).trans x1
  have b2 := x2.trans (mul_le_mul_of_nonneg_right (min_le_left w (c + δ / 2)) k3.le)
  have b3 := (mul_le_mul_of_nonneg_right (le_max_right u (c - δ / 2)) k3.le).trans x1
  have b4 := x2.trans (mul_le_mul_of_nonneg_right (min_le_right w (c + δ / 2)) k3.le)
  obtain ⟨ℓ, l1, hp⟩ := k2 x b1 b2
  refine ⟨x, ℓ, l1, ?_, hp⟩
  rw [← le_div_iff₀ k3] at b3
  rw [← div_le_iff₀ k3] at b4
  rw [abs_lt]; constructor <;> linarith

/-- A number has one place. -/
theorem near_one (hP : Tendsto y.primary.scale atTop atTop) {u w c : ℝ} (h0 : 0 ≤ u) (h1 : u < c) (h2 : c < w) (hF : Filled y ω S u w) {z z' : ST1.Sphere} (h : Near y ω S c z) (h' : Near y ω S c z') : z = z' := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ, d0, d1⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨δ', d0', d1'⟩ := h' (ε / 2) (half_pos hε)
  obtain ⟨j, k1, k2, x, ℓ, l1, l2, p, hp⟩ := (d1.and (d1'.and (slot_near hP h0 h1 h2 hF (lt_min d0 d0')))).exists
  have e1 := k1 x ℓ l1 (l2.trans_le (min_le_left _ _)) p hp
  have e2 := k2 x ℓ l1 (l2.trans_le (min_le_right _ _)) p hp
  linarith [dist_triangle_left z z' p]

/-- **Limits of places are places.** -/
theorem near_lim (hP : Tendsto y.primary.scale atTop atTop) (hE : Even y ω S) {u w c : ℝ} (h0 : 0 ≤ u) (h1 : u < c) (h2 : c < w) (hF : Filled y ω S u w) {z : ST1.Sphere}
    (h : ∀ ε > 0, ∃ c' z', |c' - c| < ε ∧ Near y ω S c' z' ∧ dist z' z < ε) : Near y ω S c z := by
  intro ε hε
  obtain ⟨δ, d0, hd⟩ := hE (ε / 3) (by positivity)
  obtain ⟨c', z', e1, e2, e3⟩ := h (min (ε / 3) (min (δ / 4) (min (c - u) (w - c)))) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by linarith) (by linarith))))
  obtain ⟨f1, f2⟩ := lt_min_iff.1 e1
  obtain ⟨f2, f3⟩ := lt_min_iff.1 f2
  obtain ⟨f3, f4⟩ := lt_min_iff.1 f3
  have f3 := (abs_lt.1 f3).1
  have f4 := (abs_lt.1 f4).2
  obtain ⟨η, n0, n1⟩ := e2 (ε / 3) (by positivity)
  refine ⟨δ / 4, by positivity, ?_⟩
  filter_upwards [hd, n1, slot_near hP h0 (show u < c' by linarith) (show c' < w by linarith) hF (lt_min n0 (show 0 < δ / 4 by positivity)), hP.eventually_gt_atTop 0] with j k1 k2 ⟨x', ℓ', l1, l2, p', hp'⟩ k3 x ℓ hx hx1 p hp
  obtain ⟨l2, l3⟩ := lt_min_iff.1 l2
  have g1 := k2 x' ℓ' l1 l2 p' hp'
  have g2 := k1 x x' ℓ ℓ' hx l1 (by
    have : |(x : ℝ) / y.primary.scale j - x' / y.primary.scale j| ≤ δ := by
      rw [abs_lt] at hx1 l3 f2; rw [abs_le]; constructor <;> linarith
    rwa [← sub_div, abs_div, abs_of_pos k3, div_le_iff₀ k3] at this) p hp p' hp'
  have g3 := e3.trans_le (min_le_left _ _)
  linarith [dist_triangle4 p p' z' z]

variable {F : ℕ → List (ℕ × ℕ)}

/-- **An interface whose numbers have different places is simple.** -/
theorem rims_of (hP : Tendsto y.primary.scale atTop atTop) {L : ℝ} (hL : P2203.Cap y.primary.scale F L) (hT : ∀ᶠ j in atTop, ∀ a ∈ F j, (trace y ω j a.1).Nonempty) {f : ℝ → ST1.Sphere}
    (hN : ∀ c, 0 < c → c < L → Near y ω (fun j n ℓ => (ℓ,n) ∈ F j) c (f c)) (hD : ∀ c c', 0 < c → c < c' → c' < L → f c ≠ f c')
    {α β α' β' : ℝ} (h1 : α ≤ β) (h2 : β < α') (h3 : α' ≤ β') (g : ∃ α₀ β₀, 0 ≤ α₀ ∧ α₀ < α ∧ β < β₀ ∧ P2025.Covers y.primary.scale F α₀ β₀) (g' : ∃ α₀ β₀, 0 ≤ α₀ ∧ α₀ < α' ∧ β' < β₀ ∧ P2025.Covers y.primary.scale F α₀ β₀) :
    (P2025.trace y ω F α β).Nonempty ∧ Disjoint (P2025.trace y ω F α β) (P2025.trace y ω F α' β') := by
  have pos : ∀ᶠ j in atTop, 0 < y.primary.scale j := hP.eventually_gt_atTop 0
  -- the points of a part
  have key : ∀ {α β : ℝ}, α ≤ β → (∃ α₀ β₀, 0 ≤ α₀ ∧ α₀ < α ∧ β < β₀ ∧ P2025.Covers y.primary.scale F α₀ β₀) → ∀ z ∈ P2025.trace y ω F α β, ∃ c ∈ Icc α β, z = f c := by
    rintro α β h1 ⟨α₀, β₀, a1, a2, a3, a4⟩ z hz
    have hβ : β < L := a3.trans_le (hL _ _ a1 (by linarith) a4)
    by_contra hn
    push Not at hn
    have hN' : ∀ c : ℝ, ∃ δ > 0, c ∈ Icc α β → ∀ᶠ j in atTop, ∀ a ∈ F j, |(a.2 : ℝ) / y.primary.scale j - c| < 2 * δ → ∀ p ∈ trace y ω j a.1, dist p (f c) < dist z (f c) / 2 := fun c => by
      by_cases hc : c ∈ Icc α β
      · obtain ⟨δ, d0, d1⟩ := hN c (by linarith [hc.1]) (by linarith [hc.2]) (dist z (f c) / 2) (half_pos (dist_pos.2 (hn c hc)))
        exact ⟨δ / 2, by positivity, fun _ => d1.mono fun j hj a ha h => hj a.2 a.1 ha (by linarith)⟩
      · exact ⟨1, one_pos, fun h => absurd h hc⟩
    choose δ d0 d1 using hN'
    obtain ⟨t, t1, t2⟩ := (isCompact_Icc (a := α) (b := β)).elim_nhds_subcover (fun c => Metric.ball c (δ c)) fun c _ => Metric.ball_mem_nhds c (d0 c)
    have tn : t.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := t2 (left_mem_Icc.2 h1)
      simp [h] at this
    obtain ⟨m, m0, m1⟩ : ∃ m > 0, ∀ c ∈ t, m ≤ δ c := ⟨t.inf' tn δ, (Finset.lt_inf'_iff tn).2 fun c _ => d0 c, fun c hc => Finset.inf'_le _ hc⟩
    obtain ⟨e, e0, e1⟩ : ∃ e > 0, ∀ c ∈ t, e ≤ dist z (f c) / 2 := ⟨t.inf' tn fun c => dist z (f c) / 2, (Finset.lt_inf'_iff tn).2 fun c hc => half_pos (dist_pos.2 (hn c (t1 c hc))), fun c hc => Finset.inf'_le _ hc⟩
    have hz1 := (P2199.trace_iff (lo := α - m) (hi := β + m) pos (by linarith) (by linarith)).1 hz (α - m / 2) (β + m / 2) (by linarith) (by linarith) (by linarith) (by linarith)
    obtain ⟨k, hk⟩ := eventually_atTop.1 (((Filter.eventually_all_finset t).2 fun c hc => d1 c (t1 c hc)).and pos)
    obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz1 k) e e0
    obtain ⟨j, hj, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨a, ⟨b1, b2, b3⟩, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨k1, k2⟩ := hk j hj
    rw [← le_div_iff₀ k2] at b2
    rw [← div_le_iff₀ k2] at b3
    -- the nearest point of the window
    obtain ⟨r, hr, r1⟩ : ∃ r ∈ Icc α β, |(a.2 : ℝ) / y.primary.scale j - r| ≤ m / 2 := by
      refine ⟨max α (min β ((a.2 : ℝ) / y.primary.scale j)), ⟨le_max_left _ _, max_le h1 (min_le_left _ _)⟩, ?_⟩
      rcases le_total ((a.2 : ℝ) / y.primary.scale j) α with h | h
      · rw [min_eq_right (h.trans h1), max_eq_left h, abs_le]; constructor <;> linarith
      · rcases le_total ((a.2 : ℝ) / y.primary.scale j) β with h' | h'
        · rw [min_eq_right h', max_eq_right h, sub_self, abs_zero]; positivity
        · rw [min_eq_left h', max_eq_right h1, abs_le]; constructor <;> linarith
    obtain ⟨c, c1, c2⟩ := mem_iUnion₂.1 (t2 hr)
    rw [Metric.mem_ball, Real.dist_eq] at c2
    have q1 := k1 c c1 a b1 (by have := m1 c c1; rw [abs_le] at r1; rw [abs_lt] at c2 ⊢; constructor <;> linarith) p hp
    have q2 := e1 c c1
    linarith [dist_triangle z p (f c)]
  refine ⟨?_, disjoint_left.2 fun z hz hz' => ?_⟩
  · obtain ⟨α₀, β₀, a1, a2, a3, a4⟩ := g
    have hβ : β < L := a3.trans_le (hL _ _ a1 (by linarith) a4)
    refine ⟨f α, (P2199.trace_iff (lo := α₀) (hi := β₀) pos a2 a3).2 fun φ ψ b1 b2 b3 b4 => P1848.mem_upper fun ε hε => ?_⟩
    obtain ⟨δ, d0, d1⟩ := hN α (by linarith) (by linarith) ε hε
    have hm : max φ (α - δ / 2) < min ψ (α + δ / 2) := max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    filter_upwards [d1, hT, a4 φ ψ b1 (by linarith) b4, P2179.nat_in hP ((a1.trans b1.le).trans (le_max_left φ (α - δ / 2))) hm, pos] with j k1 k2 k3 ⟨x, x1, x2⟩ k4
    have q1 := (mul_le_mul_of_nonneg_right (le_max_left φ (α - δ / 2)) k4.le).trans x1
    have q2 := x2.trans (mul_le_mul_of_nonneg_right (min_le_left ψ (α + δ / 2)) k4.le)
    have q3 := (mul_le_mul_of_nonneg_right (le_max_right φ (α - δ / 2)) k4.le).trans x1
    have q4 := x2.trans (mul_le_mul_of_nonneg_right (min_le_right ψ (α + δ / 2)) k4.le)
    obtain ⟨a, ha, rfl⟩ := k3 x q1 q2
    obtain ⟨p, hp⟩ := k2 a ha
    rw [← le_div_iff₀ k4] at q3
    rw [← div_le_iff₀ k4] at q4
    exact ⟨p, mem_iUnion₂.2 ⟨a, ⟨ha, q1, q2⟩, hp⟩, k1 a.2 a.1 ha (by rw [abs_lt]; constructor <;> linarith) p hp⟩
  · obtain ⟨c, c1, rfl⟩ := key h1 g z hz
    obtain ⟨c', c2, e⟩ := key h3 g' _ hz'
    obtain ⟨α₀, β₀, a1, a2, a3, a4⟩ := g
    obtain ⟨α₁, β₁, b1, b2, b3, b4⟩ := g'
    exact hD c c' (by linarith [c1.1]) (by linarith [c1.2, c2.1]) (by linarith [c2.2, hL _ _ b1 (by linarith) b4]) e

end CriticalFK.P2271

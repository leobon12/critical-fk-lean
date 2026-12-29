import CriticalFK.P1491Main

/-! P1491: from the limit sets of beginning and end of an exploration (`StartSets`) to connected sets at a fixed distance (`StartSep`). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P1491
open I01 P579

variable {N' : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N' n)} {e : PassageCase} {ρ : ℕ → ℝ} {G : ∀ n, DrawnTrace (M n)} {o : ℕ → ℕ}
  {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere} {ψ : ℂ → ST1.Sphere} {N F : Set ST1.Sphere}

/-- **The inner half with one constant**, for a main exploration. -/
theorem start_sep (hD : Disc (fun n => ((G n).state 0).cell) h ψ) (hS : StartSets e ρ G o h (ψ '' closedBall 0 1) N F) :
    ∃ ε > 0, ∀ᶠ n in atTop, StartSep e (ρ n) (unitPerimeter (ρ n)) (G n) (o n) (h n) ε := by
  obtain ⟨a, ha, hNF⟩ := far_apart hS.compact_near hS.compact_far hS.disj
  obtain ⟨b, hb, hb'⟩ := hS.arc_far
  obtain ⟨c, hc, hc'⟩ := hS.arc_near
  obtain ⟨ε, hε, e1, e2, e3⟩ : ∃ ε > 0, 4 * ε ≤ a ∧ 4 * ε ≤ b ∧ 4 * ε ≤ c :=
    ⟨min a (min b c) / 4, by positivity, by have := min_le_left a (min b c); linarith,
      by have := (min_le_right a _).trans (min_le_left b c); linarith, by have := (min_le_right a _).trans (min_le_right b c); linarith⟩
  obtain ⟨δ, hδ, hN⟩ := thicken hD.linked (fun u hu => hD.dense u (hS.sub_near hu)) hS.compact_near hS.conn_near.isPreconnected
    hS.conn_near.nonempty hε
  obtain ⟨δ', hδ', hF⟩ := thicken hD.linked (fun u hu => hD.dense u (hS.sub_far hu)) hS.compact_far hS.conn_far.isPreconnected
    hS.conn_far.nonempty hε
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hN, hF, hb', hc', hS.near_cell, hS.far_cell, hS.arc_cell, hS.near δ hδ, hS.arc δ hδ, hS.far δ' hδ', hS.touch δ' hδ']
    with n gN gF g1 g2 g3 g4 g5 g6 g7 g8 g9
  have g1' : ∀ p ∈ startArc e (unitPerimeter (ρ n)) (G n) (o n) 6, ∀ u ∈ F, b ≤ dist (h n p) u := g1
  have g2' : ∀ p ∈ startBeyond e (unitPerimeter (ρ n)) (G n) (o n) 6, ∀ u ∈ N, c ≤ dist (h n p) u := g2
  obtain ⟨z, hz, hzF⟩ := g9
  have hzC := arc_cell _ _ _ hz
  obtain ⟨N₁, n1, n2, n3, n4⟩ := gN (closure (nearStart e (ρ n) (unitPerimeter (ρ n)) (G n)) ∪ startArc e (unitPerimeter (ρ n)) (G n) (o n) 4)
    (union_subset g3 (arc_cell _ _ _)) (by rintro p (hp | hp); exacts [g6 p hp, g7 p hp])
  obtain ⟨F₁, f1, f2, f3, f4⟩ := gF (closure (farStart e (ρ n) (G n)) ∪ {z}) (union_subset g4 (singleton_subset_iff.2 hzC))
    (by rintro p (hp | rfl); exacts [g8 p hp, hzF])
  refine ⟨g5, N₁, F₁, n2, subset_union_left.trans n3, subset_union_right.trans n3, n1, f2, subset_union_left.trans f3, f1,
    ⟨z, f3 (.inr rfl), hz⟩, fun x hx x' hx' => ?_, fun x hx x' hx' => ?_, fun x hx x' hx' => ?_⟩
  · obtain ⟨u, hu, h1⟩ := f4 x' hx'
    have := g1' x hx u hu
    have := dist_triangle (h n x) (h n x') u
    linarith
  · obtain ⟨u, hu, h1⟩ := n4 x hx
    obtain ⟨u', hu', h2⟩ := f4 x' hx'
    have := hNF u hu u' hu'
    have := dist_triangle4 u (h n x) (h n x') u'
    rw [dist_comm] at h1
    linarith
  · obtain ⟨u, hu, h1⟩ := n4 x hx
    have := g2' x' hx' u hu
    have := dist_triangle_left (h n x') u (h n x)
    linarith

end CriticalFK.P1491

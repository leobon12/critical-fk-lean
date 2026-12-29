import CriticalFK.P1484
import CriticalFK.P1640Cells

/-! P1764: two placements of the same finite maps. A point of a cell is near ONE point of a child cell in both placements
at once. This is `P1484.window_hit` and `P1484.survivor_hit` for two placements. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1764
open S08 I01 P1153 P1374 ST1 P1484

/-- A curve of points of the sphere which reads small numbers. -/
theorem reader {ε : ℝ} (hε : 0 < ε) : ∃ (γ : ℝ → ST3.Sphere) (D η : ℝ), 0 < η ∧ (∀ u v : ST1.Sphere, dist u v ≤ D) ∧
    (∀ t, 0 ≤ t → t ≤ D → dist (γ 0) (γ t) < 3 * η → t < ε) ∧
    ∃ δ, 0 < δ ∧ ∀ s t, 0 ≤ s → s ≤ D → 0 ≤ t → t ≤ D → |s - t| < δ → dist (γ s) (γ t) < η := by
  let D := Metric.diam (univ : Set ST1.Sphere)
  have hD : ∀ u v : ST1.Sphere, dist u v ≤ D := fun u v =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ u) (mem_univ v)
  let γ : ℝ → ST3.Sphere := fun t => (((t : ℂ) : OnePoint ℂ))
  have hγ : Continuous γ := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hi : ∀ s t, γ s = γ t → s = t := fun s t h => Complex.ofReal_injective (OnePoint.coe_injective h)
  obtain ⟨η, hη, h1⟩ : ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Icc ε D, 3 * η ≤ dist (γ 0) (γ t) := by
    rcases (Icc ε D).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by rw [h]; simp⟩
    · obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn h
        (f := fun t => dist (γ 0) (γ t)) (continuous_const.dist hγ).continuousOn
      have h0 : 0 < dist (γ 0) (γ t) := dist_pos.2 fun h => by
        have := hi _ _ h; have := ht.1; linarith
      exact ⟨dist (γ 0) (γ t) / 3, by positivity, fun s hs => by have := hm hs; simp only [mem_ofPred_eq] at this; linarith⟩
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 D) hγ.continuousOn) η hη
  refine ⟨γ, D, η, hη, hD, fun t h3 h4 h5 => ?_, δ, hδ, fun s t a b c d h => h2 s ⟨a, b⟩ t ⟨c, d⟩ (by rwa [Real.dist_eq])⟩
  by_contra hn
  exact absurd h5 (not_lt.2 (h1 t ⟨not_lt.1 hn, h4⟩))

/-- One point of the detached child is near in both placements. -/
theorem exposed_both {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ {k : ℕ} {x : FiniteSample k}
    {z : PeelState (representative x.1.1)} {a : PeelEvent (representative x.1.1)}, P872.Exact z.disk → Fair z.disk →
    IsPeelEvent x z a → 0 < a.child.filling.1 → ∀ {K H : FlagSphere (representative x.1.1).1.val → ST1.Sphere},
    (∀ u p q, dist (K (flagInclusion _ u p)) (K (flagInclusion _ u q)) < δ) →
    (∀ u p q, dist (H (flagInclusion _ u p)) (H (flagInclusion _ u q)) < δ) →
    ∀ {y}, y ∈ exposedOperation x z a → ∃ p ∈ a.child.cell, dist (K y) (K p) < ε ∧ dist (H y) (H p) < ε := by
  obtain ⟨γ, D, η, hη, hD, h1, δ, hδ, h2⟩ := reader hε
  refine ⟨δ, hδ, fun {k x z a} hz hF ha hp {K H} hK hH {y} hy => ?_⟩
  let d := fun y' => max (dist (K y) (K y')) (dist (H y) (H y'))
  have d0 : ∀ y', 0 ≤ d y' := fun y' => le_max_of_le_left dist_nonneg
  have d1 : ∀ y', d y' ≤ D := fun y' => max_le (hD _ _) (hD _ _)
  have dy : d y = 0 := by simp [d]
  obtain ⟨p, hp, h⟩ := exposed_near hz hF ha hp (f := fun y' => γ (d y')) (η := η) (fun u p q => by
    refine h2 _ _ (d0 _) (d1 _) (d0 _) (d1 _) ((abs_max_sub_max_le_max _ _ _ _).trans_lt (max_lt ?_ ?_))
    · rw [dist_comm (K y), dist_comm (K y)]; exact (abs_dist_sub_le _ _ _).trans_lt (hK u p q)
    · rw [dist_comm (H y), dist_comm (H y)]; exact (abs_dist_sub_le _ _ _).trans_lt (hH u p q)) hy
  have h3 := h1 _ (d0 p) (d1 p) (by simpa only [dy] using h)
  exact ⟨p, hp, (le_max_left _ _).trans_lt h3, (le_max_right _ _).trans_lt h3⟩

abbrev Place (p : PrimaryData Unit) := ∀ j, FlagSphere (representative (p.finite j ()).2.1.1.1).1.val ≃ₜ ST1.Sphere

/-- The same finite maps and limits with another placement. -/
def moved (p : PrimaryData Unit) (H : Place p) : PrimaryData Unit := { p with placement := fun _ j => H j }

variable {p : PrimaryData Unit} {H : Place p} {a : S12.Address} {v : S12.PrimaryNode}

theorem moved_base (g : Base p ()) : Base (moved p H) () := ⟨g.scale, g.node, g.ring, g.life, g.len, g.blue, g.req, g.free⟩

/-- The point `z` is near a point of the cell `A` in both placements. -/
def Hit (p : PrimaryData Unit) (H : Place p) (A : S12.Address) (ε : ℝ) (j : ℕ)
    (z : FlagSphere (representative (p.finite j ()).2.1.1.1).1.val) : Prop :=
  ∃ d, finiteCaller (p.finite j ()) A = some d ∧ ∃ y ∈ d.disk.cell,
    dist (p.placement () j z) (p.placement () j y) < ε ∧ dist (H j z) (H j y) < ε

end CriticalFK.P1764

import CriticalFK.P1479Finite

/-! P1479: a set which lies in every survivor of a fixed node is pinned: late survivors are small (`EndMesh`), and a late child with a small
limit cell lies in a late survivor. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1479
open S48 S07 I01 P1153 P1376

/-- The path of a node has jumps after each time before its end. -/
theorem jumps_late {v : CornerPath} (hv : CornerRegular v) (hI : IntrinsicClock v) {L : ℝ} (hL : 0 < L) {s : ℝ}
    (hs : ENNReal.ofReal s < ENNReal.ofReal (L * v.1.toReal)) :
    ∃ τ : ℝ≥0, s.toNNReal < τ ∧ (τ : ℝ) ≤ L * v.1.toReal ∧ G (P661.limPath v L) τ ≠ 0 := by
  set c : ℝ≥0 := Real.toNNReal L⁻¹ with hc
  have hcL : c * Real.toNNReal L = 1 := by
    rw [hc, ← Real.toNNReal_mul (inv_pos.2 hL).le, inv_mul_cancel₀ hL.ne', Real.toNNReal_one]
  have hc0 : 0 < c := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have hfin : (v.1.toNNReal : ℝ≥0∞) = v.1 := ENNReal.coe_toNNReal hv.2.1.ne
  have hs' : s.toNNReal < Real.toNNReal L * v.1.toNNReal := by
    have h1 : s.toNNReal < (L * v.1.toReal).toNNReal := ENNReal.coe_lt_coe.1 hs
    rw [Real.toNNReal_mul hL.le, show v.1.toReal.toNNReal = v.1.toNNReal from Real.toNNReal_coe] at h1
    exact h1
  have h2 : c * s.toNNReal < v.1.toNNReal := by
    have := mul_lt_mul_of_pos_left hs' hc0
    rwa [← mul_assoc, hcL, one_mul] at this
  obtain ⟨w, h3, h4⟩ := exists_between h2
  obtain ⟨u, ⟨h5, h6⟩, h7⟩ := P472.jumps_dense hI .left h3 (by rw [← hfin]; exact ENNReal.coe_lt_coe.2 h4)
  have hu : c * (Real.toNNReal L * u) = u := by rw [← mul_assoc, hcL, one_mul]
  refine ⟨Real.toNNReal L * u, ?_, ?_, ?_⟩
  · rw [← hu] at h5; exact lt_of_mul_lt_mul_left h5 zero_le
  · rw [NNReal.coe_mul, Real.coe_toNNReal _ hL.le]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (h6.trans h4).le) hL.le
  · obtain ⟨m, hm⟩ := ((P142.isJumpEnumeration.2 v).1 _).1 h7
    have h8 := P1379.jump_at hv hL (τ := Real.toNNReal L * u) (b := .left) (by rw [← hc, hu]; exact hm)
    rw [← abs_pos, h8]
    exact mul_pos hL (P660.jump_pos (by rw [hm]; rfl))

/-- **Sets in all survivors are pinned.** -/
theorem pinned {p : PrimaryData Unit} (g : Good p ()) (hE : EndMesh p ()) {A : S12.Address} {v : S12.PrimaryNode}
    (hv : (p.limit ()).tree A = .inr v)
    (hj : ∀ s : ℝ, ENNReal.ofReal s < life v → ∃ τ : ℝ≥0, s.toNNReal < τ ∧ τ ≤ upTo v ∧ G (path v) τ ≠ 0)
    {S : ℕ → Set ST1.Sphere} (hS : ∀ᶠ j in atTop, (S j).Nonempty ∧ ∀ i z, requestState (p.finite j ()) A i = some z →
      S j ⊆ p.placement () j '' z.disk.cell) : P1377.SetCauchy S := by
  intro ε hε
  have hε8 : 0 < ε / 8 := by positivity
  obtain ⟨-, t, ht, htl, hend⟩ := hE A (ε / 8) hε8 v hv
  obtain ⟨τ, h1, h2, h3⟩ := hj t htl
  obtain ⟨σ, ⟨hσ, -⟩, m, ⟨ε₁, he, hkid⟩, hsm⟩ := small_before g hv h1 h2 h3 hε8
  have hσ' : t < σ := (Real.toNNReal_lt_iff_lt_coe ht.le).1 hσ
  have key : ∀ᶠ j in atTop, (S j).Nonempty ∧ ∃ w ∈ (p.limit ()).cell (P873.child A m), ∀ y ∈ S j, dist y w < ε / 4 := by
    filter_upwards [hS, hend, hkid, g.near (P873.child A m) (ε / 8) hε8,
      matched_ev g.scale hv (g.node A) (g.life A v hv) g.ring (lt_min he (sub_pos.2 hσ')),
      (T_atTop g.scale).eventually_gt_atTop 0] with j ⟨k1, k2⟩ k3 k4 k5 ⟨R, M⟩ hT
    obtain ⟨i, ev, c, q1, q2, q3, q4, q5⟩ := k4 _ (min_le_left _ _) R M
    have hi : t * F05.peelingTime (p.scale j) ≤ i := by
      have h5 := (abs_le.1 ((M.near q1).trans (min_le_right _ _))).1
      rw [← le_div_iff₀ hT]; linarith
    obtain ⟨z, r1, r2, r3, -⟩ := state_before q3 q2
    have hz := k3 i z hi r1
    obtain ⟨y, hy⟩ := P1376.cell_nonempty q5
    obtain ⟨w, hw, hyw⟩ := k5 (p.placement () j y) (by
      simp only [finitePrimaryCell, q4]
      rw [P505.detachedCaller_disk]
      exact mem_image_of_mem _ hy)
    refine ⟨k1, w, hw, fun y' hy' => ?_⟩
    have h6 := hz _ (k2 i z r1 hy') _ (mem_image_of_mem _ ((P1374.event_cells r3 r2).1 hy))
    linarith [dist_triangle y' (p.placement () j y) w]
  obtain ⟨j₀, -, w₀, hw₀, -⟩ := key.exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 key
  have near : ∀ j ≥ N, ∀ y ∈ S j, dist y w₀ < ε / 2 := fun j hj y hy => by
    obtain ⟨-, w, hw, h⟩ := hN j hj
    linarith [dist_triangle y w w₀, h y hy, hsm w hw w₀ hw₀]
  refine ⟨N, fun j hj k hk => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨y', hy'⟩ := (hN k hk).1
    exact ⟨y', hy', by linarith [dist_triangle_right y y' w₀, near j hj y hy, near k hk y' hy']⟩
  · obtain ⟨y', hy'⟩ := (hN j hj).1
    exact ⟨y', hy', by linarith [dist_triangle_right y' y w₀, near k hk y hy, near j hj y' hy']⟩

end CriticalFK.P1479
#print axioms CriticalFK.P1479.pinned

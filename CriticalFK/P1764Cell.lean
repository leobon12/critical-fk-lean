import CriticalFK.P1764Window

/-! P1764: a point of a cell is near a child cell, in two placements at once (compare `P1484.survivor_hit`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1764
open S08 I01 P1153 P1374 ST1 P1484

variable {p : PrimaryData Unit} {H : Place p} {a : S12.Address} {v : S12.PrimaryNode}

/-- **Points of a cell are near one child of it**, in both placements. -/
theorem cell_hit (g : Base p ()) (nK : Flags p ()) (nH : Flags (moved p H) ()) (mK : SweepMesh p ())
    (mH : SweepMesh (moved p H) ()) (eK : EndMesh p ()) (eH : EndMesh (moved p H) ()) (hv : (p.limit ()).tree a = .inr v)
    {n : S12.Address} (hfo : P873.Follows p () n a) (hl : 0 < (life v).toReal)
    (hD : ∀ u τ : ℝ≥0, u < τ → (τ : ℝ) ≤ (life v).toReal → ∃ σ ∈ Ioo u τ, G (path v) σ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop)
    {z : ∀ N, FlagSphere (representative (p.finite (J N) ()).2.1.1.1).1.val}
    (hz : ∀ᶠ N in (V : Filter ℕ), ∃ d, finiteCaller (p.finite (J N) ()) a = some d ∧ z N ∈ d.disk.cell) :
    ∃ m, ∀ᶠ N in (V : Filter ℕ), Hit p H (P873.child a m) ε (J N) (z N) := by
  obtain ⟨hfin, t₁, ht0, ht1, hend⟩ := eK a ε hε v hv
  obtain ⟨-, t₂, ht0', ht2, hend'⟩ := eH a ε hε v hv
  replace ht1 : t₁ < (life v).toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht0.le hfin).1 ht1
  replace ht2 : t₂ < (life v).toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht0'.le hfin).1 ht2
  obtain ⟨σ, ⟨h1, h2⟩, h0⟩ := hD (max t₁.toNNReal t₂.toNNReal) (life v).toNNReal
    (max_lt (NNReal.coe_lt_coe.1 (by rwa [Real.coe_toNNReal _ ht0.le])) (NNReal.coe_lt_coe.1 (by rwa [Real.coe_toNNReal _ ht0'.le]))) le_rfl
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h1
  have h2' : (σ : ℝ) < (life v).toReal := NNReal.coe_lt_coe.2 h2
  have h3' : t₁ < σ := by have := NNReal.coe_lt_coe.2 h3; rwa [Real.coe_toNNReal _ ht0.le] at this
  have h4' : t₂ < σ := by have := NNReal.coe_lt_coe.2 h4; rwa [Real.coe_toNNReal _ ht0'.le] at this
  have htop : σ ≤ top v := by
    rw [top, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]; linarith
  obtain ⟨K, m, hK, hm⟩ := jump_kid g hv htop h0
  have hKe : End p () a v K σ := Or.inr ⟨h0, K, 0, zero_le_one, hK, Eventually.of_forall fun j => rfl⟩
  have h0e : End p () a v (fun _ => 0) 0 := Or.inl ⟨G_zero _, fun j => by simp⟩
  have hT := T_atTop g.scale
  have late : ∀ {t : ℝ}, t < σ → ∀ᶠ j in atTop, t * F05.peelingTime (p.scale j) ≤ K j := fun h => by
    filter_upwards [(at_tendsto g hv hK).eventually_const_lt h, hT.eventually_gt_atTop 0] with j h5 h6
    exact ((lt_div_iff₀ h6).1 h5).le
  have hor : ∀ᶠ N in (V : Filter ℕ), z N ∈ exploredCell (p.finite (J N) ()) a 0 (K (J N)) ∨
        Hit p H (P873.child a m) ε (J N) (z N) := by
    filter_upwards [hz, hJ.eventually hm, hJ.eventually (late h3'), hJ.eventually (late h4'), hJ.eventually hend,
      hJ.eventually hend', hJ.eventually hfo] with N ⟨d, hd, hq⟩ ⟨e, c, q1, q2, q3⟩ h5 h6 h7 h7' h8
    obtain ⟨y, hy, hyd⟩ : ∃ y, requestState (p.finite (J N) ()) a 0 = some y ∧ y.disk = d.disk := by
      simp [requestState, hd]
    obtain ⟨w, hw, hw1, -⟩ := child_sub h8 (Nat.zero_le _) hy q1
    rcases (state_cover h8 (Nat.zero_le _) hy hw).2 (hyd ▸ hq) with h9 | h9
    · exact Or.inl h9
    · obtain ⟨y', hy'⟩ := cell_nonempty e.child
      refine Or.inr ⟨_, q3, y', by rw [P505.detachedCaller_disk]; exact hy', ?_, ?_⟩
      · exact h7 _ w h5 hw _ (mem_image_of_mem _ h9) _ (mem_image_of_mem _ (hw1 hy'))
      · exact h7' _ w h6 hw _ (mem_image_of_mem _ h9) _ (mem_image_of_mem _ (hw1 hy'))
  rcases Ultrafilter.eventually_or.1 hor with h5 | h5
  · exact window_hit g nK nH mK mH hv h0e hKe htop
      (fun u τ h6 h7 => hD u τ h6 ((NNReal.coe_le_coe.2 h7).trans h2'.le)) hε hJ h5
  · exact ⟨_, h5⟩

end CriticalFK.P1764

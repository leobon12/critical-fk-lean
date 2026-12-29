import CriticalFK.P1848Germ

/-! P1848: kind 3, the active edge before a jump. A short run of steps before the jump is small, and the active edge touches it. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1848
open I01 P1153 P701 P1823 P1374

variable {Ω : Type} [MeasurableSpace Ω]

/-- **The active edge before a jump converges to the germ.** -/
theorem point_edge {x : RawSurfaceData Ω} {ω : Ω} (S : Sam x ω) (hL : LoopsFit x ω) {A : Parts x.primary ω} {a : S12.Address} {lo : ℝ}
    (hF : FollowsPoint x.primary ω A a lo) : ∃ w, germ (treeView x ω) a lo = {w} ∧ (∀ᶠ j in atTop, (A j).Nonempty) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ A j, dist (gaugePlacement .marks x ω j y) w < ε := by
  obtain ⟨v, I, τ, hv, rfl, hτ, h1, hI, hz⟩ := hF
  have H := S.fine
  have h0 : 0 < τ := by
    refine pos_iff_ne_zero.2 ?_
    rintro rfl
    exact h1 (G_zero _)
  obtain ⟨n, hn⟩ := P1640.name_exists (P1160.present_all H.good) H.requests a
  have hK := at_tendsto H.base hv hI
  have hT := T_atTop H.base.scale
  -- the active edge touches a run before the jump
  have touch : ∀ {σ : ℝ≥0} {K}, σ < τ → At x.primary ω a v K σ → ∀ᶠ j in atTop, K j < I j ∧ ∀ z, requestState (x.primary.finite j ω) a (I j) = some z →
      ∃ y ∈ activeEdgeTrace z, y ∈ exploredCell (x.primary.finite j ω) a (K j) (I j) := by
    intro σ K hσ hKσ
    filter_upwards [hn, lt_ev H.base tendsto_id (at_tendsto H.base hv hKσ) hK (NNReal.coe_lt_coe.2 hσ)] with j hj hlt
    refine ⟨hlt, fun z hz => P1376.touch_run hj hlt ?_⟩
    simpa only [mosaicState, requestState, hj] using hz
  have hne : ∀ᶠ j in atTop, (A j).Nonempty := by
    obtain ⟨σ, -, h2, h3⟩ := jump_before H hv h0 hτ.le (show (τ : ℝ) - 1 < τ by linarith)
    obtain ⟨K, m, hKσ, -⟩ := jump_kid H.base hv (le_top_of_life ((NNReal.coe_le_coe.2 h2.le).trans hτ.le)) h3
    filter_upwards [hz, touch h2 hKσ] with j ⟨z, z1, z2⟩ ⟨_, h4⟩
    obtain ⟨y, hy, -⟩ := h4 z z1
    exact ⟨y, z2 ▸ hy⟩
  obtain ⟨w, w1, w2⟩ := germ_point S hL hv h0 hτ.le hne (by
    intro ε hε
    obtain ⟨δ, hδ, hrun⟩ := run_small H.base hv H.sweep (half_pos hε) τ
    refine ⟨τ - δ, by linarith, fun σ h2 h3 h4 K hKσ => ?_⟩
    have h5 := touch h3 hKσ
    have hd : |(σ : ℝ) - τ| < δ := by
      have := NNReal.coe_lt_coe.2 h3
      rw [abs_lt]; constructor <;> linarith
    have hprev : Tendsto (fun j => ((I j - 1 : ℕ) : ℝ) / T x.primary j) atTop (𝓝 (τ : ℝ)) := by
      have h6 := hK.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hT)
      rw [sub_zero] at h6
      refine h6.congr' (h5.mono fun j hj => ?_)
      have h7 : 1 ≤ I j := by have := hj.1; omega
      change _ = ((I j - 1 : ℕ) : ℝ) / T x.primary j
      rw [Nat.cast_sub h7, Nat.cast_one, sub_div]
    have h6 := hrun σ hd atTop id (fun j => I j - 1) K I tendsto_id hprev (at_tendsto H.base hv hKσ) (fun _ => hI)
      (h5.mono fun j hj _ => Or.inl (by have := hj.1; simp only [id]; omega))
    filter_upwards [h5, h6, hz, H.flags (ε / 4) (by positivity)] with j ⟨h7, h8⟩ h9 ⟨z, z1, z2⟩ hfl e he y hy y' hy'
    obtain ⟨y₀, h10, h11⟩ := h8 z z1
    have e1 : min (I j - 1) (K j) = K j := by omega
    have e2 : max (I j - 1) (K j) + 1 = I j := by omega
    simp only [id, e1, e2] at h9
    rw [z2] at hy
    have d1 := P873.active_small (x.primary.placement ω j) (show 2 * (ε / 4) ≤ ε / 2 by linarith) hfl z _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ h10)
    have d2 := h9 _ (mem_image_of_mem _ h11) _ (mem_image_of_mem _ (show y' ∈ exploredCell (x.primary.finite j ω) a (K j) (I j) from
      ⟨K j, e, le_rfl, h7, he, Or.inl hy'⟩))
    linarith [dist_triangle (x.primary.placement ω j y) (x.primary.placement ω j y₀) (x.primary.placement ω j y')])
  exact ⟨w, w1, hne, w2⟩

end CriticalFK.P1848
#print axioms CriticalFK.P1848.point_edge

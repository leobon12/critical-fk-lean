import CriticalFK.P1376Kid
import CriticalFK.P873Small

/-! P1376: **the active edge before a fixed jump is pinned.** A short run of small steps ends at the
jump, it detaches a child with a small limit cell, and the active edge touches what it takes off. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1376
open S08 I01 P1153

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- A time before `τ`, near to it, after which no jump of size `η` occurs before `τ`. -/
theorem calm_before {K : ℝ≥0} (hfin : ∀ η : ℝ, 0 < η → {τ | τ ≤ K ∧ η ≤ |G (path v) τ|}.Finite)
    {τ : ℝ≥0} (hK : τ ≤ K) (hτ : G (path v) τ ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ u < τ, (τ : ℝ) - u < η ∧ ∀ σ ∈ Ioo u τ, |G (path v) σ| < η := by
  have h0 : 0 < τ := by
    refine pos_iff_ne_zero.2 ?_
    rintro rfl
    exact hτ (G_zero _)
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have h1 : ∀ᶠ u in 𝓝[<] τ, ∀ σ ∈ (hfin η hη).toFinset, σ < τ → σ < u := by
    refine (eventually_all_finset _).2 fun σ _ => ?_
    by_cases h : σ < τ
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with u hu _ using hu
    · exact Eventually.of_forall fun _ h' => absurd h' h
  have h2 : ∀ᶠ u : ℝ≥0 in 𝓝[<] τ, (τ : ℝ) - u < η := by
    have hc : Continuous fun u : ℝ≥0 => (τ : ℝ) - u := by fun_prop
    have h3 : Tendsto (fun u : ℝ≥0 => (τ : ℝ) - u) (𝓝[<] τ) (𝓝 0) := by
      simpa using (hc.tendsto τ).mono_left nhdsWithin_le_nhds
    exact h3.eventually_lt_const hη
  obtain ⟨u, h1, h2, h3⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  refine ⟨u, h3, h2, fun σ hσ => ?_⟩
  by_contra hn
  exact lt_asymm hσ.1 (h1 σ ((hfin η hη).mem_toFinset.2 ⟨hσ.2.le.trans hK, not_lt.1 hn⟩) hσ.2)

/-- **The active edge before a fixed jump converges to a point.** -/
theorem pin (g : Good p ω) (hv : (p.limit ω).tree a = .inr v) {n : S12.Address}
    (hf : P873.Follows p ω n a) {τ : ℝ≥0} (hK : τ ≤ upTo v) (hτ : G (path v) τ ≠ 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ (w : ST1.Sphere) (ε₁ : ℝ), 0 < ε₁ ∧ ∀ᶠ j in atTop, ∀ δ ≤ ε₁, ∀ R,
      Matched (p.finite j ω) a (p.scale j) (G (path v)) (upTo v) δ R → ∀ i z, R i τ →
        mosaicState (p.finite j ω) n i = some z →
        ∀ y ∈ activeEdgeTrace z, dist (p.placement ω j y) w < ε := by
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨s, hs, hsw⟩ := g.sweep a (ε / 4) hε4
  obtain ⟨u, hu, hu1, hu2⟩ := calm_before (Good.big v) hK hτ (show 0 < s / 2 by positivity)
  obtain ⟨σ, hσ, m, ⟨ε₂, he, hkid⟩, hsm⟩ := small_before g hv hu hK hτ hε4
  have hcell := g.near (P873.child a m) (ε / 4) hε4
  -- a point of the finite child near the limit cell
  have hpt : ∀ᶠ j in atTop, ∀ δ ≤ ε₂, ∀ R,
      Matched (p.finite j ω) a (p.scale j) (G (path v)) (upTo v) δ R → ∃ l e, R l σ ∧
        (requestTrace (p.finite j ω) a)[l]? = some e ∧ ∃ y ∈ e.child.cell,
          ∃ w ∈ (p.limit ω).cell (P873.child a m), dist (p.placement ω j y) w < ε / 4 := by
    filter_upwards [hkid, hcell] with j h1 h2 δ hδ R M
    obtain ⟨l, e, c, q1, q2, q3, q4, q5⟩ := h1 δ hδ R M
    obtain ⟨y, hy⟩ := cell_nonempty q5
    refine ⟨l, e, q1, q2, y, hy, h2 _ ?_⟩
    simp only [finitePrimaryCell, q4]
    rw [P505.detachedCaller_disk]
    exact mem_image_of_mem _ hy
  obtain ⟨w₀, hw₀⟩ : ((p.limit ω).cell (P873.child a m)).Nonempty := by
    obtain ⟨j, h1, R, M⟩ := (hpt.and
      (matched_ev g.scale hv (g.node a) (g.life a v hv) g.ring he)).exists
    obtain ⟨-, -, -, -, -, -, w, hw, -⟩ := h1 _ le_rfl R M
    exact ⟨w, hw⟩
  refine ⟨w₀, min ε₂ (s / 4), lt_min he (by positivity), ?_⟩
  filter_upwards [hpt, hsw, g.flags (ε / 8) (by positivity), hf, g.scale.eventually_gt_atTop 0,
    (T_atTop g.scale).eventually_gt_atTop 0] with j h1 h2 h3 h4 hP hT δ hδ R M i z hi hz y hy
  obtain ⟨l, e, q1, q2, y₁, hy₁, w, hw, q3⟩ := h1 δ (hδ.trans (min_le_left _ _)) R M
  have hδ' : δ ≤ s / 4 := hδ.trans (min_le_right _ _)
  have hli : l < i := (M.mono q1 hi).2 hσ.2
  -- the run from `l` to `i` is short and its steps are small
  have hrun : (i : ℝ) - l ≤ s * F05.peelingTime (p.scale j) := by
    have k1 := (abs_le.1 (M.near hi)).2
    have k2 := (abs_le.1 (M.near q1)).1
    have k3 : (u : ℝ) < σ := by exact_mod_cast hσ.1
    have k4 : (i : ℝ) / F05.peelingTime (p.scale j) - l / F05.peelingTime (p.scale j) ≤ s := by linarith
    rw [← sub_div, div_le_iff₀ hT] at k4
    exact k4
  have hstep : ∀ i' e', l ≤ i' → i' < i → (requestTrace (p.finite j ω) a)[i']? = some e' →
      (stepSize e'.step : ℝ) ≤ s * p.scale j := by
    intro i' e' k1 k2 k3
    obtain ⟨τ', hτ'⟩ := M.all i' (List.getElem?_eq_some_iff.mp k3).1
    have k4 : τ' < τ := (M.mono hτ' hi).1 k2
    have k5 : u < τ' := by
      rcases k1.eq_or_lt with rfl | k1
      · rw [M.left hτ' q1]; exact hσ.1
      · exact hσ.1.trans ((M.mono q1 hτ').1 k1)
    have k6 := (abs_le.1 (M.size hτ' k3)).2
    have k7 := hu2 τ' ⟨k5, k4⟩
    rw [← div_le_iff₀ hP]
    linarith
  have hS := h2 l i hrun hstep
  obtain ⟨y₂, hy₂, hy₃⟩ := touch_run h4 hli hz
  have d1 := P873.active_small (p.placement ω j) (show 2 * (ε / 8) ≤ ε / 4 by linarith) h3 z
    _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hy₂)
  have d2 := hS _ (mem_image_of_mem _ hy₃) _
    (mem_image_of_mem _ (show y₁ ∈ _ from ⟨l, e, le_rfl, hli, q2, Or.inl hy₁⟩))
  have d3 := hsm w hw w₀ hw₀
  have t1 := dist_triangle4 (p.placement ω j y) (p.placement ω j y₂) (p.placement ω j y₁) w
  have t2 := dist_triangle (p.placement ω j y) w w₀
  linarith

end CriticalFK.P1376
#print axioms CriticalFK.P1376.pin

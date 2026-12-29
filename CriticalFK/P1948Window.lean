import CriticalFK.P1948Sample
import CriticalFK.P1587Descend

/-! P1948: points of a window of an exploration are near a child which is detached inside the window; the steps of a fixed child. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1948
open S08 I01 P1153 P1374 P1484

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- **Points which a window takes off are near one child which is detached INSIDE the window** (`P1484.window_hit` with the upper bound). -/
theorem window_in (g : Base p ω) (net : Flags p ω) (hM : SweepMesh p ω) (hv : (p.limit ω).tree a = .inr v)
    {f h : ℕ → ℕ} {s t : ℝ≥0} (hf : End p ω a v f s) (hh : End p ω a v h t) (ht : t ≤ top v)
    (hD : ∀ u τ : ℝ≥0, u < τ → τ ≤ t → ∃ σ ∈ Ioo u τ, G (path v) σ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop) {z : ℕ → ST1.Sphere}
    (hz : ∀ᶠ N in (V : Filter ℕ), z N ∈ p.placement ω (J N) '' exploredCell (p.finite (J N) ω) a (f (J N)) (h (J N))) :
    ∃ A, ∀ᶠ N in (V : Filter ℕ), ∃ i e c, f (J N) ≤ i ∧ i < h (J N) ∧ (requestTrace (p.finite (J N) ω) a)[i]? = some e ∧
      finiteCaller (p.finite (J N) ω) a = some c ∧ finiteCaller (p.finite (J N) ω) A = some (detachedCaller (p.finite (J N) ω).2.1 c e) ∧
      ∃ y ∈ e.child.cell, dist (z N) (p.placement ω (J N) y) < ε := by
  have hstep : ∀ N, ∃ i, z N ∈ p.placement ω (J N) '' exploredCell (p.finite (J N) ω) a (f (J N)) (h (J N)) →
      f (J N) ≤ i ∧ i < h (J N) ∧ ∃ e, (requestTrace (p.finite (J N) ω) a)[i]? = some e ∧ ∃ y, p.placement ω (J N) y = z N ∧
        (y ∈ e.child.cell ∨ ∃ r, requestState (p.finite (J N) ω) a i = some r ∧ y ∈ exposedOperation (p.finite (J N) ω).2.1 r e) := by
    intro N
    by_cases hN : z N ∈ p.placement ω (J N) '' exploredCell (p.finite (J N) ω) a (f (J N)) (h (J N))
    · obtain ⟨y, ⟨i, e, h1, h2, h3, h4⟩, h5⟩ := hN
      exact ⟨i, fun _ => ⟨h1, h2, e, h3, y, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hN⟩
  choose i hi using hstep
  have hi' : ∀ᶠ N in (V : Filter ℕ), f (J N) ≤ i N ∧ i N < h (J N) ∧ ∃ e, (requestTrace (p.finite (J N) ω) a)[i N]? = some e ∧
      ∃ y, p.placement ω (J N) y = z N ∧ (y ∈ e.child.cell ∨ ∃ r, requestState (p.finite (J N) ω) a (i N) = some r ∧
        y ∈ exposedOperation (p.finite (J N) ω).2.1 r e) := hz.mono fun N h => hi N h
  have hin := hi'.mono fun N h => And.intro h.1 h.2.1
  have hT := T_atTop g.scale
  obtain ⟨θ', hθ1, hθ⟩ : ∃ θ ∈ Icc (0:ℝ) (t + 1), Tendsto (fun N => (i N : ℝ) / T p (J N)) V (𝓝 θ) := by
    refine isCompact_Icc.ultrafilter_le_nhds (V.map fun N => (i N : ℝ) / T p (J N)) (le_principal_iff.2 ?_)
    change ∀ᶠ N in (V : Filter ℕ), _ ∈ Icc (0:ℝ) (t + 1)
    filter_upwards [hin, hJ.eventually (hT.eventually_gt_atTop 0),
      hJ.eventually ((hh.tendsto g hv).eventually_lt_const (show (t:ℝ) < t + 1 by linarith))] with N h1 h2 h3
    exact ⟨by positivity, le_trans (by have := h1.2.le; gcongr) h3.le⟩
  lift θ' to ℝ≥0 using hθ1.1 with θ
  have hs' : s ≤ θ := by
    refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto ((hf.tendsto g hv).comp hJ) hθ ?_)
    filter_upwards [hin, hJ.eventually (hT.eventually_gt_atTop 0)] with N h1 h2
    have := h1.1
    simp only [Function.comp]; gcongr
  have ht' : θ ≤ t := by
    refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto hθ ((hh.tendsto g hv).comp hJ) ?_)
    filter_upwards [hin, hJ.eventually (hT.eventually_gt_atTop 0)] with N h1 h2
    have := h1.2.le
    simp only [Function.comp]; gcongr
  obtain ⟨I, n, hI, hn⟩ : ∃ (I : ℕ → ℕ) (n : ℕ), (G (path v) θ ≠ 0 → At p ω a v I θ) ∧ (G (path v) θ ≠ 0 →
      ∀ᶠ j in atTop, ∃ e c, (requestTrace (p.finite j ω) a)[I j]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
        finiteCaller (p.finite j ω) (P873.child a n) = some (detachedCaller (p.finite j ω).2.1 c e)) := by
    by_cases h0 : G (path v) θ = 0
    · exact ⟨fun _ => 0, 0, fun h => absurd h0 h, fun h => absurd h0 h⟩
    · obtain ⟨I, n, h1, h2⟩ := jump_kid g hv (ht'.trans ht) h0
      exact ⟨I, n, fun _ => h1, fun _ => h2⟩
  by_cases hA : ∀ᶠ N in (V : Filter ℕ), G (path v) θ ≠ 0 ∧ i N = I (J N)
  · -- the step is the jump itself
    have h0 : G (path v) θ ≠ 0 := hA.exists.choose_spec.1
    refine ⟨P873.child a n, ?_⟩
    filter_upwards [hi', hA, hJ.eventually (hn h0), hJ.eventually (kid_pos g hv (hI h0) h0),
      hJ.eventually (net (ε / 3) (by positivity))]
      with N ⟨hle, hlt, e, he, y, hy, hy'⟩ ⟨_, hiI⟩ ⟨e', c, q1, q2, q3⟩ hpos hfl
    have he0 := he
    rw [hiI] at he hy'
    cases he.symm.trans q1
    refine ⟨i N, e, c, hle, hlt, he0, q2, q3, ?_⟩
    rw [← hy]
    rcases hy' with hy' | ⟨r, hr, hy'⟩
    · exact ⟨y, hy', by rw [dist_self]; exact hε⟩
    · obtain ⟨h1, h2, h3⟩ := request_fair hr he
      obtain ⟨y1, h4, h5⟩ := exposed_near h2 h3 h1 (hpos e he) (f := p.placement ω (J N)) hfl hy'
      exact ⟨y1, h4, h5.trans_le (by linarith)⟩
  · -- a small run between the step and the child of a jump near to it
    have hne := Ultrafilter.eventually_not.2 hA
    obtain ⟨δ, hδ, hrun⟩ := run_small g hv hM hε θ
    obtain ⟨σ, hσ1, hσ2, hσ3, hσ0, hside⟩ : ∃ σ : ℝ≥0, s < σ ∧ σ < t ∧ |(σ : ℝ) - θ| < δ ∧ G (path v) σ ≠ 0 ∧
        ((σ < θ ∧ ∀ᶠ N in (V : Filter ℕ), G (path v) θ ≠ 0 → i N < I (J N)) ∨
          (θ < σ ∧ ∀ᶠ N in (V : Filter ℕ), G (path v) θ ≠ 0 → I (J N) < i N)) := by
      rcases room g hv hf hh hs' ht' hJ hin hI hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨σ, ⟨h3, h4⟩, h5⟩ := hD (max s (θ - δ.toNNReal)) θ (max_lt h1 (tsub_lt_self (pos_of_gt h1) (Real.toNNReal_pos.2 hδ))) ht'
        obtain ⟨h6, h7⟩ := max_lt_iff.1 h3
        refine ⟨σ, h6, h4.trans_le ht', ?_, h5, Or.inl ⟨h4, h2⟩⟩
        have h8 : θ < σ + δ.toNNReal := not_le.1 fun h => absurd h7 (not_lt.2 (le_tsub_of_add_le_right h))
        have h9 := NNReal.coe_lt_coe.2 h8
        rw [NNReal.coe_add, Real.coe_toNNReal _ hδ.le] at h9
        rw [abs_lt]
        exact ⟨by linarith, by linarith [NNReal.coe_lt_coe.2 h4]⟩
      · obtain ⟨σ, ⟨h3, h4⟩, h5⟩ := hD θ (min t (θ + δ.toNNReal)) (lt_min h1 (lt_add_of_pos_right _ (Real.toNNReal_pos.2 hδ))) (min_le_left _ _)
        obtain ⟨h6, h7⟩ := lt_min_iff.1 h4
        refine ⟨σ, hs'.trans_lt h3, h6, ?_, h5, Or.inr ⟨h3, h2⟩⟩
        have h8 := NNReal.coe_lt_coe.2 h7
        rw [NNReal.coe_add, Real.coe_toNNReal _ hδ.le] at h8
        rw [abs_lt]
        exact ⟨by linarith [NNReal.coe_lt_coe.2 h3], by linarith⟩
    obtain ⟨K, m, hK, hm⟩ := jump_kid g hv (hσ2.le.trans ht) hσ0
    have hKl := (at_tendsto g hv hK).comp hJ
    have hsmall := hrun σ hσ3 V J i (fun N => K (J N)) I hJ hθ hKl hI (by
      rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · filter_upwards [h2, lt_ev g hJ hKl hθ (NNReal.coe_lt_coe.2 h1)] with N h3 h4 h0
        exact Or.inl (max_lt (h3 h0) (h4.trans (h3 h0)))
      · filter_upwards [h2, lt_ev g hJ hθ hKl (NNReal.coe_lt_coe.2 h1)] with N h3 h4 h0
        exact Or.inr (lt_min (h3 h0) ((h3 h0).trans h4)))
    refine ⟨P873.child a m, ?_⟩
    filter_upwards [hsmall, hi', hJ.eventually hm,
      hJ.eventually (lt_ev g tendsto_id (hf.tendsto g hv) (at_tendsto g hv hK) (NNReal.coe_lt_coe.2 hσ1)),
      hJ.eventually (lt_ev g tendsto_id (at_tendsto g hv hK) (hh.tendsto g hv) (NNReal.coe_lt_coe.2 hσ2))]
      with N h1 ⟨_, _, e, he, y, hy, hy'⟩ ⟨e', c, q1, q2, q3⟩ h3 h3'
    obtain ⟨y', hy1⟩ := cell_nonempty e'.child
    refine ⟨K (J N), e', c, h3.le, h3', q1, q2, q3, y', hy1, ?_⟩
    rw [← hy]
    exact h1 _ (mem_image_of_mem _ ⟨i N, e, min_le_left _ _, by omega, he, hy'⟩) _
      (mem_image_of_mem _ ⟨K (J N), e', min_le_right _ _, by omega, q1, Or.inl hy1⟩)

/-- The step at which a fixed child is detached is a step at one jump, from some size on. -/
theorem kid_out (H : P1587.Fine p ω) (hv : (p.limit ω).tree a = .inr v) (n : ℕ) :
    ∃ (I : ℕ → ℕ) (τ : ℝ≥0), G (path v) τ ≠ 0 ∧ At p ω a v I τ ∧ ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) a = some d →
      ∀ l, Out (p.finite j ω).2.1 d n l ↔ l = I j := by
  obtain ⟨I, τ, h1, h2, h3⟩ := P1483.kid_step H.base H.full hv n
  refine ⟨I, τ, h1, h2, ?_⟩
  filter_upwards [h3, H.full (P873.child a n)] with j ⟨e, c, q1, q2, q3⟩ ⟨c', r1, r2⟩ d hd l
  cases q2.symm.trans hd
  cases q3.symm.trans r1
  have ht : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, q2]
  rw [ht] at q1
  have hk : (callerChildren (p.finite j ω).2.1 c)[n]? = some (detachedCaller (p.finite j ω).2.1 c e) := by
    have := q3
    rwa [P873.finiteCaller_child, q2] at this
  rw [P505.detachedCaller_disk] at r2
  constructor
  · rintro ⟨e', h4, h5⟩
    exact (P1153.step_unique q1 h4 r2 (Option.some.inj (hk.symm.trans h5))).symm
  · rintro rfl
    exact ⟨e, q1, hk⟩

/-- The beginning of a window. -/
theorem past_end (H : P1587.Fine p ω) (hv : (p.limit ω).tree a = .inr v) (i : Option ℕ) :
    ∃ (f : ℕ → ℕ) (s : ℝ≥0), End p ω a v f s ∧ (s : ℝ) < (life v).toReal ∧ ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) a = some d →
      ∀ l, Past (p.finite j ω).2.1 d i l ↔ f j ≤ l := by
  have hG := P1160.node_good H.good hv
  cases i with
  | none =>
    refine ⟨fun _ => 0, 0, Or.inl ⟨P966.G_zero _, fun j => by simp⟩, by rw [NNReal.coe_zero]; exact ENNReal.toReal_pos hG.life_pos.ne' hG.life_top,
      .of_forall fun j d _ l => ⟨fun _ => Nat.zero_le _, fun _ n hn => by cases hn⟩⟩
  | some n =>
    obtain ⟨I, τ, h1, h2, h3⟩ := kid_out H hv n
    refine ⟨fun j => I j + 1, τ, Or.inr ⟨h1, I, 1, le_rfl, h2, .of_forall fun j => rfl⟩, hG.last τ h1, h3.mono fun j hj d hd l => ?_⟩
    constructor
    · intro h
      obtain ⟨l₀, h4, h5⟩ := h n rfl
      have := (hj d hd l₀).1 h5
      change I j + 1 ≤ l
      omega
    · intro h m hm
      cases hm
      have h : I j + 1 ≤ l := h
      exact ⟨I j, by omega, (hj d hd _).2 rfl⟩

/-- The end of a window which ends at a child. -/
theorem ahead_end (H : P1587.Fine p ω) (hv : (p.limit ω).tree a = .inr v) (n : ℕ) :
    ∃ (h : ℕ → ℕ) (t : ℝ≥0), End p ω a v h t ∧ (t : ℝ) < (life v).toReal ∧ ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) a = some d →
      ∀ l, Ahead (p.finite j ω).2.1 d (some n) l ↔ l < h j := by
  have hG := P1160.node_good H.good hv
  obtain ⟨I, τ, h1, h2, h3⟩ := kid_out H hv n
  refine ⟨I, τ, Or.inr ⟨h1, I, 0, zero_le_one, h2, .of_forall fun j => rfl⟩, hG.last τ h1, h3.mono fun j hj d hd l => ?_⟩
  constructor
  · intro h
    obtain ⟨l₀, h4, h5⟩ := h n rfl
    have := (hj d hd l₀).1 h5
    omega
  · intro h m hm
    cases hm
    exact ⟨I j, h, (hj d hd _).2 rfl⟩

theorem life_top (v : S12.PrimaryNode) {t : ℝ≥0} (h : (t : ℝ) < (life v).toReal) : t ≤ top v := by
  rw [top, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]; linarith

end CriticalFK.P1948

import CriticalFK.P1484

/-! P2142: `P1484.window_hit` with an upper bound for the step of the child. The proof is the one of `P1484Run`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2142
open S08 I01 P1153 P1374 P1484

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- The point `z` is near the primary child `A` of `a`, which is detached at a step from `l` on and before `r`. -/
def HitIn (p : PrimaryData Ω) (ω : Ω) (a A : S12.Address) (l r : ℕ) (ε : ℝ) (j : ℕ) (z : ST1.Sphere) : Prop :=
  ∃ i e c, l ≤ i ∧ i < r ∧ (requestTrace (p.finite j ω) a)[i]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
    finiteCaller (p.finite j ω) A = some (detachedCaller (p.finite j ω).2.1 c e) ∧
    ∃ y ∈ e.child.cell, dist z (p.placement ω j y) < ε

/-- **Points which a window takes off are near one child of the window.** This is `P1484.window_hit` with the upper bound for the step. -/
theorem window_in (g : Base p ω) (net : Flags p ω) (hM : SweepMesh p ω) (hv : (p.limit ω).tree a = .inr v)
    {f h : ℕ → ℕ} {s t : ℝ≥0} (hf : End p ω a v f s) (hh : End p ω a v h t) (ht : t ≤ top v)
    (hD : ∀ u τ : ℝ≥0, u < τ → τ ≤ t → ∃ σ ∈ Ioo u τ, G (path v) σ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop) {z : ℕ → ST1.Sphere}
    (hz : ∀ᶠ N in (V : Filter ℕ), z N ∈ p.placement ω (J N) '' exploredCell (p.finite (J N) ω) a (f (J N)) (h (J N))) :
    ∃ n, ∀ᶠ N in (V : Filter ℕ), HitIn p ω a (P873.child a n) (f (J N)) (h (J N)) ε (J N) (z N) := by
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
    refine ⟨n, ?_⟩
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
    refine ⟨m, ?_⟩
    filter_upwards [hsmall, hi', hJ.eventually hm,
      hJ.eventually (lt_ev g tendsto_id (hf.tendsto g hv) (at_tendsto g hv hK) (NNReal.coe_lt_coe.2 hσ1)),
      hJ.eventually (lt_ev g tendsto_id (at_tendsto g hv hK) (hh.tendsto g hv) (NNReal.coe_lt_coe.2 hσ2))]
      with N h1 ⟨_, _, e, he, y, hy, hy'⟩ ⟨e', c, q1, q2, q3⟩ h3 h4
    obtain ⟨y', hy1⟩ := cell_nonempty e'.child
    refine ⟨K (J N), e', c, h3.le, h4, q1, q2, q3, y', hy1, ?_⟩
    rw [← hy]
    exact h1 _ (mem_image_of_mem _ ⟨i N, e, min_le_left _ _, by omega, he, hy'⟩) _
      (mem_image_of_mem _ ⟨K (J N), e', min_le_right _ _, by omega, q1, Or.inl hy1⟩)

theorem HitIn.hit {A : S12.Address} {l r : ℕ} {ε : ℝ} {j : ℕ} {z : ST1.Sphere} (h : HitIn p ω a A l r ε j z) : Hit p ω a A l ε j z := by
  obtain ⟨i, e, c, h1, -, h2⟩ := h
  exact ⟨i, e, c, h1, h2⟩

/-- **Points of a survivor are near one child which is detached later**: `P1484.survivor_hit` with the number of the child. -/
theorem survivor_in (g : Base p ω) (net : Flags p ω) (hM : SweepMesh p ω) (hE : EndMesh p ω)
    (hv : (p.limit ω).tree a = .inr v) {n : S12.Address} (hfo : P873.Follows p ω n a)
    (hD : ∀ u τ : ℝ≥0, u < τ → (τ : ℝ) ≤ (life v).toReal → ∃ σ ∈ Ioo u τ, G (path v) σ ≠ 0)
    {f : ℕ → ℕ} {s : ℝ≥0} (hf : End p ω a v f s) (hs : (s : ℝ) < (life v).toReal) {ε : ℝ} (hε : 0 < ε)
    {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop) {z : ℕ → ST1.Sphere}
    (hz : ∀ᶠ N in (V : Filter ℕ), ∃ y, requestState (p.finite (J N) ω) a (f (J N)) = some y ∧
      z N ∈ p.placement ω (J N) '' y.disk.cell) :
    ∃ n, ∀ᶠ N in (V : Filter ℕ), Hit p ω a (P873.child a n) (f (J N)) ε (J N) (z N) := by
  obtain ⟨hfin, t, ht0, ht, hend⟩ := hE a ε hε v hv
  have ht' : t < (life v).toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht0.le hfin).1 ht
  -- a jump after both times
  obtain ⟨σ, ⟨h1, h2⟩, h0⟩ := hD (max s t.toNNReal) (life v).toNNReal
    (max_lt (NNReal.coe_lt_coe.1 hs) (NNReal.coe_lt_coe.1 (by rwa [Real.coe_toNNReal _ ht0.le]))) le_rfl
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h1
  have h2' : (σ : ℝ) < (life v).toReal := NNReal.coe_lt_coe.2 h2
  have h4' : t < σ := by have := NNReal.coe_lt_coe.2 h4; rwa [Real.coe_toNNReal _ ht0.le] at this
  have htop : σ ≤ top v := by
    rw [top, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]; linarith
  obtain ⟨K, m, hK, hm⟩ := jump_kid g hv htop h0
  have hKe : End p ω a v K σ := Or.inr ⟨h0, K, 0, zero_le_one, hK, Eventually.of_forall fun j => rfl⟩
  have hT := T_atTop g.scale
  have hlt := lt_ev g tendsto_id (hf.tendsto g hv) (at_tendsto g hv hK) (NNReal.coe_lt_coe.2 h3)
  have hlate : ∀ᶠ j in atTop, t * F05.peelingTime (p.scale j) ≤ K j := by
    filter_upwards [(at_tendsto g hv hK).eventually_const_lt h4', hT.eventually_gt_atTop 0] with j h5 h6
    exact ((lt_div_iff₀ h6).1 h5).le
  -- before the jump, or in the late survivor
  have hor : ∀ᶠ N in (V : Filter ℕ),
      z N ∈ p.placement ω (J N) '' exploredCell (p.finite (J N) ω) a (f (J N)) (K (J N)) ∨
        Hit p ω a (P873.child a m) (f (J N)) ε (J N) (z N) := by
    filter_upwards [hz, hJ.eventually hm, hJ.eventually hlt, hJ.eventually hlate, hJ.eventually hend, hJ.eventually hfo]
      with N ⟨y, hy, q, hq, hqz⟩ ⟨e, c, q1, q2, q3⟩ h5 h6 h7 h8
    obtain ⟨w, hw, hw1, -⟩ := child_sub h8 (le_of_lt h5) hy q1
    rcases (state_cover h8 (le_of_lt h5) hy hw).2 hq with h9 | h9
    · exact Or.inl ⟨q, h9, hqz⟩
    · obtain ⟨y', hy'⟩ := cell_nonempty e.child
      refine Or.inr ⟨K (J N), e, c, le_of_lt h5, q1, q2, q3, y', hy', ?_⟩
      rw [← hqz]
      exact h7 _ w h6 hw _ (mem_image_of_mem _ h9) _ (mem_image_of_mem _ (hw1 hy'))
  rcases Ultrafilter.eventually_or.1 hor with h5 | h5
  · obtain ⟨n, hn⟩ := window_in g net hM hv hf hKe htop
      (fun u τ h6 h7 => hD u τ h6 ((NNReal.coe_le_coe.2 h7).trans h2'.le)) hε hJ h5
    exact ⟨n, hn.mono fun N hN => hN.hit⟩
  · exact ⟨_, h5⟩

end CriticalFK.P2142
#print axioms CriticalFK.P2142.survivor_in
#print axioms CriticalFK.P2142.window_in

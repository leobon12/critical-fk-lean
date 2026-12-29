import CriticalFK.P1764Near

/-! P1764: the window of steps, for two placements (compare `P1484.window_hit`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1764
open S08 I01 P1153 P1374 ST1 P1484

variable {p : PrimaryData Unit} {H : Place p} {a : S12.Address} {v : S12.PrimaryNode}

/-- **Points which a window takes off are near one child of the window**, in both placements. -/
theorem window_hit (g : Base p ()) (nK : Flags p ()) (nH : Flags (moved p H) ()) (mK : SweepMesh p ())
    (mH : SweepMesh (moved p H) ()) (hv : (p.limit ()).tree a = .inr v)
    {f h : ℕ → ℕ} {s t : ℝ≥0} (hf : End p () a v f s) (hh : End p () a v h t) (ht : t ≤ top v)
    (hD : ∀ u τ : ℝ≥0, u < τ → τ ≤ t → ∃ σ ∈ Ioo u τ, G (path v) σ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop)
    {z : ∀ N, FlagSphere (representative (p.finite (J N) ()).2.1.1.1).1.val}
    (hz : ∀ᶠ N in (V : Filter ℕ), z N ∈ exploredCell (p.finite (J N) ()) a (f (J N)) (h (J N))) :
    ∃ m, ∀ᶠ N in (V : Filter ℕ), Hit p H (P873.child a m) ε (J N) (z N) := by
  have g' : Base (moved p H) () := moved_base g
  have hstep : ∀ N, ∃ i, z N ∈ exploredCell (p.finite (J N) ()) a (f (J N)) (h (J N)) →
      f (J N) ≤ i ∧ i < h (J N) ∧ ∃ e, (requestTrace (p.finite (J N) ()) a)[i]? = some e ∧
        (z N ∈ e.child.cell ∨ ∃ r, requestState (p.finite (J N) ()) a i = some r ∧ z N ∈ exposedOperation (p.finite (J N) ()).2.1 r e) := by
    intro N
    by_cases hN : z N ∈ exploredCell (p.finite (J N) ()) a (f (J N)) (h (J N))
    · obtain ⟨i, e, h1, h2, h3, h4⟩ := hN
      exact ⟨i, fun _ => ⟨h1, h2, e, h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h hN⟩
  choose i hi using hstep
  have hi' : ∀ᶠ N in (V : Filter ℕ), f (J N) ≤ i N ∧ i N < h (J N) ∧ ∃ e, (requestTrace (p.finite (J N) ()) a)[i N]? = some e ∧
      (z N ∈ e.child.cell ∨ ∃ r, requestState (p.finite (J N) ()) a (i N) = some r ∧
        z N ∈ exposedOperation (p.finite (J N) ()).2.1 r e) := hz.mono fun N h => hi N h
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
  obtain ⟨I, n, hI, hn⟩ : ∃ (I : ℕ → ℕ) (n : ℕ), (G (path v) θ ≠ 0 → At p () a v I θ) ∧ (G (path v) θ ≠ 0 →
      ∀ᶠ j in atTop, ∃ e c, (requestTrace (p.finite j ()) a)[I j]? = some e ∧ finiteCaller (p.finite j ()) a = some c ∧
        finiteCaller (p.finite j ()) (P873.child a n) = some (detachedCaller (p.finite j ()).2.1 c e)) := by
    by_cases h0 : G (path v) θ = 0
    · exact ⟨fun _ => 0, 0, fun h => absurd h0 h, fun h => absurd h0 h⟩
    · obtain ⟨I, n, h1, h2⟩ := jump_kid g hv (ht'.trans ht) h0
      exact ⟨I, n, fun _ => h1, fun _ => h2⟩
  by_cases hA : ∀ᶠ N in (V : Filter ℕ), G (path v) θ ≠ 0 ∧ i N = I (J N)
  · -- the step is the jump itself
    have h0 : G (path v) θ ≠ 0 := hA.exists.choose_spec.1
    obtain ⟨δ, hδ, hex⟩ := exposed_both hε
    refine ⟨n, ?_⟩
    filter_upwards [hi', hA, hJ.eventually (hn h0), hJ.eventually (kid_pos g hv (hI h0) h0),
      hJ.eventually (nK δ hδ), hJ.eventually (nH δ hδ)]
      with N ⟨hle, _, e, he, hy'⟩ ⟨_, hiI⟩ ⟨e', c, q1, q2, q3⟩ hpos hfl hfl'
    rw [hiI] at he hy'
    cases he.symm.trans q1
    refine ⟨_, q3, ?_⟩
    rw [P505.detachedCaller_disk]
    rcases hy' with hy' | ⟨r, hr, hy'⟩
    · exact ⟨z N, hy', by rw [dist_self]; exact hε, by rw [dist_self]; exact hε⟩
    · obtain ⟨h1, h2, h3⟩ := request_fair hr he
      exact hex h2 h3 h1 (hpos e he) (K := p.placement () (J N)) (H := H (J N)) hfl hfl' hy'
  · -- a small run between the step and the child of a jump near to it
    have hne := Ultrafilter.eventually_not.2 hA
    obtain ⟨δ₁, hδ₁, hrun⟩ := run_small g hv mK hε θ
    obtain ⟨δ₂, hδ₂, hrun'⟩ := run_small g' hv mH hε θ
    obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ := ⟨_, lt_min hδ₁ hδ₂, min_le_left _ _, min_le_right _ _⟩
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
    have hav : ∀ᶠ N in (V : Filter ℕ), G (path v) θ ≠ 0 → max (i N) (K (J N)) < I (J N) ∨ I (J N) < min (i N) (K (J N)) := by
      rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · filter_upwards [h2, lt_ev g hJ hKl hθ (NNReal.coe_lt_coe.2 h1)] with N h3 h4 h0
        exact Or.inl (max_lt (h3 h0) (h4.trans (h3 h0)))
      · filter_upwards [h2, lt_ev g hJ hθ hKl (NNReal.coe_lt_coe.2 h1)] with N h3 h4 h0
        exact Or.inr (lt_min (h3 h0) ((h3 h0).trans h4))
    have hsmall := hrun σ (hσ3.trans_le hδ1) V J i (fun N => K (J N)) I hJ hθ hKl hI hav
    have hsmall' := hrun' σ (hσ3.trans_le hδ2) V J i (fun N => K (J N)) I hJ hθ hKl hI hav
    refine ⟨m, ?_⟩
    filter_upwards [hsmall, hsmall', hi', hJ.eventually hm] with N h1 h1' ⟨_, _, e, he, hy'⟩ ⟨e', c, q1, q2, q3⟩
    obtain ⟨y', hy1⟩ := cell_nonempty e'.child
    refine ⟨_, q3, y', by rw [P505.detachedCaller_disk]; exact hy1, ?_⟩
    have k1 : z N ∈ exploredCell (p.finite (J N) ()) a (min (i N) (K (J N))) (max (i N) (K (J N)) + 1) :=
      ⟨i N, e, min_le_left _ _, by omega, he, hy'⟩
    have k2 : y' ∈ exploredCell (p.finite (J N) ()) a (min (i N) (K (J N))) (max (i N) (K (J N)) + 1) :=
      ⟨K (J N), e', min_le_right _ _, by omega, q1, Or.inl hy1⟩
    exact ⟨h1 _ (mem_image_of_mem _ k1) _ (mem_image_of_mem _ k2), h1' _ (mem_image_of_mem _ k1) _ (mem_image_of_mem _ k2)⟩

end CriticalFK.P1764

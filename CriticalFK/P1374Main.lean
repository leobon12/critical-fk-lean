import CriticalFK.P1374Window
import CriticalFK.P1374Cells
import CriticalFK.P1374Cauchy

/-! P1374: the steps of a window take off sets which converge. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1374
open S08 I01 P1153

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- The cells of the primary callers converge to compact sets, and flags are small. -/
structure Net (p : PrimaryData Ω) (ω : Ω) : Prop where
  near : ∀ A, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z ∈ finitePrimaryCell p ω j A, ∃ w ∈ (p.limit ω).cell A, dist z w < ε
  dens : ∀ A, ∀ w ∈ (p.limit ω).cell A, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ z ∈ finitePrimaryCell p ω j A, dist z w < ε
  cpt : ∀ A, IsCompact ((p.limit ω).cell A)
  flags : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t q q', dist (p.placement ω j (ST1.flagInclusion _ t q))
    (p.placement ω j (ST1.flagInclusion _ t q')) < ε

/-- The step at a jump detaches a disk with a boundary. -/
theorem kid_pos (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {I τ} (hI : At p ω a v I τ) (h0 : G (path v) τ ≠ 0) :
    ∀ᶠ j in atTop, ∀ e, (requestTrace (p.finite j ω) a)[I j]? = some e → 0 < e.child.filling.1 := by
  have hκ := abs_pos.2 h0
  set κ := |G (path v) τ|
  filter_upwards [hI.size g hv (show 0 < κ / 4 by positivity), g.ring a (κ / 4) (by positivity), g.scale.eventually_gt_atTop 0,
    call_ev g hv] with j h1 h2 hP ⟨c, hc⟩ e he
  have ht : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, hc]
  have hm := List.mem_of_getElem? he
  have h3 := (child_size (δ := κ / 4 * p.scale j) (ht ▸ hm) (by positivity) (h2 e hm)).2
  have h4 := (abs_le.1 (h1 e he)).1
  have h5 : κ / 2 * p.scale j < stepSize e.step := by rw [← lt_div_iff₀ hP]; linarith
  have h8 : (0:ℝ) < e.child.filling.1 := by nlinarith [mul_pos hκ hP]
  exact_mod_cast h8

/-- The finite cell of the child is what the step detaches. -/
theorem kid_cell {j : ℕ} {A : S12.Address} {c e} (h : finiteCaller (p.finite j ω) A = some (detachedCaller (p.finite j ω).2.1 c e)) :
    finitePrimaryCell p ω j A = p.placement ω j '' e.child.cell := by
  unfold finitePrimaryCell
  rw [h]
  simp only [P505.detachedCaller_disk]

/-- **The sets which the steps of a window take off are Cauchy.** -/
theorem window_cauchy (g : Base p ω) (net : Net p ω) (hM : SweepMesh p ω) (hv : (p.limit ω).tree a = .inr v)
    {f h : ℕ → ℕ} {s t : ℝ≥0} (hf : End p ω a v f s) (hh : End p ω a v h t) (ht : t ≤ top v)
    (hD : ∀ u τ : ℝ≥0, u < τ → τ ≤ t → ∃ σ ∈ Ioo u τ, G (path v) σ ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      (∀ z ∈ p.placement ω j '' exploredCell (p.finite j ω) a (f j) (h j),
        ∃ w ∈ p.placement ω k '' exploredCell (p.finite k ω) a (f k) (h k), dist z w < ε) ∧
      (∀ w ∈ p.placement ω k '' exploredCell (p.finite k ω) a (f k) (h k),
        ∃ z ∈ p.placement ω j '' exploredCell (p.finite j ω) a (f j) (h j), dist z w < ε) := by
  refine cauchy_of (D := fun j => p.placement ω j '' exploredCell (p.finite j ω) a (f j) (h j)) ?_ ε hε
  intro ε hε V J hJ z hz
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
  -- the limit of the steps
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
  -- the step at the jump at this time, if there is one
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
    have hin2 := stays g hv hf hh h0 (hI h0) hs' ht' hJ ((hin.and hA).mono fun N h => by rw [← h.2.2]; exact h.1)
    set A := P873.child a n
    have hclose : ∀ δ : ℝ, 0 < δ → ∀ᶠ N in (V : Filter ℕ), ∃ w ∈ (p.limit ω).cell A, dist (z N) w < δ := by
      intro δ hδ
      filter_upwards [hi', hA, hJ.eventually (hn h0), hJ.eventually (kid_pos g hv (hI h0) h0),
        hJ.eventually (net.near A (δ / 2) (half_pos hδ)), hJ.eventually (net.flags (δ / 6) (by positivity))]
        with N ⟨_, _, e, he, y, hy, hy'⟩ ⟨_, hiI⟩ ⟨e', c, q1, q2, q3⟩ hpos hnear hfl
      rw [hiI] at he hy'
      cases he.symm.trans q1
      rw [kid_cell q3] at hnear
      obtain ⟨y1, hy1, hd⟩ : ∃ y1 ∈ e.child.cell, dist (p.placement ω (J N) y) (p.placement ω (J N) y1) < δ / 2 := by
        rcases hy' with hy' | ⟨r, hr, hy'⟩
        · exact ⟨y, hy', by rw [dist_self]; positivity⟩
        · obtain ⟨h1, h2, h3⟩ := request_fair hr he
          obtain ⟨y1, h4, h5⟩ := exposed_near h2 h3 h1 (hpos e he) (f := p.placement ω (J N)) hfl hy'
          exact ⟨y1, h4, h5.trans_le (by linarith)⟩
      obtain ⟨w, hw, hd'⟩ := hnear _ (mem_image_of_mem _ hy1)
      refine ⟨w, hw, ?_⟩
      rw [← hy]
      linarith [dist_triangle (p.placement ω (J N) y) (p.placement ω (J N) y1) w]
    obtain ⟨N₁, w0, hw0, -⟩ := (hclose 1 one_pos).exists
    have hch : ∀ N, ∃ w ∈ (p.limit ω).cell A, (∃ w ∈ (p.limit ω).cell A, dist (z N) w < ε / 2) → dist (z N) w < ε / 2 := by
      intro N
      by_cases h : ∃ w ∈ (p.limit ω).cell A, dist (z N) w < ε / 2
      · obtain ⟨w, h1, h2⟩ := h; exact ⟨w, h1, fun _ => h2⟩
      · exact ⟨w0, hw0, fun h' => absurd h' h⟩
    choose w hw hw' using hch
    obtain ⟨w1, hw1, hlim⟩ := (net.cpt A).ultrafilter_le_nhds (V.map w)
      (le_principal_iff.2 (show ∀ᶠ N in (V : Filter ℕ), w N ∈ (p.limit ω).cell A from Eventually.of_forall hw))
    refine ⟨w1, ?_, ?_⟩
    · have hlim' : Tendsto w V (𝓝 w1) := hlim
      filter_upwards [hclose (ε / 2) (half_pos hε), Metric.tendsto_nhds.1 hlim' _ (half_pos hε)] with N h1 h2
      linarith [dist_triangle (z N) (w N) w1, hw' N h1]
    · filter_upwards [net.dens A w1 hw1 ε hε, hn h0, hin2] with j ⟨z', h1, h2⟩ ⟨e, c, q1, q2, q3⟩ h3
      rw [kid_cell q3] at h1
      obtain ⟨y, hy, rfl⟩ := h1
      exact ⟨_, ⟨y, ⟨I j, e, h3.1, h3.2, q1, Or.inl hy⟩, rfl⟩, h2⟩
  · -- a small run between the step and the child of a jump near to it
    have hne := Ultrafilter.eventually_not.2 hA
    obtain ⟨δ, hδ, hrun⟩ := run_small g hv hM (half_pos hε) θ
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
    set A := P873.child a m
    obtain ⟨w0, hw0⟩ : ((p.limit ω).cell A).Nonempty := by
      obtain ⟨j, h1, e, c, q1, q2, q3⟩ := ((net.near A 1 one_pos).and hm).exists
      rw [kid_cell q3] at h1
      obtain ⟨y, hy⟩ := cell_nonempty e.child
      obtain ⟨w, hw, -⟩ := h1 _ (mem_image_of_mem _ hy)
      exact ⟨w, hw⟩
    refine ⟨w0, ?_, ?_⟩
    · filter_upwards [hsmall, hi', hJ.eventually hm, hJ.eventually (net.dens A w0 hw0 (ε / 2) (half_pos hε))]
        with N h1 ⟨_, _, e, he, y, hy, hy'⟩ ⟨e', c, q1, q2, q3⟩ ⟨z', h2, h3⟩
      rw [kid_cell q3] at h2
      obtain ⟨y', hy1, rfl⟩ := h2
      have h4 := h1 _ (mem_image_of_mem _ ⟨i N, e, min_le_left _ _, by omega, he, hy'⟩) _
        (mem_image_of_mem _ ⟨K (J N), e', min_le_right _ _, by omega, q1, Or.inl hy1⟩)
      rw [← hy]
      linarith [dist_triangle (p.placement ω (J N) y) (p.placement ω (J N) y') w0]
    · filter_upwards [net.dens A w0 hw0 ε hε, hm, lt_ev g tendsto_id (hf.tendsto g hv) (at_tendsto g hv hK) (NNReal.coe_lt_coe.2 hσ1),
        lt_ev g tendsto_id (at_tendsto g hv hK) (hh.tendsto g hv) (NNReal.coe_lt_coe.2 hσ2)] with j ⟨z', h1, h2⟩ ⟨e, c, q1, q2, q3⟩ h3 h4
      rw [kid_cell q3] at h1
      obtain ⟨y, hy, rfl⟩ := h1
      exact ⟨_, ⟨y, ⟨K j, e, h3.le, h4, q1, Or.inl hy⟩, rfl⟩, h2⟩

end CriticalFK.P1374
#print axioms CriticalFK.P1374.window_cauchy

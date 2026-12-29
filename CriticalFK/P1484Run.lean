import CriticalFK.P1374Main
import CriticalFK.P873Small
import CriticalFK.P1311Coords

/-! P1484: a survivor is what later steps take off together with the later survivor; and each point which the
steps of a window take off is near a child, with a fixed address, which is detached in this window. The second
part is `P1374.window_cauchy` without the convergence of cells, so it does not need `S48.FanMesh`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1484
open S08 I01 P1153 P1374

/-- What a step takes off and what it leaves cover the disk before it. -/
theorem step_cover {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)}
    {e : PeelEvent (ST1.representative x.1.1)} (hx : P872.Exact z.disk) (h : IsPeelEvent x z e) :
    z.disk.cell ⊆ (e.child.cell ∪ exposedOperation x z e) ∪ e.after.disk.cell := by
  have h1 := P872.event_cover hx h
  cases hs : e.step with
  | bridge s j =>
    rw [hs] at h1
    simpa only [exposedOperation, hs] using h1
  | face s runs =>
    rw [hs] at h1
    obtain ⟨h2, h3⟩ := h1
    simp only [exposedOperation, hs, h2]
    refine h3.trans (union_subset_union_left _ (union_subset_union_right _ subset_union_left))

/-- **Survivors decrease, and the steps between two of them cover the difference.** -/
theorem state_cover {x : PalmSample} {n a : S12.Address} (hs : mosaicCaller x n = finiteCaller x a) {l i : ℕ}
    (hli : l ≤ i) {y} (hy : requestState x a l = some y) : ∀ {w}, requestState x a i = some w →
      w.disk.cell ⊆ y.disk.cell ∧ y.disk.cell ⊆ exploredCell x a l i ∪ w.disk.cell := by
  induction i, hli using Nat.le_induction with
  | base => intro w hw; cases hy.symm.trans hw; exact ⟨subset_rfl, subset_union_right⟩
  | succ i hi ih =>
    intro w hw
    rw [← P873.state_same hs] at hw
    obtain ⟨c, hc⟩ := P1311.state_caller (by rw [hw]; rfl)
    have hw' := hw
    rw [P874.requestState_eq hc] at hw'
    simp only [P874.stateAt, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hw'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hw'
    obtain ⟨z, hz, hv, hx, -, -⟩ := P872.step_data hc he
    rw [P873.state_same hs] at hz
    rw [P1374.trace_same hs] at he
    obtain ⟨h1, h2⟩ := ih hz
    refine ⟨(event_cells hx hv).2.trans h1, fun q hq => ?_⟩
    rcases h2 hq with ⟨i', e', h3, h4, h5⟩ | h3
    · exact Or.inl ⟨i', e', h3, h4.trans (Nat.lt_succ_self _), h5⟩
    · rcases step_cover hx hv h3 with (h4 | h4) | h4
      · exact Or.inl ⟨i, e, hi, Nat.lt_succ_self _, he, Or.inl h4⟩
      · exact Or.inl ⟨i, e, hi, Nat.lt_succ_self _, he, Or.inr ⟨z, hz, h4⟩⟩
      · exact Or.inr h4

/-- A child which is detached later lies in the survivor. -/
theorem child_sub {x : PalmSample} {n a : S12.Address} (hs : mosaicCaller x n = finiteCaller x a) {l i : ℕ}
    (hli : l ≤ i) {y e} (hy : requestState x a l = some y) (he : (requestTrace x a)[i]? = some e) :
    ∃ z, requestState x a i = some z ∧ e.child.cell ⊆ z.disk.cell ∧ z.disk.cell ⊆ y.disk.cell := by
  rw [← P1374.trace_same hs] at he
  have hc : ∃ c, mosaicCaller x n = some c := by
    cases h : mosaicCaller x n with
    | none => simp [mosaicTrace, h] at he
    | some c => exact ⟨c, rfl⟩
  obtain ⟨c, hc⟩ := hc
  obtain ⟨z, hz, hv, hx, -, -⟩ := P872.step_data hc he
  rw [P873.state_same hs] at hz
  exact ⟨z, hz, (event_cells hx hv).1, (state_cover hs hli hy hz).1⟩

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- The point `z` is near the primary child `A` of `a`, which is detached at a step from `l` on. -/
def Hit (p : PrimaryData Ω) (ω : Ω) (a A : S12.Address) (l : ℕ) (ε : ℝ) (j : ℕ) (z : ST1.Sphere) : Prop :=
  ∃ i e c, l ≤ i ∧ (requestTrace (p.finite j ω) a)[i]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
    finiteCaller (p.finite j ω) A = some (detachedCaller (p.finite j ω).2.1 c e) ∧
    ∃ y ∈ e.child.cell, dist z (p.placement ω j y) < ε

/-- The flags are small in the common placement. -/
def Flags (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t q q', dist (p.placement ω j (ST1.flagInclusion _ t q))
    (p.placement ω j (ST1.flagInclusion _ t q')) < ε

/-- **Points which a window takes off are near one child of the window.** -/
theorem window_hit (g : Base p ω) (net : Flags p ω) (hM : SweepMesh p ω) (hv : (p.limit ω).tree a = .inr v)
    {f h : ℕ → ℕ} {s t : ℝ≥0} (hf : End p ω a v f s) (hh : End p ω a v h t) (ht : t ≤ top v)
    (hD : ∀ u τ : ℝ≥0, u < τ → τ ≤ t → ∃ σ ∈ Ioo u τ, G (path v) σ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop) {z : ℕ → ST1.Sphere}
    (hz : ∀ᶠ N in (V : Filter ℕ), z N ∈ p.placement ω (J N) '' exploredCell (p.finite (J N) ω) a (f (J N)) (h (J N))) :
    ∃ A, ∀ᶠ N in (V : Filter ℕ), Hit p ω a A (f (J N)) ε (J N) (z N) := by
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
      with N ⟨hle, _, e, he, y, hy, hy'⟩ ⟨_, hiI⟩ ⟨e', c, q1, q2, q3⟩ hpos hfl
    have he0 := he
    rw [hiI] at he hy'
    cases he.symm.trans q1
    refine ⟨i N, e, c, hle, he0, q2, q3, ?_⟩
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
      hJ.eventually (lt_ev g tendsto_id (hf.tendsto g hv) (at_tendsto g hv hK) (NNReal.coe_lt_coe.2 hσ1))]
      with N h1 ⟨_, _, e, he, y, hy, hy'⟩ ⟨e', c, q1, q2, q3⟩ h3
    obtain ⟨y', hy1⟩ := cell_nonempty e'.child
    refine ⟨K (J N), e', c, h3.le, q1, q2, q3, y', hy1, ?_⟩
    rw [← hy]
    exact h1 _ (mem_image_of_mem _ ⟨i N, e, min_le_left _ _, by omega, he, hy'⟩) _
      (mem_image_of_mem _ ⟨K (J N), e', min_le_right _ _, by omega, q1, Or.inl hy1⟩)

end CriticalFK.P1484
#print axioms CriticalFK.P1484.window_hit
#print axioms CriticalFK.P1484.state_cover

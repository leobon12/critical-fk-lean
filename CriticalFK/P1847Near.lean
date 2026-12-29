import CriticalFK.P1823Plan
import CriticalFK.P1484
import CriticalFK.P1693Sweep

/-! P1847: points which the steps between two stops take off, and points of the disk which is left at a stop, are near one child which
is cut off at a jump strictly inside. As `P1484.window_hit` and `P1484.survivor_hit`, with `P1823.Stop` for the ends (a neutral end is any
sequence with this limit) and with the time of the jump in the conclusion. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1847
open S08 I01 P1153 P1374 P1484 P1823

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- The child number m of a is cut off at the jump time σ, by the step I j. -/
def Kid (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (σ : ℝ≥0) (I : ℕ → ℕ) (m : ℕ) : Prop :=
  At p ω a v I σ ∧ ∀ᶠ j in atTop, ∃ e c, (requestTrace (p.finite j ω) a)[I j]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
    finiteCaller (p.finite j ω) (P873.child a m) = some (detachedCaller (p.finite j ω).2.1 c e)

/-- The points z N are near the finite cells of one child which is cut off at a time with property Q. -/
def NearKid (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (Q : ℝ≥0 → Prop) (ε : ℝ) (V : Ultrafilter ℕ)
    (J : ℕ → ℕ) (z : ℕ → ST1.Sphere) : Prop :=
  ∃ σ : ℝ≥0, Q σ ∧ G (path v) σ ≠ 0 ∧ ∃ I m, Kid p ω a v σ I m ∧
    ∀ᶠ N in (V : Filter ℕ), ∃ w ∈ finitePrimaryCell p ω (J N) (P873.child a m), dist (z N) w < ε

theorem window_near (g : Base p ω) (net : Flags p ω) (hM : SweepMesh p ω) (hv : (p.limit ω).tree a = .inr v)
    {f h : ℕ → ℕ} {s t : ℝ≥0} (hf : Stop p ω a v 1 f s) (hh : Stop p ω a v 0 h t) (hst : s < t) (ht : t ≤ top v)
    (hD : ∀ u τ : ℝ≥0, u < τ → τ ≤ t → ∃ σ ∈ Ioo u τ, G (path v) σ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop) {z : ℕ → ST1.Sphere}
    (hz : ∀ᶠ N in (V : Filter ℕ), z N ∈ p.placement ω (J N) '' exploredCell (p.finite (J N) ω) a (f (J N)) (h (J N))) :
    NearKid p ω a v (fun σ => s < σ ∧ σ < t) ε V J z := by
  have hft : Tendsto (fun j => (f j : ℝ) / T p j) atTop (𝓝 (s : ℝ)) := hf.1
  have hht : Tendsto (fun j => (h j : ℝ) / T p j) atTop (𝓝 (t : ℝ)) := hh.1
  have hstep : ∀ N, ∃ i, z N ∈ p.placement ω (J N) '' exploredCell (p.finite (J N) ω) a (f (J N)) (h (J N)) →
      f (J N) ≤ i ∧ i < h (J N) ∧ ∃ e, (requestTrace (p.finite (J N) ω) a)[i]? = some e ∧ ∃ y, p.placement ω (J N) y = z N ∧
        (y ∈ e.child.cell ∨ ∃ r, requestState (p.finite (J N) ω) a i = some r ∧ y ∈ exposedOperation (p.finite (J N) ω).2.1 r e) := by
    intro N
    by_cases hN : z N ∈ p.placement ω (J N) '' exploredCell (p.finite (J N) ω) a (f (J N)) (h (J N))
    · obtain ⟨y, ⟨i, e, h1, h2, h3, h4⟩, h5⟩ := hN
      exact ⟨i, fun _ => ⟨h1, h2, e, h3, y, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hN⟩
  choose i hi using hstep
  have hi' := hz.mono fun N h => hi N h
  have hin := hi'.mono fun N h => And.intro h.1 h.2.1
  have hT := T_atTop g.scale
  obtain ⟨θ', hθ1, hθ⟩ : ∃ θ ∈ Icc (0:ℝ) (t + 1), Tendsto (fun N => (i N : ℝ) / T p (J N)) V (𝓝 θ) := by
    refine isCompact_Icc.ultrafilter_le_nhds (V.map fun N => (i N : ℝ) / T p (J N)) (le_principal_iff.2 ?_)
    change ∀ᶠ N in (V : Filter ℕ), _ ∈ Icc (0:ℝ) (t + 1)
    filter_upwards [hin, hJ.eventually (hT.eventually_gt_atTop 0),
      hJ.eventually (hht.eventually_lt_const (show (t:ℝ) < t + 1 by linarith))] with N h1 h2 h3
    exact ⟨by positivity, le_trans (by have := h1.2.le; gcongr) h3.le⟩
  lift θ' to ℝ≥0 using hθ1.1 with θ
  have hs' : s ≤ θ := by
    refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto (hft.comp hJ) hθ ?_)
    filter_upwards [hin, hJ.eventually (hT.eventually_gt_atTop 0)] with N h1 h2
    have := h1.1
    simp only [Function.comp]; gcongr
  have ht' : θ ≤ t := by
    refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto hθ (hht.comp hJ) ?_)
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
  -- the step at a jump at an end lies outside
  have hleft : G (path v) θ ≠ 0 → (∀ᶠ N in (V : Filter ℕ), i N ≤ I (J N)) → s < θ := by
    intro h0 h1
    refine hs'.lt_of_ne ?_
    rintro rfl
    obtain ⟨I', h2, h3⟩ := hf.2 h0
    obtain ⟨N, h4, h5, h6, h7⟩ := (h1.and (hin.and (hJ.eventually (h3.and (h2.same g hv (hI h0)))))).exists
    omega
  have hright : G (path v) θ ≠ 0 → (∀ᶠ N in (V : Filter ℕ), I (J N) ≤ i N) → θ < t := by
    intro h0 h1
    refine ht'.lt_of_ne ?_
    rintro rfl
    obtain ⟨I', h2, h3⟩ := hh.2 h0
    obtain ⟨N, h4, h5, h6, h7⟩ := (h1.and (hin.and (hJ.eventually (h3.and (h2.same g hv (hI h0)))))).exists
    omega
  by_cases hA : ∀ᶠ N in (V : Filter ℕ), G (path v) θ ≠ 0 ∧ i N = I (J N)
  · -- the step is the jump itself
    have h0 : G (path v) θ ≠ 0 := hA.exists.choose_spec.1
    refine ⟨θ, ⟨hleft h0 (hA.mono fun N h => h.2.le), hright h0 (hA.mono fun N h => h.2.ge)⟩, h0, I, n, ⟨hI h0, hn h0⟩, ?_⟩
    filter_upwards [hi', hA, hJ.eventually (hn h0), hJ.eventually (kid_pos g hv (hI h0) h0),
      hJ.eventually (net (ε / 3) (by positivity))]
      with N ⟨hle, _, e, he, y, hy, hy'⟩ ⟨_, hiI⟩ ⟨e', c, q1, q2, q3⟩ hpos hfl
    rw [hiI] at he hy'
    cases he.symm.trans q1
    rw [kid_cell q3, ← hy]
    rcases hy' with hy' | ⟨r, hr, hy'⟩
    · exact ⟨_, mem_image_of_mem _ hy', by rw [dist_self]; exact hε⟩
    · obtain ⟨h1, h2, h3⟩ := request_fair hr he
      obtain ⟨y1, h4, h5⟩ := exposed_near h2 h3 h1 (hpos e he) (f := p.placement ω (J N)) hfl hy'
      exact ⟨_, mem_image_of_mem _ h4, h5.trans_le (by linarith)⟩
  · -- a small run between the step and the child of a jump near to it
    have hne := Ultrafilter.eventually_not.2 hA
    have hroom : (s < θ ∧ ∀ᶠ N in (V : Filter ℕ), G (path v) θ ≠ 0 → i N < I (J N)) ∨
        (θ < t ∧ ∀ᶠ N in (V : Filter ℕ), G (path v) θ ≠ 0 → I (J N) < i N) := by
      by_cases h0 : G (path v) θ = 0
      · rcases hs'.lt_or_eq with h1 | rfl
        · exact Or.inl ⟨h1, Eventually.of_forall fun N h => absurd h0 h⟩
        · exact Or.inr ⟨hst, Eventually.of_forall fun N h => absurd h0 h⟩
      · have h1 : ∀ᶠ N in (V : Filter ℕ), i N < I (J N) ∨ I (J N) < i N :=
          hne.mono fun N h => lt_or_gt_of_ne fun h' => h ⟨h0, h'⟩
        rcases Ultrafilter.eventually_or.1 h1 with h1 | h1
        · exact Or.inl ⟨hleft h0 (h1.mono fun N h => h.le), h1.mono fun N h _ => h⟩
        · exact Or.inr ⟨hright h0 (h1.mono fun N h => h.le), h1.mono fun N h _ => h⟩
    obtain ⟨δ, hδ, hrun⟩ := run_small g hv hM hε θ
    obtain ⟨σ, hσ1, hσ2, hσ3, hσ0, hside⟩ : ∃ σ : ℝ≥0, s < σ ∧ σ < t ∧ |(σ : ℝ) - θ| < δ ∧ G (path v) σ ≠ 0 ∧
        ((σ < θ ∧ ∀ᶠ N in (V : Filter ℕ), G (path v) θ ≠ 0 → i N < I (J N)) ∨
          (θ < σ ∧ ∀ᶠ N in (V : Filter ℕ), G (path v) θ ≠ 0 → I (J N) < i N)) := by
      rcases hroom with ⟨h1, h2⟩ | ⟨h1, h2⟩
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
    refine ⟨σ, ⟨hσ1, hσ2⟩, hσ0, K, m, ⟨hK, hm⟩, ?_⟩
    filter_upwards [hsmall, hi', hJ.eventually hm] with N h1 ⟨_, _, e, he, y, hy, hy'⟩ ⟨e', c, q1, q2, q3⟩
    obtain ⟨y', hy1⟩ := cell_nonempty e'.child
    rw [kid_cell q3, ← hy]
    exact ⟨_, mem_image_of_mem _ hy1, h1 _ (mem_image_of_mem _ ⟨i N, e, min_le_left _ _, by omega, he, hy'⟩) _
      (mem_image_of_mem _ ⟨K (J N), e', min_le_right _ _, by omega, q1, Or.inl hy1⟩)⟩

theorem survivor_near (g : Base p ω) (net : Flags p ω) (hM : SweepMesh p ω) (hE : EndMesh p ω)
    (hv : (p.limit ω).tree a = .inr v) {n : S12.Address} (hfo : P873.Follows p ω n a)
    (hD : ∀ u τ : ℝ≥0, u < τ → (τ : ℝ) ≤ (life v).toReal → ∃ σ ∈ Ioo u τ, G (path v) σ ≠ 0)
    {f : ℕ → ℕ} {s : ℝ≥0} (hf : Stop p ω a v 1 f s) (hs : (s : ℝ) < (life v).toReal) {ε : ℝ} (hε : 0 < ε)
    {V : Ultrafilter ℕ} {J : ℕ → ℕ} (hJ : Tendsto J V atTop) {z : ℕ → ST1.Sphere}
    (hz : ∀ᶠ N in (V : Filter ℕ), ∃ y, requestState (p.finite (J N) ω) a (f (J N)) = some y ∧
      z N ∈ p.placement ω (J N) '' y.disk.cell) :
    NearKid p ω a v (fun σ => s < σ) ε V J z := by
  have hft : Tendsto (fun j => (f j : ℝ) / T p j) atTop (𝓝 (s : ℝ)) := hf.1
  obtain ⟨hfin, t, ht0, ht, hend⟩ := hE a ε hε v hv
  have ht' : t < (life v).toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht0.le hfin).1 ht
  obtain ⟨σ, ⟨h1, h2⟩, h0⟩ := hD (max s t.toNNReal) (life v).toNNReal
    (max_lt (NNReal.coe_lt_coe.1 hs) (NNReal.coe_lt_coe.1 (by rwa [Real.coe_toNNReal _ ht0.le]))) le_rfl
  obtain ⟨h3, h4⟩ := max_lt_iff.1 h1
  have h2' : (σ : ℝ) < (life v).toReal := NNReal.coe_lt_coe.2 h2
  have h4' : t < σ := by have := NNReal.coe_lt_coe.2 h4; rwa [Real.coe_toNNReal _ ht0.le] at this
  have htop : σ ≤ top v := by
    rw [top, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]; linarith
  obtain ⟨K, m, hK, hm⟩ := jump_kid g hv htop h0
  have hKe : Stop p ω a v 0 K σ := ⟨at_tendsto g hv hK, fun _ => ⟨K, hK, Eventually.of_forall fun j => rfl⟩⟩
  have hT := T_atTop g.scale
  have hlt := lt_ev g tendsto_id hft (at_tendsto g hv hK) (NNReal.coe_lt_coe.2 h3)
  have hlate : ∀ᶠ j in atTop, t * F05.peelingTime (p.scale j) ≤ K j := by
    filter_upwards [(at_tendsto g hv hK).eventually_const_lt h4', hT.eventually_gt_atTop 0] with j h5 h6
    exact ((lt_div_iff₀ h6).1 h5).le
  have hor : ∀ᶠ N in (V : Filter ℕ),
      z N ∈ p.placement ω (J N) '' exploredCell (p.finite (J N) ω) a (f (J N)) (K (J N)) ∨
        ∃ w ∈ finitePrimaryCell p ω (J N) (P873.child a m), dist (z N) w < ε := by
    filter_upwards [hz, hJ.eventually hm, hJ.eventually hlt, hJ.eventually hlate, hJ.eventually hend, hJ.eventually hfo]
      with N ⟨y, hy, q, hq, hqz⟩ ⟨e, c, q1, q2, q3⟩ h5 h6 h7 h8
    obtain ⟨w, hw, hw1, -⟩ := child_sub h8 (le_of_lt h5) hy q1
    rcases (state_cover h8 (le_of_lt h5) hy hw).2 hq with h9 | h9
    · exact Or.inl ⟨q, h9, hqz⟩
    · obtain ⟨y', hy'⟩ := cell_nonempty e.child
      refine Or.inr ⟨_, by rw [kid_cell q3]; exact mem_image_of_mem _ hy', ?_⟩
      rw [← hqz]
      exact h7 _ w h6 hw _ (mem_image_of_mem _ h9) _ (mem_image_of_mem _ (hw1 hy'))
  rcases Ultrafilter.eventually_or.1 hor with h5 | h5
  · obtain ⟨σ', h6, h7⟩ := window_near g net hM hv hf hKe h3 htop
      (fun u τ h6 h7 => hD u τ h6 ((NNReal.coe_le_coe.2 h7).trans h2'.le)) hε hJ h5
    exact ⟨σ', h6.1, h7⟩
  · exact ⟨σ, h3, h0, K, m, ⟨hK, hm⟩, h5⟩

/-- The child cut off at a jump has the perimeter of the jump. -/
theorem kid_size (g : Base p ω) (hT : P1159.TreeGood (p.limit ω).tree) (hv : (p.limit ω).tree a = .inr v) {σ : ℝ≥0} {I : ℕ → ℕ} {m : ℕ}
    (hk : Kid p ω a v σ I m) : P594.perimOf ((p.limit ω).tree (P873.child a m)) = |G (path v) σ| := by
  have hS : P1159.Seq p.scale (fun j => p.finite j ω) (p.limit ω).tree := ⟨g.scale, g.node, fun a ε hε => g.ring a ε hε⟩
  refine tendsto_nhds_unique (P1693.per_ev hT hS (p.placement ω) _) ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hk.2, hk.1.size g hv (show 0 < ε / 3 by positivity), P1693.child_near hS a (show 0 < ε / 3 by positivity)]
    with j ⟨e, d, q1, q2, q3⟩ h4 h5
  have h6 := h4 e q1
  have h7 := h5 _ e q1
  have h8 : P1693.osz (finiteCaller (p.finite j ω) (P873.child a m)) = e.child.filling.1 :=
    (congrArg P1693.osz q3).trans (P1693.osz_kid _ d e)
  rw [Real.dist_eq, h8, abs_lt]
  rw [abs_le] at h6 h7
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]

end CriticalFK.P1847
#print axioms CriticalFK.P1847.survivor_near
#print axioms CriticalFK.P1847.kid_size

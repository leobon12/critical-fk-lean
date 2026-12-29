import CriticalFK.P1691Free

/-! P1691: the bounds between exact size and free pair pass to the limit trees. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1691
open I01 S48 P659 P1159 P1160

variable {Ω : Type} [MeasurableSpace Ω] {n : ℕ → ℕ} {p : PrimaryData Ω}

theorem exact_scale (hp : IsUnitPrimaryExtraction n p) : Tendsto p.scale atTop atTop := by
  have hB : Tendsto (fun n : ℕ => unitScale n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) (P70.B_tendsto.comp (tendsto_add_atTop_nat 1))
  rw [hp.2.1]; exact hB.comp hp.1

theorem exact_runs (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (hp : IsUnitPrimaryExtraction n p) : ∀ᵐ ω ∂p.law, Runs p ω := by
  have hs := exact_scale hp
  have hg := exact_has fanHas_nice nice_null k1 k2 hp
  obtain ⟨hn, hscale, hf, hD, -, -, -, -, hlab, -⟩ := hp
  have hw : ∀ᵐ ω ∂p.law, ∀ j, palmWeight (p.scale j) (p.finite j ω) ≠ 0 := ae_all_iff.2 fun j => by
    have := exact_weight (n j) (p.scale j)
    rw [← (hf j).2] at this
    exact ae_of_ae_map (hf j).1.aemeasurable this
  filter_upwards [hw, hlab, hg] with ω h1 h2 h3
  exact ⟨hs, h1, fun a => (h2 a).2.2.2, treeGood_of h3⟩

theorem side_meas {Y : Type} [MeasurableSpace Y] {y : PrimaryData Y} (h : Measurable fun ω => (y.limit ω).tree) (s : Bool) :
    Measurable fun ω => side (y.limit ω).tree s := (side_measurable s).comp h

theorem win {x : ℝ} (hx : 0 < x) : ∃ m : ℕ, ((m : ℝ) + 2)⁻¹ < x ∧ x < (m : ℝ) + 2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max x x⁻¹)
  refine ⟨m, inv_lt_of_inv_lt₀ hx ?_, ?_⟩
  · linarith [le_max_right x x⁻¹]
  · linarith [le_max_left x x⁻¹]

theorem root_pos {ω : Ω} (h : Runs p ω) : 0 < (p.limit ω).perimeter [] := by
  obtain ⟨v0, hv0, -, hr, -⟩ := h.good.node []
  simp only [PrimaryLimit.perimeter, PrimaryLimit.node, hv0]; exact hr

/-- Each side of a tree of the maps with n edges is fine. -/
theorem exact_side (hQ : PairBoth) (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (hp : IsUnitPrimaryExtraction n p) (s : Bool) :
    ∀ᵐ ω ∂p.law, SideFine (side (p.limit ω).tree s) := by
  have hr := exact_runs k1 k2 hp
  have hP := exact_scale hp
  obtain ⟨hn, hscale, hf, hD, -⟩ := hp
  have hP0 : ∀ j, 0 < p.scale j := fun j => by
    rw [hscale]; exact lt_of_lt_of_le two_pos (le_max_left _ _)
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, ym, yg⟩ := free_both hQ k1 k2 p.scale hP0 hP
  have pp : IsProbabilityMeasure p.law := hD.1
  have mu := side_meas hD.2.1 s
  have key : ∀ m : ℕ, ∀ᵐ ω ∂p.law, ω ∈ {ω | ((m : ℝ) + 2)⁻¹ < (p.limit ω).perimeter [] ∧ (p.limit ω).perimeter [] < (m : ℝ) + 2} →
      side (p.limit ω).tree s ∈ {τ | SideFine τ} := by
    intro m
    have hm : (1 : ℝ) < (m : ℝ) + 2 := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
    obtain ⟨K, hK, hbound⟩ := one_side hm
    have mr : Measurable fun ω => (p.limit ω).perimeter [] := measurable_fst.comp (val_measurable hD.2.1 [])
    have mF : ∀ P : ℝ, Measurable fun x : PalmSample => capSlim P (pairAreaUnit P) (sideInput s (view x)) := fun P =>
      (capSlim_measurable P (pairAreaUnit P)).comp ((sideInput_measurable s).comp view_measurable)
    have mW : ∀ (P : ℝ), MeasurableSet {x : PalmSample | view x ∈ InWindow ((m:ℝ)+2) P s} := fun P => view_measurable (inWindow_measurable _ _ _)
    refine limit_null (μ := p.law) (ν := y.law) (K := K)
      (f := fun j ω => capSlim (p.scale (t j)) (pairAreaUnit (p.scale (t j))) (seenAt p ω s (t j)))
      (g := fun j ω => capSlim (y.scale j) (pairAreaUnit (y.scale j)) (seenAt y ω s j))
      (u := fun ω => side (p.limit ω).tree s) (v := fun ω => side (y.limit ω).tree s)
      (Wj := fun j => {ω | view (p.finite (t j) ω) ∈ InWindow ((m : ℝ) + 2) (p.scale (t j)) s})
      (fun j => (mF _).comp (hf _).1) (fun j => (mF _).comp (yf _).1) mu.aemeasurable (side_meas ym s).aemeasurable
      (fun j => (hf _).1 (mW _)) hK ?_ ?_ ?_ ((measurableSet_lt measurable_const mr).inter (measurableSet_lt mr measurable_const)) ?_
      measurableSet_sideFine.nullMeasurableSet ?_
    · filter_upwards [hr] with ω h using (side_tendsto h s).comp ht.tendsto_atTop
    · filter_upwards [yg] with ω h using side_tendsto h.1 s
    · filter_upwards [hr] with ω h q4
      have q5 := ((read_tendsto h.scale h.weight h.node (root_pos h) s []).1 (!s)).comp ht.tendsto_atTop
      filter_upwards [q5.eventually (lt_mem_nhds q4.1), q5.eventually (gt_mem_nhds q4.2)] with j r1 r2
      exact ⟨r1.le, r2.le⟩
    · filter_upwards [(hn.comp ht.tendsto_atTop).eventually hbound] with j hj V hV
      have e1 : y.scale j = unitScale (n (t j)) := by rw [ys, hscale]; rfl
      have e2 : p.scale (t j) = unitScale (n (t j)) := by rw [hscale]; rfl
      simp only [Function.comp_apply] at hj
      have mA := capSlim_measurable (unitScale (n (t j))) (pairAreaUnit (unitScale (n (t j)))) hV
      have hj' := hj s _ mA
      have l1 := (hf (t j)).2
      have l2 := (yf j).2
      rw [e2] at l1
      rw [e1] at l2
      have ma : MeasurableSet {x | view x ∈ InWindow ((m : ℝ) + 2) (unitScale (n (t j))) s ∩ Seen s (capSlim (unitScale (n (t j))) (pairAreaUnit (unitScale (n (t j)))) ⁻¹' V)} :=
        view_measurable ((inWindow_measurable _ _ _).inter (seen_measurable s mA))
      have mb : MeasurableSet {x | view x ∈ Seen s (capSlim (unitScale (n (t j))) (pairAreaUnit (unitScale (n (t j)))) ⁻¹' V)} := view_measurable (seen_measurable s mA)
      rw [← l1, ← l2, Measure.map_apply (hf (t j)).1 ma,
        Measure.map_apply (yf j).1 mb] at hj'
      rw [e1, e2]
      exact hj'
    · filter_upwards [yg] with ω q using q.2.1 s
  filter_upwards [ae_all_iff.2 key, hr] with ω h h4
  obtain ⟨m, hm⟩ := win (root_pos h4)
  exact h m hm

/-- Disks of the two sides have different perimeters. -/
theorem exact_cross (hQ : PairBoth) (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (hp : IsUnitPrimaryExtraction n p) (s : Bool)
    (i : ℕ) (a b : List ℕ) : ∀ᵐ ω ∂p.law, per (side (p.limit ω).tree s) (i :: a) ≠ per (side (p.limit ω).tree (!s)) b := by
  have hr := exact_runs k1 k2 hp
  have hP := exact_scale hp
  have hS := exact_side hQ k1 k2 hp s
  obtain ⟨hn, hscale, hf, hD, -⟩ := hp
  have hP0 : ∀ j, 0 < p.scale j := fun j => by
    rw [hscale]; exact lt_of_lt_of_le two_pos (le_max_left _ _)
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, ym, yg⟩ := free_both hQ k1 k2 p.scale hP0 hP
  have pp : IsProbabilityMeasure p.law := hD.1
  have hsc : ∀ᶠ j in atTop, p.scale j = S03.B (n j + 1) := by
    obtain ⟨_, _, h⟩ := transfer
    filter_upwards [hn.eventually h] with j hj
    rw [hscale]; exact hj.1
  let q : (Ω → PrimaryLimit) → Ω → ℝ × ℝ := fun L ω => (per (side (L ω).tree s) (i :: a), per (side (L ω).tree (!s)) b)
  have mq : ∀ {Y : Type} [MeasurableSpace Y] {y : PrimaryData Y}, Measurable (fun ω => (y.limit ω).tree) →
      Measurable fun ω => (per (side (y.limit ω).tree s) (i :: a), per (side (y.limit ω).tree (!s)) b) := fun h =>
    ((m_per _).comp (side_meas h s)).prodMk ((m_per _).comp (side_meas h (!s)))
  have mF : ∀ P : ℝ, Measurable fun x : PalmSample => ((capSize (i :: a) (sideInput s (view x)) : ℝ) / P, (capSize b (sideInput (!s) (view x)) : ℝ) / P) := fun P =>
    ((Measurable.of_discrete (f := fun k : ℕ => (k : ℝ) / P)).comp ((capSize_measurable _).comp ((sideInput_measurable s).comp view_measurable))).prodMk
      ((Measurable.of_discrete (f := fun k : ℕ => (k : ℝ) / P)).comp ((capSize_measurable _).comp ((sideInput_measurable (!s)).comp view_measurable)))
  have key : ∀ m : ℕ, ∀ᵐ ω ∂p.law, ω ∈ {ω | per (side (p.limit ω).tree s) [i] ≠ per (side (p.limit ω).tree s) [i+1]} ∩
      {ω | ((m : ℝ) + 2)⁻¹ < per (side (p.limit ω).tree s) [i+1] ∧ per (side (p.limit ω).tree s) [i+1] < (m : ℝ) + 2} →
      (per (side (p.limit ω).tree s) (i :: a), per (side (p.limit ω).tree (!s)) b) ∈ {x : ℝ × ℝ | x.1 ≠ x.2} := by
    intro m
    have hm : (1 : ℝ) < (m : ℝ) + 2 := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
    obtain ⟨K, hK, hbound⟩ := two_sides hm
    have mr : ∀ c, Measurable fun ω => per (side (p.limit ω).tree s) c := fun c => (m_per c).comp (side_meas hD.2.1 s)
    refine limit_null (μ := p.law) (ν := y.law) (K := K)
      (f := fun j ω => ((capSize (i :: a) (seenAt p ω s (t j)) : ℝ) / p.scale (t j), (capSize b (seenAt p ω (!s) (t j)) : ℝ) / p.scale (t j)))
      (g := fun j ω => ((capSize (i :: a) (seenAt y ω s j) : ℝ) / y.scale j, (capSize b (seenAt y ω (!s) j) : ℝ) / y.scale j))
      (u := fun ω => (per (side (p.limit ω).tree s) (i :: a), per (side (p.limit ω).tree (!s)) b))
      (v := fun ω => (per (side (y.limit ω).tree s) (i :: a), per (side (y.limit ω).tree (!s)) b))
      (Wj := fun j => {ω | view (p.finite (t j) ω) ∈ SibSet ((m : ℝ) + 2) (n (t j) + 1) s i (i+1) ∧ seenAt p ω s (t j) ∈ Walks none univ (i :: a)})
      (fun j => (mF _).comp (hf _).1) (fun j => (mF _).comp (yf _).1) (mq hD.2.1).aemeasurable (mq ym).aemeasurable
      (fun j => ((hf _).1 (view_measurable (sib_measurable _ _ _ _ _))).inter ((hf _).1 (view_measurable (sideInput_measurable s (walks_measurable _ _ _)))))
      hK ?_ ?_ ?_ ((measurableSet_eq_fun (mr _) (mr _)).compl.inter ((measurableSet_lt measurable_const (mr _)).inter (measurableSet_lt (mr _) measurable_const))) ?_
      (measurableSet_eq_fun measurable_fst measurable_snd).compl.nullMeasurableSet ?_
    · filter_upwards [hr] with ω h using ((size_tendsto h s _).prodMk_nhds (size_tendsto h (!s) _)).comp ht.tendsto_atTop
    · filter_upwards [yg] with ω h using (size_tendsto h.1 s _).prodMk_nhds (size_tendsto h.1 (!s) _)
    · filter_upwards [hr] with ω h hw
      exact ht.tendsto_atTop.eventually (sib_ev h hsc s a hw.1 hw.2.1 hw.2.2)
    · filter_upwards [(hn.comp ht.tendsto_atTop).eventually hbound] with j hj V hV
      have e1 : y.scale j = unitScale (n (t j)) := by rw [ys, hscale]; rfl
      have e2 : p.scale (t j) = unitScale (n (t j)) := by rw [hscale]; rfl
      simp only [Function.comp_apply] at hj
      let V' : Set (ℕ × ℕ) := {x | ((x.1 : ℝ) / unitScale (n (t j)), (x.2 : ℝ) / unitScale (n (t j))) ∈ V}
      have mC := cross_measurable s i a (capSize_measurable b) V'
      have hj' := hj ℕ s i (i+1) a (capSize b) (capSize_measurable b) V'
      have l1 := (hf (t j)).2
      have l2 := (yf j).2
      rw [e2] at l1
      rw [e1] at l2
      have ma : MeasurableSet {x | view x ∈ SibSet ((m : ℝ) + 2) (n (t j) + 1) s i (i+1) ∩ CrossSet s i a (capSize b) V'} :=
        view_measurable ((sib_measurable _ _ _ _ _).inter mC)
      have mb : MeasurableSet {x | view x ∈ CrossSet s i a (capSize b) V'} := view_measurable mC
      rw [← l1, ← l2, Measure.map_apply (hf (t j)).1 ma,
        Measure.map_apply (yf j).1 mb] at hj'
      refine (measure_mono ?_).trans (hj'.trans (mul_le_mul_right (measure_mono ?_) _))
      · rintro ω ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, walks_change h2 ?_⟩
        rw [mem_preimage, e2] at h3
        exact h3
      · intro ω h1
        have h2 := size_of_walks h1
        rw [mem_preimage, e1]
        exact h2
    · filter_upwards [yg] with ω h
      cases s
      · exact h.2.2 _ _ (by simp)
      · exact (h.2.2 _ _ (by simp)).symm
  filter_upwards [ae_all_iff.2 key, hr, hS] with ω h h4 h5
  obtain ⟨m, hm⟩ := win (per_pos h4.good s [i+1])
  exact h m ⟨h5.apart _ _ (by simp), hm⟩

/-- Trees of the maps with n edges are fine. -/
theorem exact_both (hQ : PairBoth) (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (hp : IsUnitPrimaryExtraction n p) :
    ∀ᵐ ω ∂p.law, Both (side (p.limit ω).tree) := by
  filter_upwards [ae_all_iff.2 (exact_side hQ k1 k2 hp), ae_all_iff.2 fun s => ae_all_iff.2 fun i => ae_all_iff.2 fun a => ae_all_iff.2 (exact_cross hQ k1 k2 hp s i a)]
    with ω h1 h2
  refine ⟨h1, fun a b h0 => ?_⟩
  rcases a with _ | ⟨i, a⟩
  · rcases b with _ | ⟨i, b⟩
    · exact absurd ⟨rfl, rfl⟩ h0
    · exact (h2 true i b []).symm
  · exact h2 false i a b

/-- **The task from the free pair.** -/
theorem Gap2_from (hQ : PairBoth) (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) : CriticalFK.P560.Gap2 :=
  fineTrees_of k1 k2 fun _ _ _ hp => hp.elim (raw_both hQ k1 k2) fun ⟨_, h⟩ => exact_both hQ k1 k2 h

end CriticalFK.P1691

import CriticalFK.P101J1
import CriticalFK.S05DefsLists

/-! P101: the large jumps of a càdlàg path up to a finite time are finitely many, and the event that there is one in
a time interval is seen by the path on a countable set of times. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P101
open CriticalFK.S05

variable {M : ℝ≥0} {ε : ℝ}

theorem side_sub (x y : Split) (i : Bool) : sideValue (x - y) i = sideValue x i - sideValue y i := by
  cases i <;> simp [sideValue]

theorem abs_side_le (x y : Split) (i : Bool) : |sideValue (x - y) i| ≤ dist x y := by
  rw [side_sub, ← Real.dist_eq, Prod.dist_eq]
  cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem side_close {x y x' y' : Split} (i : Bool) {η : ℝ} (h : dist x x' ≤ η) (h' : dist y y' ≤ η) :
    |sideValue (x - y) i| ≤ |sideValue (x' - y') i| + 2 * η := by
  have h1 := (abs_side_le x x' i).trans h
  have h2 := (abs_side_le y y' i).trans h'
  rw [side_sub] at h1 h2 ⊢
  rw [side_sub]
  rw [abs_le] at h1 h2
  rcases abs_cases (sideValue x i - sideValue y i) with h3 | h3 <;>
    rcases abs_cases (sideValue x' i - sideValue y' i) with h4 | h4 <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem tendsto_pre (z : LengthPath) (u : ℝ≥0) : Tendsto z.val (𝓝[<] u) (𝓝 (pre z u)) := z.2.tendsto_nhdsLT_leftLim u

theorem lt_neBot {u : ℝ≥0} (hu : 0 < u) : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩

/-- A path is near its left limit on an interval where the partition sees nothing. -/
theorem pre_close (z : LengthPath) {η : ℝ} {x : Split} {u : ℝ≥0} (hu : 0 < u)
    (h : ∀ᶠ p in 𝓝[<] u, dist (z.val p) x < η) : dist (pre z u) x ≤ η := by
  have := lt_neBot hu
  exact le_of_tendsto ((tendsto_pre z u).dist tendsto_const_nhds) (h.mono fun _ h => le_of_lt h)

theorem window_finite (z : LengthPath) (M : ℝ≥0) (hε : 0 < ε) : (jumpWindow z M ε).Finite := by
  obtain ⟨F, hF⟩ := partition z M hε
  refine ((F.finite_toSet).prod (finite_univ (α := Bool))).subset ?_
  rintro ⟨u, i⟩ ⟨⟨h0, hM⟩, h⟩
  refine ⟨?_, mem_univ _⟩
  by_contra hu
  have h1 : ∀ᶠ p in 𝓝[<] u, ∀ f ∈ F, f ≤ p ↔ f ≤ u := by
    refine F.eventually_all.2 fun f hf => ?_
    rcases lt_trichotomy f u with h2 | h2 | h2
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h2)] with p hp
      exact ⟨fun _ => h2.le, fun _ => le_of_lt hp⟩
    · exact absurd (h2 ▸ hf) hu
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact ⟨fun h => absurd (h.trans (le_of_lt hp)) (not_le.2 h2), fun h => absurd h (not_le.2 h2)⟩
  have h3 : dist (pre z u) (z.val u) ≤ ε := by
    refine pre_close z h0 ?_
    filter_upwards [h1, self_mem_nhdsWithin] with p hp hp'
    exact hF p u ((le_of_lt hp').trans hM) hM hp
  rw [dist_comm] at h3
  exact absurd ((abs_side_le _ _ i).trans h3) (not_le.2 h)

theorem jump_iff (z : LengthPath) {a b : ℝ≥0} (hε : 0 < ε) (i : Bool) {D : Set ℝ≥0} (hD : Dense D) :
    (∃ u ∈ Ioc a b, ε < |sideValue (jump z u) i|) ↔
      ∃ k : ℕ, ∀ m : ℕ, ∃ p ∈ insert b D, ∃ q ∈ insert b D, a < p ∧ p < q ∧ q ≤ b ∧ (q : ℝ) - p < 1 / ((m : ℝ) + 1) ∧
        ε + 1 / ((k : ℝ) + 1) < |sideValue (z.val q - z.val p) i| := by
  constructor
  · rintro ⟨u, ⟨hau, hub⟩, h⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    refine ⟨k, fun m => ?_⟩
    set η := (|sideValue (jump z u) i| - ε - 1 / ((k : ℝ) + 1)) / 2 with hη
    have hη0 : 0 < η := by rw [hη]; linarith
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) / 2 := by positivity
    have hu0 : 0 < u := zero_le.trans_lt hau
    obtain ⟨p, hpD, hp1, hp2, hp3, hp4⟩ : ∃ p ∈ D, a < p ∧ p < u ∧ (u : ℝ) - p < 1 / ((m : ℝ) + 1) / 2 ∧ dist (z.val p) (pre z u) < η := by
      have h1 : ∀ᶠ p in 𝓝[<] u, a < p ∧ (u : ℝ) - p < 1 / ((m : ℝ) + 1) / 2 ∧ dist (z.val p) (pre z u) < η := by
        refine Eventually.and (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hau)) (Eventually.and ?_ (Metric.tendsto_nhds.1 (tendsto_pre z u) η hη0))
        have : Tendsto (fun p : ℝ≥0 => (u : ℝ) - p) (𝓝 u) (𝓝 ((u : ℝ) - u)) := by
          exact (Continuous.tendsto (by fun_prop) u)
        rw [sub_self] at this
        exact mem_nhdsWithin_of_mem_nhds (this.eventually (gt_mem_nhds hm))
      obtain ⟨lo, hlo, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hu0).1 h1
      obtain ⟨p, hp, hp'⟩ := hD.exists_between (show lo < u from hlo)
      obtain ⟨h2, h3, h4⟩ := hsub hp'
      exact ⟨p, hp, h2, hp'.2, h3, h4⟩
    obtain ⟨q, hqD, hq1, hq2, hq3, hq4⟩ : ∃ q ∈ insert b D, u ≤ q ∧ q ≤ b ∧ (q : ℝ) - u < 1 / ((m : ℝ) + 1) / 2 ∧ dist (z.val q) (z.val u) < η := by
      rcases hub.eq_or_lt with rfl | hub
      · exact ⟨u, mem_insert _ _, le_rfl, le_rfl, by simpa using hm, by simpa using hη0⟩
      have h1 : ∀ᶠ q in 𝓝[>] u, q < b ∧ (q : ℝ) - u < 1 / ((m : ℝ) + 1) / 2 ∧ dist (z.val q) (z.val u) < η := by
        refine Eventually.and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hub))
          (Eventually.and ?_ (Metric.tendsto_nhds.1 (z.2.isRightContinuous u).tendsto η hη0))
        have : Tendsto (fun p : ℝ≥0 => (p : ℝ) - u) (𝓝 u) (𝓝 ((u : ℝ) - u)) := by
          exact (Continuous.tendsto (by fun_prop) u)
        rw [sub_self] at this
        exact mem_nhdsWithin_of_mem_nhds (this.eventually (gt_mem_nhds hm))
      obtain ⟨hi, hhi, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hub).1 h1
      obtain ⟨q, hq, hq'⟩ := hD.exists_between (show u < hi from hhi)
      obtain ⟨h2, h3, h4⟩ := hsub hq'
      exact ⟨q, mem_insert_of_mem _ hq, hq'.1.le, h2.le, h3, h4⟩
    refine ⟨p, mem_insert_of_mem _ hpD, q, hqD, hp1, hp2.trans_le hq1, hq2, by linarith, ?_⟩
    rw [dist_comm] at hp4 hq4
    have h5 : |sideValue (z.val u - pre z u) i| < |sideValue (z.val q - z.val p) i| + 2 * η := by
      set η' := max (dist (z.val u) (z.val q)) (dist (pre z u) (z.val p)) with hη'
      have : η' < η := max_lt hq4 hp4
      have := side_close i (le_max_left (dist (z.val u) (z.val q)) (dist (pre z u) (z.val p))) (le_max_right _ _)
      linarith
    change |sideValue (jump z u) i| < _ at h5
    linarith
  · rintro ⟨k, hk⟩
    set η := 1 / ((k : ℝ) + 1) / 2 with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨F, hF⟩ := partition z b hη0
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ f ∈ F, ∀ f' ∈ F, f < f' → 1 / ((m : ℝ) + 1) < (f' : ℝ) - f := by
      refine Eventually.exists (f := atTop) (F.eventually_all.2 fun f _ => F.eventually_all.2 fun f' _ => ?_)
      by_cases h : f < f'
      · have : (0 : ℝ) < f' - f := sub_pos.2 (by exact_mod_cast h)
        filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds this)] with m hm _ using hm
      · exact Eventually.of_forall fun _ h' => absurd h' h
    obtain ⟨p, -, q, -, hap, hpq, hqb, hd, hj⟩ := hk m
    have hpb := hpq.le.trans hqb
    obtain ⟨f, hfF, hpf, hfq⟩ : ∃ f ∈ F, p < f ∧ f ≤ q := by
      by_contra hno
      push Not at hno
      have h1 := hF q p hqb hpb fun f hf => ⟨fun h => not_lt.1 fun h2 => absurd h (not_le.2 (hno f hf h2)), fun h => h.trans hpq.le⟩
      have h2 := (abs_side_le (z.val q) (z.val p) i).trans_lt h1
      linarith
    have huniq : ∀ f' ∈ F, p < f' → f' ≤ q → f' = f := by
      intro f' hf' h1 h2
      have h3 : (p : ℝ) < f := by exact_mod_cast hpf
      have h4 : (f : ℝ) ≤ q := by exact_mod_cast hfq
      have h5 : (p : ℝ) < f' := by exact_mod_cast h1
      have h6 : (f' : ℝ) ≤ q := by exact_mod_cast h2
      rcases lt_trichotomy f' f with h | h | h
      · linarith [hm f' hf' f hfF h]
      · exact h
      · linarith [hm f hfF f' hf' h]
    refine ⟨f, ⟨hap.trans hpf, hfq.trans hqb⟩, ?_⟩
    have h1 : dist (pre z f) (z.val p) ≤ η := by
      refine pre_close z (zero_le.trans_lt hpf) ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpf), self_mem_nhdsWithin] with r hr hr'
      have hr : p < r := hr
      have hr' : r < f := hr'
      refine hF r p (hr'.le.trans (hfq.trans hqb)) hpb fun f' hf' => ⟨fun h => not_lt.1 fun h2 => ?_, fun h => h.trans hr.le⟩
      exact absurd (huniq f' hf' h2 (h.trans (hr'.le.trans hfq))) (h.trans_lt hr').ne
    have h2 : dist (z.val f) (z.val q) ≤ η := by
      refine (hF f q (hfq.trans hqb) hqb fun f' hf' => ⟨fun h => h.trans hfq, fun h => ?_⟩).le
      rcases le_or_gt f' p with h3 | h3
      · exact h3.trans hpf.le
      · exact (huniq f' hf' h3 h).le
    rw [dist_comm] at h1 h2
    have h3 := side_close i h2 h1
    change _ ≤ |sideValue (jump z f) i| + _ at h3
    linarith

theorem measurable_val {q : ℝ≥0} (hq : q ≤ M) : Measurable[prefixSigma M] fun z : LengthPath => z.val q := by
  have h := (measurable_pi_apply (X := fun _ : ℝ≥0 => Split) q).comp (comap_measurable (fun z : LengthPath => stoppedPath z M))
  have e : (fun z : LengthPath => z.val q) = (fun b : ℝ≥0 → Split => b q) ∘ fun z => stoppedPath z M := by
    funext z; simp [stoppedPath, min_eq_left hq]
  rw [e]; exact h

theorem measurable_side (i : Bool) : Measurable fun x : Split => sideValue x i := by
  cases i
  · exact measurable_fst
  · exact measurable_snd

/-- The event of a large jump in `(a, b]` on the side `i`, for `b ≤ M`. -/
theorem measurableSet_jump (a : ℝ≥0) {b : ℝ≥0} (hb : b ≤ M) (hε : 0 < ε) (i : Bool) :
    MeasurableSet[prefixSigma M] {z | ∃ u ∈ Ioc a b, ε < |sideValue (jump z u) i|} := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let _ : MeasurableSpace LengthPath := prefixSigma M
  have e : {z : LengthPath | ∃ u ∈ Ioc a b, ε < |sideValue (jump z u) i|} =
      ⋃ k : ℕ, ⋂ m : ℕ, ⋃ p ∈ insert b D, ⋃ q ∈ insert b D, {z : LengthPath | (a < p ∧ p < q ∧ q ≤ b ∧ (q : ℝ) - p < 1 / ((m : ℝ) + 1)) ∧
        ε + 1 / ((k : ℝ) + 1) < |sideValue (z.val q - z.val p) i|} := by
    ext z
    rw [mem_ofPred_eq, jump_iff z hε i hD]
    simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop, and_assoc]
  have hc : (insert b D).Countable := hDc.insert b
  rw [e]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun m => MeasurableSet.biUnion hc fun p _ =>
    MeasurableSet.biUnion hc fun q _ => ?_
  by_cases h : a < p ∧ p < q ∧ q ≤ b ∧ (q : ℝ) - p < 1 / ((m : ℝ) + 1)
  · simp only [h, true_and]
    have hq := h.2.2.1.trans hb
    exact measurableSet_lt measurable_const
      ((measurable_side i).comp ((measurable_val hq).sub (measurable_val (h.2.1.le.trans hq)))).abs
  · have : {z : LengthPath | (a < p ∧ p < q ∧ q ≤ b ∧ (q : ℝ) - p < 1 / ((m : ℝ) + 1)) ∧
        ε + 1 / ((k : ℝ) + 1) < |sideValue (z.val q - z.val p) i|} = ∅ := by
      ext z; exact ⟨fun h' => h h'.1, fun h => h.elim⟩
    rw [this]; exact MeasurableSet.empty

end CriticalFK.P101

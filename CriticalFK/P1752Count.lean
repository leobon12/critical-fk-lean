import CriticalFK.P1752Twin
import CriticalFK.P1752Join
import CriticalFK.P1756
import CriticalFK.P33

/-! P1752: the number of realized pairs is locally constant, if every realized pair has a twin at every
usual key near its scales. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1752
open I01 P1299 P1402

/-- Every proper realized pair of a usual key has a twin at EVERY usual key near by. -/
def TwinsExist : Prop := OnScales fun c bound P =>
  ∃ (ok : ℕ → RawChartKey c → Prop) (U : Set ChartScales), Usual c P ok ∧ Full c P U ∧
    ∀ s ∈ U, ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀ : ℕ, ∀ j ≥ n₀, ∀ j' ≥ n₀, ∀ k k',
      KeyFine c (P j) k → ok j k → KeyFine c (P j') k' → ok j' k' →
      keyScales c (P j) k ∈ V → keyScales c (P j') k' ∈ V →
      ∀ z ∈ proper c bound (P j) k, ∃ z' ∈ proper c bound (P j') k', Twin c k z k' z'

/-- A number read at single keys which is the same at all keys near each point of `U` has a locally
constant limit on an open set of full measure. -/
theorem constant_extension {X A : Type} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] (S : ℕ → A → X) (E : ℕ → A → Prop) (n : ℕ → A → ℕ)
    (U : Set X)
    (h : ∀ s ∈ U, ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀ : ℕ, ∀ j ≥ n₀, ∀ j' ≥ n₀, ∀ k k', E j k → E j' k' →
      S j k ∈ V → S j' k' ∈ V → n j k = n j' k') :
    ∃ (W : Set X) (N : X → ℕ), IsOpen W ∧ ContinuousOn N W ∧
      (∀ s ∈ W, ∃ V, IsOpen V ∧ s ∈ V ∧ ∀ᶠ j in atTop, ∀ k, E j k → S j k ∈ V → n j k = N s) ∧
      ∀ ν : Measure X, (∀ V, IsOpen V → (∀ᶠ j in atTop, ∀ k, E j k → S j k ∉ V) → ν V = 0) →
        ν Uᶜ = 0 → ν Wᶜ = 0 := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  let C : Set X := {s | s ∈ U ∧ ∀ V, IsOpen V → s ∈ V → ∃ᶠ j in atTop, ∃ k, E j k ∧ S j k ∈ V}
  have h1 : ∀ s : C, ∃ (r : ℝ) (v : ℕ), 0 < r ∧ ∀ᶠ j in atTop, ∀ k, E j k → S j k ∈ Metric.ball s.1 r → n j k = v := by
    intro s
    obtain ⟨V, hV, hs, n₀, hn⟩ := h s.1 s.2.1
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV s.1 hs
    obtain ⟨j₀, ⟨k₀, hk₀, hk₀'⟩, hj₀⟩ := ((s.2.2 V hV hs).and_eventually (eventually_ge_atTop n₀)).exists
    exact ⟨r, n j₀ k₀, hr, (eventually_ge_atTop n₀).mono fun j hj k hk hkr =>
      hn j hj j₀ hj₀ k k₀ hk hk₀ (hrV hkr) hk₀'⟩
  choose r v hr hv using h1
  let W : Set X := ⋃ t : C, Metric.ball t.1 (r t / 2)
  let N : X → ℕ := fun s => if h : ∃ t : C, s ∈ Metric.ball t.1 (r t / 2) then v h.choose else 0
  have same : ∀ (t t' : C) (s : X), s ∈ Metric.ball t.1 (r t / 2) → s ∈ Metric.ball t'.1 (r t' / 2) →
      r t' ≤ r t → v t = v t' := by
    intro t t' s h1 h2 h3
    have h4 : t'.1 ∈ Metric.ball t.1 (r t) := by
      rw [Metric.mem_ball] at h1 h2 ⊢
      have := dist_triangle_left t'.1 t.1 s
      linarith
    obtain ⟨j, ⟨k, hk, hk1, hk2⟩, h5, h6⟩ := ((t'.2.2 _ (Metric.isOpen_ball.inter Metric.isOpen_ball)
      ⟨h4, Metric.mem_ball_self (hr t')⟩).and_eventually ((hv t).and (hv t'))).exists
    exact (h5 k hk hk1).symm.trans (h6 k hk hk2)
  have hN : ∀ (t : C) (s : X), s ∈ Metric.ball t.1 (r t / 2) → N s = v t := by
    intro t s hs
    have hex : ∃ t : C, s ∈ Metric.ball t.1 (r t / 2) := ⟨t, hs⟩
    simp only [N, dite_eq_left hex]
    rcases le_total (r t) (r hex.choose) with h | h
    · exact same _ _ s hex.choose_spec hs h
    · exact (same _ _ s hs hex.choose_spec h).symm
  refine ⟨W, N, isOpen_iUnion fun t => Metric.isOpen_ball, fun s hs => ?_, fun s hs => ?_, fun ν hν hU => ?_⟩
  · obtain ⟨t, ht⟩ := mem_iUnion.1 hs
    refine (continuousAt_const (y := v t)).congr ?_ |>.continuousWithinAt
    filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s' hs'
    exact (hN t s' hs').symm
  · obtain ⟨t, ht⟩ := mem_iUnion.1 hs
    refine ⟨Metric.ball t.1 (r t / 2), Metric.isOpen_ball, ht, (hv t).mono fun j hj k hk hks => ?_⟩
    rw [hN t s ht]
    exact hj k hk (Metric.ball_subset_ball (by linarith [hr t]) hks)
  · have h2 : ν (U \ C) = 0 := by
      refine measure_null_of_locally_null _ fun s hs => ?_
      have : ¬ ∀ V, IsOpen V → s ∈ V → ∃ᶠ j in atTop, ∃ k, E j k ∧ S j k ∈ V := fun h => hs.2 ⟨hs.1, h⟩
      push Not at this
      obtain ⟨V, hV, hsV, hn⟩ := this
      refine ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hsV), hν V hV ?_⟩
      filter_upwards [hn] with j hj k hk hkV
      exact hj k hk hkV
    refine measure_mono_null (t := Uᶜ ∪ (U \ C)) (fun s hs => ?_) (measure_union_null hU h2)
    by_cases hsU : s ∈ U
    · refine .inr ⟨hsU, fun hC => hs (mem_iUnion.2 ⟨⟨s, hC⟩, Metric.mem_ball_self (half_pos (hr _))⟩)⟩
    · exact .inl hsU

theorem countStable_of (h1 : SpreadOuter) (h2 : SpreadDurations) (h3 : TwinsExist) : CountStable := by
  intro c hc bound P hP hlim
  obtain ⟨ok, U, hok, hU, hT⟩ := h3 c hc bound P hP hlim
  have hA := apart_full h1 h2 c hc bound P hP hlim
  have hτ : Tendsto (fun j => F05.peelingTime (P j)) atTop atTop := P33.tendsto_peelingTime.comp hlim
  have hfine := (P1402.fine_usual P1756.Gap6_of c hc bound P hP hlim).and hok
  obtain ⟨W, N, hW, hN, hWN, hWn⟩ := constant_extension (X := ChartScales)
    (fun j k => keyScales c (P j) k) (fun j k => KeyFine c (P j) k ∧ ok j k)
    (fun j k => (proper c bound (P j) k).ncard) (U ∩ Apart c) (by
      rintro s ⟨hs, hs'⟩
      obtain ⟨V, hV, hsV, n₀, hn⟩ := hT s hs
      have hbig : ∀ᶠ j in atTop, ∀ i : Part c × Part c,
          1 + ((reqs c).length:ℝ) ≤ |clockGap i s| / 2 * F05.peelingTime (P j) :=
        eventually_all.2 fun i =>
          (hτ.const_mul_atTop (half_pos (abs_pos.2 (hs'.2 i)))).eventually_ge_atTop _
      obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hbig
      refine ⟨V ∩ (Apart c ∩ ⋂ i : Part c × Part c, {s' | |clockGap i s| / 2 < |clockGap i s'|}),
        hV.inter (hA.1.inter (isOpen_iInter_of_finite fun i =>
          isOpen_lt continuous_const (clockGap_continuous i).abs)),
        ⟨hsV, hs', mem_iInter.2 fun i => half_lt_self (abs_pos.2 (hs'.2 i))⟩, max n₀ n₁, ?_⟩
      have inj : ∀ j ≥ max n₀ n₁, ∀ k', keyScales c (P j) k' ∈ V ∩ (Apart c ∩
          ⋂ i : Part c × Part c, {s' | |clockGap i s| / 2 < |clockGap i s'|}) →
          (∀ i : Mark c × Part c × Part c, ringGap i (keyScales c (P j) k') ≠ 0) ∧ ∀ i : Part c × Part c,
            1 + ((reqs c).length:ℝ) ≤ |clockGap i (keyScales c (P j) k')| * F05.peelingTime (P j) := by
        intro j hj k' hk'
        refine ⟨hk'.2.1.1, fun i => (hn₁ j ((le_max_right _ _).trans hj) i).trans ?_⟩
        exact mul_le_mul_of_nonneg_right (mem_iInter.1 hk'.2.2 i).le (P1302.peelingTime_pos (hP j)).le
      intro j hj j' hj' k k' hk hk' hkV hkV'
      have a1 := (le_max_left n₀ n₁).trans hj
      have a2 := (le_max_left n₀ n₁).trans hj'
      exact same_count (hn j a1 j' a2 k k' hk.1 hk.2 hk'.1 hk'.2 hkV.1 hkV'.1)
        (hn j' a2 j a1 k' k hk'.1 hk'.2 hk.1 hk.2 hkV'.1 hkV.1)
        (fun z₁ m₁ z₂ m₂ z' m' t₁ t₂ => twin_inj (hP j') m₁.1 m₂.1 m'.1 t₁ t₂ (inj j' hj' k' hkV').1 (inj j' hj' k' hkV').2)
        (fun z₁ m₁ z₂ m₂ z' m' t₁ t₂ => twin_inj (hP j) m₁.1 m₂.1 m'.1 t₁ t₂ (inj j hj k hkV).1 (inj j hj k hkV).2))
  refine ⟨ok, N, W, hok, ⟨hW, fun R₀ hR => hWn R₀ (fun V hV hno => ?_) ?_⟩, hN, fun s hs K _ => ?_⟩
  · have := hR.2.1
    by_contra h0
    have hpos : 0 < R₀.real V := ENNReal.toReal_pos h0 (measure_ne_top _ _)
    obtain ⟨j, j1, j2, j3⟩ := ((open_mass hR hV (half_lt_self hpos)).and
      (hno.and (hfine.eventually (gt_mem_nhds (half_pos hpos))))).exists
    have := reference_probability c (P j)
    rw [map_measureReal_apply (measurable_of_countable _) hV.measurableSet] at j1
    have h4 : (completedReferenceLaw c (P j)).real (keyScales c (P j) ⁻¹' V) ≤
        (completedReferenceLaw c (P j)).real {k | ¬ (KeyFine c (P j) k ∧ ok j k)} :=
      measureReal_mono (fun k hk hk' => j2 k hk' hk) (measure_ne_top _ _)
    linarith
  · exact (P1752.Full.inter hU hA).2 R₀ hR
  · obtain ⟨V, hV, hsV, hev⟩ := hWN s hs
    exact ⟨V, hV, hsV, hev.mono fun j hj k hk hkV _ => hj k hk hkV⟩

end CriticalFK.P1752

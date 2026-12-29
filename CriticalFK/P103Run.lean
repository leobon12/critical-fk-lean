import CriticalFK.P103Relative
import CriticalFK.P103Law

/-! P103: for every parent disk and every tame branch all charts of the
exploration have the closure property, for all families of times. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P103
open CriticalFK.S05

theorem pt_mem_closure_half {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  have h1 : Tendsto (fun e : ℝ => pt (z + e * Complex.I)) (𝓝[>] 0) (𝓝 (pt z)) := by
    have : Tendsto (fun e : ℝ => pt (z + e * Complex.I)) (𝓝 0)
        (𝓝 (pt (z + (0 : ℝ) * Complex.I))) :=
      (pt_emb.continuous.comp (by fun_prop : Continuous fun e : ℝ => z + e * Complex.I)).tendsto 0
    rw [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  refine ⟨_, ?_, rfl⟩
  show 0 < (z + e * Complex.I).im
  have : 0 < e := he
  simp
  linarith

theorem parentTrace_continuous (d : MarkedD) {g : Geometry} (hg : Tame g) :
    Continuous (parentTrace d g) := by
  have h0 : Continuous fun s => pt (g.full s) := pt_emb.continuous.comp hg.1
  by_cases h : ∃ f : SphereMap, ChordChart f disc (pt d.1.2) (pt d.2) ∧
      f (realPt 1) = pt (S04.circleFrom d.1.2 (S04.turn d.1.2 d.2 / 2))
  · have hp : parentChart d = h.choose := dite_eq_left h
    have he := h.choose_spec.1.1
    rw [← hp] at he
    have hm : ∀ s, pt (g.full s) ∈ closure half := fun s => pt_mem_closure_half (hg.2 s)
    have h1 : Continuous fun s => parentChart d (pt (g.full s)) :=
      he.2.comp_continuous h0 hm
    rw [continuous_iff_continuousAt]
    intro s
    have h2 : parentChart d (pt (g.full s)) ∈ closure disc := by
      have := he.2.image_closure (mem_image_of_mem _ (hm s))
      rwa [he.1.2.2.1.image_eq] at this
    have h3 : closure disc = pt '' Metric.closedBall 0 1 := closure_disk
    rw [h3] at h2
    obtain ⟨w, -, hw⟩ := h2
    have h4 : ContinuousAt value (parentChart d (pt (g.full s))) := by
      rw [← hw]; exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact ContinuousAt.comp (f := fun s => parentChart d (pt (g.full s))) (g := value) h4
      h1.continuousAt
  · have hp : parentChart d = id := dite_eq_right h
    have : parentTrace d g = g.full := by
      funext s
      unfold parentTrace
      rw [hp]; rfl
    rw [this]; exact hg.1

/-- The trace up to `s` on the unit interval. -/
def pathTo (d : MarkedD) {g : Geometry} (hg : Tame g) (s : ℝ≥0) : C(unitInterval, ℂ) :=
  ⟨fun u => parentTrace d g (⟨u, u.2.1⟩ * s),
    (parentTrace_continuous d hg).comp (by fun_prop)⟩

theorem range_pathTo (d : MarkedD) {g : Geometry} (hg : Tame g) (s : ℝ≥0) :
    range (pathTo d hg s) = parentTrace d g '' Icc 0 s := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨u, u.2.1⟩ * s, ⟨zero_le, ?_⟩, rfl⟩
    exact mul_le_of_le_one_left (zero_le) (show (⟨(u : ℝ), u.2.1⟩ : ℝ≥0) ≤ 1 from u.2.2)
  · rintro ⟨t, ht, rfl⟩
    have h1 : (t / s : ℝ≥0) ≤ 1 := div_le_one_of_le₀ ht.2 (zero_le)
    refine ⟨⟨(t / s : ℝ≥0), (t / s : ℝ≥0).2, h1⟩, ?_⟩
    show parentTrace d g (t / s * s) = _
    by_cases hs : s = 0
    · have : t = 0 := le_antisymm (hs ▸ ht.2) (zero_le)
      simp [this]
    · rw [div_mul_cancel₀ _ hs]

theorem good_comp (d : MarkedD) {g : Geometry} (hg : Tame g) (s : ℝ≥0) {U : Set ℂ}
    (hU : IsComp (complementAt d g s) U) : Good U := by
  unfold complementAt at hU
  rw [← range_pathTo d hg s] at hU
  exact good_of_comp _ hU

theorem target_cases (d : MarkedD) (g : Geometry) (s : ℝ≥0) :
    IsTargetComponent d g s (targetComponent d g s) ∨ targetComponent d g s = ∅ := by
  unfold targetComponent
  split_ifs with h
  · exact Or.inl h.exists.choose_spec
  · exact Or.inr rfl

theorem good_target (d : MarkedD) {g : Geometry} (hg : Tame g) (s : ℝ≥0) :
    Good (targetComponent d g s) := by
  rcases target_cases d g s with h | h
  · exact good_comp d hg s h.1
  · rw [h]; exact good_empty

/-- Two components with a target collar agree. -/
theorem target_unique {d : MarkedD} {g : Geometry} {s : ℝ≥0} {U V : Set ℂ}
    (hU : IsTargetComponent d g s U) (hV : IsTargetComponent d g s V) : U = V := by
  obtain ⟨⟨x, hx, rfl⟩, ε, hε, h1⟩ := hU
  obtain ⟨⟨y, hy, rfl⟩, δ, hδ, h2⟩ := hV
  have hlt : max (max 0 (1 - ε)) (max 0 (1 - δ)) < 1 :=
    max_lt (max_lt one_pos (by linarith)) (max_lt one_pos (by linarith))
  obtain ⟨r, hr, hr1⟩ := exists_between hlt
  have a := h1 r ⟨(le_max_left _ _).trans_lt hr, hr1⟩
  have b := h2 r ⟨(le_max_right _ _).trans_lt hr, hr1⟩
  rw [connectedComponentIn_eq a, connectedComponentIn_eq b]

theorem target_antitone (d : MarkedD) (g : Geometry) {s t : ℝ≥0} (hst : s ≤ t) :
    targetComponent d g t ⊆ targetComponent d g s := by
  rcases target_cases d g t with ⟨⟨z, hz, hV⟩, ε, hε, h1⟩ | h
  swap
  · rw [h]; exact empty_subset _
  set V := targetComponent d g t
  have hsub : complementAt d g t ⊆ complementAt d g s :=
    diff_subset_diff_right (image_mono (Icc_subset_Icc_right hst))
  have hzV : z ∈ V := hV ▸ mem_connectedComponentIn hz
  have hVW : V ⊆ connectedComponentIn (complementAt d g s) z := by
    refine IsPreconnected.subset_connectedComponentIn (hV ▸ isPreconnected_connectedComponentIn) hzV ?_
    exact (hV ▸ connectedComponentIn_subset _ _ : V ⊆ complementAt d g t).trans hsub
  have hW : IsTargetComponent d g s (connectedComponentIn (complementAt d g s) z) :=
    ⟨⟨z, hsub hz, rfl⟩, ε, hε, fun r hr => hVW (h1 r hr)⟩
  have hex : ∃! U, IsTargetComponent d g s U := ⟨_, hW, fun U hU => target_unique hU hW⟩
  have he : targetComponent d g s = hex.exists.choose := dite_eq_left hex
  rw [he, target_unique hex.exists.choose_spec hW]
  exact hVW

theorem completeAt_mono (γ : ℝ) (d : MarkedD) (g : Geometry) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < duration γ d g) : completeAt γ d g s ≤ completeAt γ d g t := by
  obtain ⟨u, hu⟩ := lt_iSup_iff.1 ht
  have hu' : (t : ℝ) < quantumClock γ d g u := by
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe] at hu
    exact Real.lt_toNNReal_iff_coe_lt.1 hu
  exact csInf_le_csInf (OrderBot.bddBelow _) ⟨u, hu'⟩
    fun v (hv : (t : ℝ) < quantumClock γ d g v) => (NNReal.coe_le_coe.2 hst).trans_lt hv

theorem remaining_spec {γ : ℝ} {d : MarkedD} {g : Geometry} {t : ℝ≥0} {c : Component S05.D}
    (h : (pinchRun γ d g).remaining t = some c) :
    (t : ℝ≥0∞) < duration γ d g ∧
      c.chart = componentChart (targetComponent d g (completeAt γ d g t)) := by
  change (if (t : ℝ≥0∞) < duration γ d g then
    some (stateAt γ d g (completeAt γ d g t)) else none) = some c at h
  split_ifs at h with h1
  exact ⟨h1, by rw [← Option.some.inj h]; rfl⟩

theorem offspring_spec {γ : ℝ} {d : MarkedD} {g : Geometry} {n : ℕ} {c : PinchDisk S05.D}
    (h : (pinchRun γ d g).offspring n = some c) :
    ∃ s U, IsComp (complementAt d g s) U ∧ c.chart = componentChart U := by
  change (rawCut γ d g n).map (pinchChild γ d g) = some c at h
  obtain ⟨c', h1, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold rawCut at h1
  dsimp only at h1
  split_ifs at h1 with h2
  all_goals
    refine ⟨(birthTime d g (rationalPoint n)).toNNReal, bornRegion d g (rationalPoint n),
      ⟨rationalPoint n, connectedComponentIn_subset _ _ h2.2.2.1, rfl⟩, ?_⟩
    rw [← Option.some.inj h1]; rfl

/-- **The closure clauses**, for every parent disk, every tame branch and all
families of times; no stopping property is used. -/
theorem closureProperty_run (γ : ℝ) (d : MarkedD) {g : Geometry} (hg : Tame g) (S : ℕ → ℝ≥0) :
    ClosureProperty (pinchRun γ d g) S := by
  refine ⟨fun n c h => ?_, fun n c h => ?_, fun n m a b hnm ha hb => ?_⟩
  · rw [(remaining_spec h).2]
    exact selected_closure (good_target d hg _)
  · obtain ⟨s, U, hU, hc⟩ := offspring_spec h
    rw [hc]
    exact selected_closure (good_comp d hg s hU)
  · obtain ⟨-, ha⟩ := remaining_spec ha
    obtain ⟨ht, hb⟩ := remaining_spec hb
    unfold relativeChart
    rw [ha, hb]
    exact selected_relative (good_target d hg _) (good_target d hg _)
      (target_antitone d g (completeAt_mono γ d g hnm ht))

/-- **U4.5-closure**, p. 44. -/
theorem U4_5_closure_of (h1 : CriticalFK.S05.U4_4_exploration) :
    CriticalFK.S05.U4_5_closure := by
  refine ⟨ClosureFromTrace_of, fun γ hγ => ae_of_all _ fun z S _ => ?_⟩
  have := (h1.2.2 γ hγ).2.1
  exact (Measure.quasiMeasurePreserving_snd.ae (ae_tame h1 hγ)).mono
    fun p hp => closureProperty_run γ p.1 hp _

end CriticalFK.P103

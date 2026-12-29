import CriticalFK.P149PhysicalCharts

/-! Distinct canonical children have disjoint physical interiors. This is a
deterministic consequence of the first-exit component enumeration, not a
consequence of local injectivity of their charts. -/

noncomputable section
open Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P149
open S05 S07

theorem rawCut_component_data {γ : ℝ} {d : MarkedD} {g : Geometry}
    {n : ℕ} {c : PinchDisk S05.D} (hc : rawCut γ d g n = some c) :
    let q := rationalPoint n
    let s := birthTime d g q
    let U := bornRegion d g q
    s < ⊤ ∧ q ∈ U ∧ n = firstProbe U ∧
      U ≠ targetComponent d g s.toNNReal ∧ c.chart = componentChart U := by
  unfold rawCut at hc
  dsimp only at hc ⊢
  split_ifs at hc with h
  all_goals exact ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
    by rw [← Option.some.inj hc]⟩

theorem bornRegion_component {d : MarkedD} {g : Geometry} {q : ℂ}
    (hq : q ∈ bornRegion d g q) :
    IsComp (complementAt d g (birthTime d g q).toNNReal) (bornRegion d g q) :=
  ⟨q, connectedComponentIn_subset _ _ hq, rfl⟩

/-- Every point of a born component was still in the target component at
each strictly earlier capacity time. -/
theorem bornRegion_before {d : MarkedD} {g : Geometry} {q : ℂ}
    (hq : q ∈ bornRegion d g q) {s : ℝ≥0}
    (hs : s < (birthTime d g q).toNNReal) :
    bornRegion d g q ⊆ targetComponent d g s := by
  have hqs : q ∈ targetComponent d g s := by
    by_contra hn
    have hb : birthTime d g q ≤ s := iInf_le_of_le ⟨s, hn⟩ le_rfl
    have hle : (birthTime d g q).toNNReal ≤ s := by
      simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top hb
    exact hs.not_ge hle
  rcases P103.target_cases d g s with hT | hT
  · apply P112.comp_max hT.1 (P112.comp_conn (bornRegion_component hq))
      _ hq hqs
    exact (P112.comp_sub (bornRegion_component hq)).trans
      (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hs.le)))
  · simp only [hT, mem_empty_iff_false] at hqs

theorem bornRegion_off_target {d : MarkedD} {g : Geometry} {q : ℂ}
    (hq : q ∈ bornRegion d g q)
    (hne : bornRegion d g q ≠ targetComponent d g (birthTime d g q).toNNReal) :
    Disjoint (bornRegion d g q) (targetComponent d g (birthTime d g q).toNNReal) := by
  rcases P103.target_cases d g (birthTime d g q).toNNReal with hT | hT
  · exact disjoint_left.mpr fun _ hx hy =>
      hne (P112.comp_eq (bornRegion_component hq) hT.1 hx hy)
  · simp [hT]

/-- The rational first-probe rule removes duplicates even at equal birth
times. At different times, the later child was in the earlier target. -/
theorem rawCut_regions_disjoint {γ : ℝ} {d : MarkedD} {g : Geometry}
    {n m : ℕ} {c e : PinchDisk S05.D}
    (hc : rawCut γ d g n = some c) (he : rawCut γ d g m = some e) (hnm : n ≠ m) :
    Disjoint (bornRegion d g (rationalPoint n)) (bornRegion d g (rationalPoint m)) := by
  obtain ⟨_, hn, hni, hnT, _⟩ := rawCut_component_data hc
  obtain ⟨_, hm, hmi, hmT, _⟩ := rawCut_component_data he
  rcases lt_trichotomy (birthTime d g (rationalPoint n)).toNNReal
      (birthTime d g (rationalPoint m)).toNNReal with hlt | heq | hgt
  · exact (bornRegion_off_target hn hnT).mono_right (bornRegion_before hm hlt)
  · apply disjoint_left.mpr
    intro z hzn hzm
    have heqm : IsComp (complementAt d g (birthTime d g (rationalPoint n)).toNNReal)
        (bornRegion d g (rationalPoint m)) := heq.symm ▸ bornRegion_component hm
    have hU := P112.comp_eq (bornRegion_component hn) heqm hzn hzm
    exact hnm (hni.trans ((congrArg firstProbe hU).trans hmi.symm))
  · exact ((bornRegion_off_target hm hmT).mono_right (bornRegion_before hn hgt)).symm

theorem offspring_interior_disjoint {γ : ℝ} {p : CutSample} {n m : ℕ}
    {c e : PinchDisk S05.D}
    (hc : (cutReadout γ p).exploration.offspring n = some c)
    (he : (cutReadout γ p).exploration.offspring m = some e)
    (hC : Noncollapsed c.chart) (hE : Noncollapsed e.chart) (hnm : n ≠ m) :
    Disjoint (c.chart '' IGBlueprint.D) (e.chart '' IGBlueprint.D) := by
  change (rawCut γ p.1 p.2 n).map (pinchChild γ p.1 p.2) = some c at hc
  change (rawCut γ p.1 p.2 m).map (pinchChild γ p.1 p.2) = some e at he
  obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hc
  obtain ⟨e', he', rfl⟩ := Option.map_eq_some_iff.mp he
  have ec := (rawCut_component_data hc').2.2.2.2
  have ee := (rawCut_component_data he').2.2.2.2
  change Noncollapsed c'.chart at hC
  change Noncollapsed e'.chart at hE
  change Disjoint (c'.chart '' IGBlueprint.D) (e'.chart '' IGBlueprint.D)
  rw [ec] at hC ⊢
  rw [ee] at hE ⊢
  rw [(componentChart_genuine hC).2.image_eq, (componentChart_genuine hE).2.image_eq]
  exact rawCut_regions_disjoint hc' he' hnm

/-- A different child's entire closure, including its boundary, avoids the
open interior of this child. This is one of the GLOBAL fiber obligations. -/
theorem offspring_closure_disjoint {γ : ℝ} {p : CutSample} {n m : ℕ}
    {c e : PinchDisk S05.D}
    (hc : (cutReadout γ p).exploration.offspring n = some c)
    (he : (cutReadout γ p).exploration.offspring m = some e)
    (hC : Noncollapsed c.chart) (hE : Noncollapsed e.chart) (hnm : n ≠ m) :
    Disjoint (c.chart '' IGBlueprint.D) (e.chart '' closedBall (0 : ℂ) 1) := by
  rw [(noncollapsed_cht hE).img]
  exact (offspring_interior_disjoint hc he hC hE hnm).closure_right (noncollapsed_cht hC).uo

end CriticalFK.P149

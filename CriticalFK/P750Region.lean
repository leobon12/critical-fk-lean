import CriticalFK.P471CommonPrefix
import CriticalFK.P471PrefixClock

/-! P750: the domain cut off at the separation has the other target on its boundary. Before the
cut the two remaining domains are equal; after it the domain leaves the other target. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P750
open S05 S44 P471
variable {d d' : MarkedD} {g g' : Geometry}

/-- The cut read with the field of the parent instead of the dummy field. -/
theorem raw_geometric {n : ℕ} {ch : PinchDisk S05.D}
    (h : rawCut 2 (S07.geometricMarks d.1.2 d.2) g n = some ch) :
    ∃ x, rawCut 2 d g n = some x ∧ x.time = ch.time ∧ x.positive = ch.positive ∧
      P100.Cuts d g (rationalPoint n) ∧ ch.time = (birthTime d g (rationalPoint n)).toNNReal ∧
      ch.chart = componentChart (bornRegion d g (rationalPoint n)) := by
  obtain ⟨h1, h2, rfl⟩ := P100.raw_iff.1 h
  have eC : P100.Cuts (S07.geometricMarks d.1.2 d.2) = P100.Cuts d := P155.s_cuts d.1.1 (0, 0, 0)
  have eB : birthTime (S07.geometricMarks d.1.2 d.2) = birthTime d := P155.s_birth d.1.1 (0, 0, 0)
  have eR : bornRegion (S07.geometricMarks d.1.2 d.2) = bornRegion d := P155.s_region d.1.1 (0, 0, 0)
  rw [eC] at h1
  rw [eR] at h2
  refine ⟨_, P100.raw_iff.2 ⟨h1, h2, rfl⟩, ?_, ?_, h1, ?_, ?_⟩ <;> simp only [P100.recd, eB, eR]

theorem compl_eq (hx : d'.1.2 = d.1.2) {s t : ℝ≥0}
    (h : SameUntil d.1.2 d.2 d'.2 g g' s t) : complementAt d g s = complementAt d' g' t := by
  have e : ∀ (e : MarkedD) (k : Geometry), parentTrace e k =
      parentTrace (S07.geometricMarks e.1.2 e.2) k := fun e k => funext (geometric_trace e k)
  unfold complementAt
  rw [e d, e d', hx, sameUntil_trace h]

theorem sameUntil_restrict {x y y' : ℂ} {s t r : ℝ≥0} (h : SameUntil x y y' g g' s t) (hr : r ≤ s) :
    ∃ t', SameUntil x y y' g g' r t' := by
  obtain ⟨φ, hc, hm, h0, -, he⟩ := h
  have hsub : Icc (0 : ℝ≥0) r ⊆ Icc 0 s := Icc_subset_Icc_right hr
  exact ⟨φ r, φ, hc.mono hsub, hm.mono hsub, h0, rfl, fun u hu => he u (hu.trans hr)⟩

/-- Before the cut. -/
theorem region_before (hd : P112.Marks d) (hd' : P112.Marks d') (hx : d'.1.2 = d.1.2)
    (hg : P100.Fair g) (hg' : P103.Tame g') {q : ℂ} (hq : P100.Cuts d g q)
    (hcl : d'.2 ∈ closure (bornRegion d g q)) {r t : ℝ≥0} (hr : r < (birthTime d g q).toNNReal)
    (h : SameUntil d.1.2 d.2 d'.2 g g' r t) :
    ∃ ε > 0, IGBlueprint.D ∩ Metric.ball d'.2 ε ⊆ targetComponent d g r := by
  obtain ⟨ε, hε, hs⟩ := target_neighbourhood hd' hg' t
  obtain ⟨z, hz, hzd⟩ := Metric.mem_closure_iff.1 hcl ε hε
  have h1 := (P112.target_spec hd hg.1 r).1
  have h2 := (P112.target_spec hd' hg' t).1
  rw [← compl_eq hx h] at h2
  have e := P112.comp_eq h1 h2 (hq.early hd hg hr hz)
    (hs ⟨hq.sub hz, by rwa [Metric.mem_ball, dist_comm]⟩)
  exact ⟨ε, hε, e ▸ hs⟩

/-- From the cut on. -/
theorem region_after (hd : P112.Marks d) (hg : P103.Tame g) {q : ℂ} (hq : P100.Cuts d g q) {y : ℂ}
    (hcl : y ∈ closure (bornRegion d g q)) :
    ¬ ∃ ε > 0, IGBlueprint.D ∩ Metric.ball y ε ⊆ targetComponent d g (birthTime d g q).toNNReal := by
  rintro ⟨ε, hε, hs⟩
  obtain ⟨z, hz, hzd⟩ := Metric.mem_closure_iff.1 hcl ε hε
  exact hq.2.2.2 (P112.comp_eq hq.comp (P112.target_spec hd hg _).1 hz
    (hs ⟨hq.sub hz, by rwa [Metric.mem_ball, dist_comm]⟩))

theorem collar_of_near {U : Set ℂ} {y : ℂ} (hy : ‖y‖ = 1)
    (h : ∃ ε > 0, IGBlueprint.D ∩ Metric.ball y ε ⊆ U) : targetCollar U y := by
  obtain ⟨ε, hε, hs⟩ := h
  refine ⟨ε, hε, fun r hr => hs ⟨?_, ?_⟩⟩
  · rw [show IGBlueprint.D = Metric.ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff, norm_mul, hy, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ((le_max_left _ _).trans_lt hr.1)]
    exact hr.2
  · have h1 := (le_max_right _ _).trans_lt hr.1
    rw [Metric.mem_ball, dist_eq_norm, show (r : ℂ) * y - y = ((r - 1 : ℝ) : ℂ) * y by push_cast; ring,
      norm_mul, hy, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hr.2])]
    linarith

#print axioms region_before
#print axioms region_after
end CriticalFK.P750

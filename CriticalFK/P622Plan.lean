import CriticalFK.P622Data
import CriticalFK.P622
import CriticalFK.P622Rings

/-! Independent obligations for the punctured-chart to closed-record conversion. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P622
open ST3 (LoopCollection Loop Occurrence occurrenceLoop)
open S49

/-- Use `inner_ring_data`, `outer_ring_data`, and `outer_radius_zero`
(`P622Rings.lean`): both closed maps and the radius-zero fact are already proved.
Compose with the inverse of the rooted disk automorphism from `SideOf`;
`P607Charts.lean` and `P88` supply the disk automorphisms. The outer sphere
chart is inversion followed by the given dilation. Identify the Boolean
sides with `P495.sideDomains_twoSides`. -/
def Gap1 : Prop := ∀ v : ValidInput, Nonempty (ClosedCharts v)

/-- On the punctured disk use `chg_comp`, `SideOf.field`, `StateOf`, and the
field clauses in `ClosedCharts` (`P622Data.lean`). Remove the missing point
with `MoT.S15O1.field_unique` (MoT/S15O1.lean): a singleton is thin.
`MoT.S15O3.chg_neg` and the three regularity hypotheses give both Sobolev
bounds; `P65.recoordinate_chg` (P65Coordinates.lean) handles the finite
chart for the outer side. -/
def Gap2 : Prop := ∀ (v : ValidInput) (c : ClosedCharts v) (s : Bool)
  (N : ST3.Sphere ≃ₜ ST3.Sphere) (φ : ℂ → ℂ), ST2.IsMobius N →
  DifferentiableOn ℂ φ (Metric.ball 0 1) → InjOn φ (Metric.ball 0 1) →
  (∀ w ∈ Metric.ball (0 : ℂ) 1, S08.closureExtension (c.e s) w = N (pt (φ w))) →
  (pairDisk v s).1 = chg 2 quantumStrip (fun w => φ (S04.compactify w))
    (ST2.localField (ST2.QGamma 2) (ST2.recoordinate (ST2.QGamma 2) v.x.1 N))

/-- Push `SideOf.area` through the values in `ClosedCharts` (P622Data.lean),
then use `LoopHole.inner/outer` and `StateOf`. The omitted points have zero
area by `P53.criticalChaos_localMeasure` (P53Selector.lean). Use measurable
pushforwards and evaluation on the whole space to identify the side mass;
`v.total` gives its normalization, without using an `InteriorCut` witness. -/
def Gap3 : Prop := ∀ (v : ValidInput) (c : ClosedCharts v),
  v.q.1.2 = S08.sideArea (v.x, v.L, false) ∧
  ∀ s, ((pairDisk v s).2.1 : Measure ℂ).map (S08.closureExtension (c.e s)) =
    (v.x.2 : Measure ST3.Sphere).restrict (S08.sideDomain v.L s)

/-- Transport circle labels through the orientation-preserving rooted disk
maps in `SideOf.len`. Use `P613.label_covariant` (P613Labels.lean), the
circle-label identities in P91Circle.lean, and `LoopHole.match_len`.
The roots are fixed by `rootMap_one`; the phase identity in `ClosedCharts`
and periodicity remove the integer in `Int.fract`. Extend the prescribed
chart values to the circle by continuity. -/
def Gap4 : Prop := ∀ (v : ValidInput) (c : ClosedCharts v) (t : ℝ),
  S08.closureExtension (c.e false) (S04.boundaryLabel v.q.2.1.1.2.2 (-1) t) =
  S08.closureExtension (c.e true) (S04.boundaryLabel v.q.2.1.2.2.2 (-1) (v.q.2.2 - t))

/-- Compose occurrence equivalences from `SideOf.loops`, `LoopHole`, and
`SeenThrough` (S49Statements4.lean and S49DefsCut.lean). The old occurrences
avoid zero by `ValidInput.avoidsMark`, and their traces already lie in the
punctured domains specified by `LoopsThrough`. Use
`ClosedCharts.firstValues/secondValues` (P622Data.lean) for the trace equations;
subtype transport follows the pattern of `move_decoration` (P622Move.lean). -/
def Gap5 : Prop := ∀ (v : ValidInput) (c : ClosedCharts v) (s : Bool),
  S08.InteriorDecoration v.Γ (v.Δ s) (S08.sideDomain v.L s) (c.e s)

theorem E5_valid_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (h4 : Gap4) (h5 : Gap5) : S49.E5_valid := by
  intro r q Δ a x Γ L M hh ho hn hl hp hs hm ht ha hro hri hlf hls hav hr hrf hrs
  let v : ValidInput := ⟨r, q, Δ, a, x, Γ, L, M, hh, ho, hn, hl, hp, hs, hm, ht,
    ha, hro, hri, hlf, hls, hav, hr, hrf, hrs⟩
  obtain ⟨c⟩ := h1 v
  have cut (s : Bool) : S08.InteriorCut 2 (x, L, false) s (pairDisk v s) (c.e s) := by
    obtain ⟨N, φ, hN, hd, hi, him, he⟩ := c.chart s
    refine ⟨N, φ, hN, hd, hi, him, he, h2 v c s N φ hN hd hi he, ?_, (h3 v c).2 s⟩
    cases s
    · exact c.first.state
    · exact c.second.state
  obtain ⟨hpos, hv, hv1, hphase⟩ := valid_parameters v
  exact ⟨c.e, ⟨hpos, hv, hv1, hphase, (h3 v c).1, cut false, cut true,
    c.inj false, c.inj true, hlf, hls, h4 v c⟩, h5 v c false, h5 v c true⟩

#print axioms E5_valid_plan
end CriticalFK.P622

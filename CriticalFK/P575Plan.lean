import CriticalFK.P575PlanDefs

/-! P575: independent limit and finite-geometry obligations, with exact assemblies.
The zero/infinite arguments and all finite selections are proved in P575PlanDefs. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P575

/-- Joint stationarity of ALL passage readings, not just their main projection.
Telescope a bounded continuous test over logLevels; only the two endpoint
terms remain. Use P511.logLevels_card_inv_tendsto and P511.weak_unique
(P511Levels, P511Topology), with P574.liftFacts (P574Facts).
The reading commutes exactly with adding one to the sampled level. -/
def Gap1 : Prop :=
  ForArrays fun _ ν => ν.map shift = ν

/-- The selected aperture is nonempty and infinitely far from the base.
Use L10_12 core/absolute continuity, both states of the local-J1 windows,
and the exact Inside/last-outside/first-outside definitions in
I01DefsActual10Traces. L10_11 transfers the persistent label; P574Selection
identifies the measurable positive half. Couple with LQGMetric.exists_skData. -/
def Gap2 : Prop :=
  I01.L10_12_passages → I01.L10_11 →
  ForArrays fun _ ν => ∀ a, ∀ᵐ w ∂ν, S20.ExactlyOnePositive (w 0 a).main →
    (I01.passageOf (w 0 a)).crossingDistance = ∞ ∧
      (I01.passageOf (w 0 a)).transfer ≠ .none

/-- Dilation of the exterior margin, masked off the one-positive event.
Use the main DilationCoherent law from L10_12, the scale ratios of
P398Scales, and L10_11 persistence to identify the same aperture at adjacent
scales. Compare margin K with the two neighboring integer cutoff indices;
take their supremum. Both states of the crossing must be retained. -/
def Gap3 : Prop :=
  I01.L10_12_passages → I01.L10_11 →
  ForArrays fun c ν => ∀ a, ∀ᵐ w ∂ν,
    marginScore (w 1 a) = c.shellRatio * marginScore (w 0 a)

/-- Transfer zero exterior margin to finite far near-links with tight tolerance.
On a compact finite-core set choose K beyond M; a small margin supplies an
integer endpoint q, while the compact central windows bound the intervening
walls. Use P574Selection measurability, P574.weak_map (P574Topology), and
portmanteau with open enlargements; then let the compact-set error be epsilon. -/
def Gap4 : Prop :=
  I01.L10_12_passages → I01.L10_11 → I01.U10_3_ring →
    I01.ForPassages NearLinkBound

/-- Dilation of the finitely many seed and consumption distances on Guard.
Stabilize the aperture using the main coherent windows and compare the
unscaled original-slot distances in I01DefsActual10Passages at adjacent scales.
Use P398Scales for the denominator ratio. The guard is invariant under that
comparison; outside it both masked readings are zero. No first-index selection
is made here. -/
def Gap5 : Prop :=
  I01.L10_12_passages → I01.L10_11 → I01.U10_3_aperture_actual →
  ForArrays fun c ν => ∀ a q k, ∀ᵐ w ∂ν,
    helperScore q k (w 1 a) = c.shellRatio * helperScore q k (w 0 a)

/-- In a protected aperture, a zero-distance seed exists; if no earlier run
consumes nearby, the first such seed is available with zero offset and infinite
perimeter. Use P394 ring chunk bounds, P392 slot persistence, and the
PolygonState.after transfer table. Keep an arbitrary long original arc until
the chosen prescription, and pass its cyclic order to the limit. -/
def Gap6 : Prop :=
  I01.U10_3_helpers_actual → I01.L10_11 → I01.U10_3_ring → I01.L10_12_passages →
    I01.U10_3_aperture_actual →
  ForArrays fun _ ν => ∀ a, ∀ᵐ w ∂ν, Guard (w 0 a) →
    HelperDichotomy (selected (w 0 a)) →
    ∃ j, I01.nearHelper (selected (w 0 a)) = some j ∧
      (I01.interferingHelper (selected (w 0 a)) = none →
        ((selected (w 0 a)).helper j).available = true ∧
        ((selected (w 0 a)).helper j).offset.toReal = 0 ∧
        ((selected (w 0 a)).helper j).perimeter = ∞)

/-- Both starting depths of the first interfering run diverge.
Earlier prescriptions are far from the label by the scalar dichotomy; before
the first zero consumption, persistence leaves an arbitrarily long original
arc around it. Use P392 slots, P394 ring bounds, and U11_1_Separation with
the exact Charge.leftDepth/rightDepth formulas. This proves source depths only, independently of the ladder estimate. -/
def Gap7 : Prop :=
  I01.U10_3_helpers_actual → I01.L10_11 → I01.U10_3_ring →
    I01.U11_1_Separation → I01.L10_12_passages → I01.U10_3_aperture_actual →
  ForArrays fun _ ν => ∀ a, ∀ᵐ w ∂ν, Guard (w 0 a) →
    HelperDichotomy (selected (w 0 a)) →
    ∀ k, I01.interferingHelper (selected (w 0 a)) = some k →
      ∀ i, ((selected (w 0 a)).helper k).source i = ∞

/-- A zero-distance consumed slot gives a strict descending record at bounded
scaled error from the target depth. Use U11_1_Consumption (P669Consumption),
the original-slot order preserved by P392, and P394 ring chunk estimates.
The record is before the actual stopping time, as required by Charge.ladderError.
Transmission to a child is never counted as consumption. -/
def Gap8 : Prop :=
  I01.U10_3_helpers_actual → I01.L10_11 → I01.U10_3_ring →
    I01.U11_1_Consumption → I01.L10_12_passages → I01.U10_3_aperture_actual →
  ForArrays fun _ ν => ∀ a, ∀ᵐ w ∂ν, Guard (w 0 a) →
    HelperDichotomy (selected (w 0 a)) →
    ∀ k, I01.interferingHelper (selected (w 0 a)) = some k →
      ((selected (w 0 a)).helper k).ladder < ∞

theorem U10_3_aperture_actual_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4)
    (hMain : I01.L10_12_passages) (hSlots : I01.L10_11) (hRing : I01.U10_3_ring) :
    I01.U10_3_aperture_actual := by
  intro c buffers s interval hb hs hp φ ν hx a
  have := hx.2.1
  have hν := h1 c buffers s interval hb hs hp φ ν hx
  have hd := h3 hMain hSlots c buffers s interval hb hs hp φ ν hx a
  have hm := margin_alternative ν hs.1 hν a hd
  have ha := h2 hMain hSlots c buffers s interval hb hs hp φ ν hx a
  refine ⟨?_, h4 hMain hSlots hRing c buffers s interval hb hs hp φ ν hx a⟩
  change ∀ᵐ x ∂ν.map (fun w => I01.passageOf (w 0 a)), _
  apply (ae_map_iff (P574.measurable_passageOf.comp (measurable_base 0 a)).aemeasurable
    measurableSet_apertureConclusion).mpr
  filter_upwards [ha, hm] with w ha hm
  intro hpos
  exact ⟨(ha hpos).1, hm hpos, (ha hpos).2⟩

theorem U10_3_interference_actual_plan (h1 : Gap1) (h5 : Gap5) (h6 : Gap6)
    (h7 : Gap7) (h8 : Gap8) (hHelpers : I01.U10_3_helpers_actual)
    (hSlots : I01.L10_11) (hRing : I01.U10_3_ring) (hMain : I01.L10_12_passages)
    (hAperture : I01.U10_3_aperture_actual)
    (hSep : I01.U11_1_Separation) (hConsumption : I01.U11_1_Consumption) :
    I01.U10_3_interference_actual := by
  intro c buffers s interval hb hs hp φ ν hx a
  have := hx.2.1
  have hν := h1 c buffers s interval hb hs hp φ ν hx
  have hd := h5 hMain hSlots hAperture c buffers s interval hb hs hp φ ν hx a
  have hdict := helper_dichotomy ν hs.1 hν a hd
  have hnear := h6 hHelpers hSlots hRing hMain hAperture c buffers s interval hb hs hp φ ν hx a
  have hsource := h7 hHelpers hSlots hRing hSep hMain hAperture c buffers s interval hb hs hp φ ν hx a
  have hladder := h8 hHelpers hSlots hRing hConsumption hMain hAperture
    c buffers s interval hb hs hp φ ν hx a
  change ∀ᵐ x ∂ν.map (fun w => I01.passageOf (w 0 a)), _
  apply (ae_map_iff (P574.measurable_passageOf.comp (measurable_base 0 a)).aemeasurable
    measurableSet_interferenceConclusion).mpr
  filter_upwards [hdict, hnear, hsource, hladder] with w hd hn hs hl
  intro hpos hprotected hwall
  have hg : Guard (w 0 a) := ⟨hpos, hprotected, hwall⟩
  have hh := hd hg
  rcases hn hg hh with ⟨j, hj, hclean⟩
  cases he : I01.interferingHelper (selected (w 0 a)) with
  | none => exact Or.inl (accessible_of_selected _ hpos j hj he (hclean he))
  | some k => exact Or.inr (consumption_of_selected _ k he (hs hg hh k he) (hl hg hh k he))

end CriticalFK.P575

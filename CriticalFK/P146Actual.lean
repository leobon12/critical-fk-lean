import CriticalFK.P146Checks
import CriticalFK.P112Parent

/-! Deterministic noncollapse for actual component selectors. Rational post
times suffice once the physical trace is continuous and starts on the circle:
later target components lie inside earlier ones. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P146
open S05 S07

def physicalPrefix {p : CutSample}
    (hc : Continuous (parentTrace p.1 p.2)) (s : ℝ≥0) : C(unitInterval, ℂ) :=
  ⟨fun u => parentTrace p.1 p.2 (⟨u, u.2.1⟩ * s), hc.comp (by fun_prop)⟩

theorem range_physicalPrefix {p : CutSample}
    (hc : Continuous (parentTrace p.1 p.2)) (s : ℝ≥0) :
    range (physicalPrefix hc s) = parentTrace p.1 p.2 '' Icc 0 s := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨u, u.2.1⟩ * s, ⟨zero_le, ?_⟩, rfl⟩
    exact mul_le_of_le_one_left zero_le u.2.2
  · rintro ⟨t, ht, rfl⟩
    have h1 : (t / s : ℝ≥0) ≤ 1 := div_le_one_of_le₀ ht.2 zero_le
    refine ⟨⟨(t / s : ℝ≥0), (t / s : ℝ≥0).2, h1⟩, ?_⟩
    change parentTrace p.1 p.2 (t / s * s) = _
    by_cases hs : s = 0
    · have : t = 0 := le_antisymm (hs ▸ ht.2) zero_le
      simp [this]
    · rw [div_mul_cancel₀ _ hs]

theorem physical_component_noncollapsed {p : CutSample}
    (hc : Continuous (parentTrace p.1 p.2)) (h0 : ‖parentTrace p.1 p.2 0‖ = 1)
    {s : ℝ≥0} {U : Set ℂ} (hU : IsComp (complementAt p.1 p.2 s) U) :
    Noncollapsed (componentChart U) := by
  have h := P112.comp_chart (physicalPrefix hc s) (by
    change ‖parentTrace p.1 p.2 (0 * s)‖ = 1
    simpa using h0)
    (by rw [range_physicalPrefix]; exact hU)
  exact ⟨h.cont, h.diff, h.bij.injOn⟩

theorem actual_children_noncollapsed {γ : ℝ} {p : CutSample}
    (hc : Continuous (parentTrace p.1 p.2)) (h0 : ‖parentTrace p.1 p.2 0‖ = 1) :
    ∀ j c, (cutReadout γ p).exploration.offspring j = some c → Noncollapsed c.chart := by
  intro j c hj
  obtain ⟨s, U, hU, he⟩ := P103.offspring_spec hj
  rw [he]
  exact physical_component_noncollapsed hc h0 hU

theorem componentChart_empty : componentChart ∅ = fun _ => 0 := by
  apply dite_eq_right
  rintro ⟨f, hf, -⟩
  exact (hf.2.mapsTo (show (0 : ℂ) ∈ IGBlueprint.D by simp [IGBlueprint.D])).elim

/-- A genuine chart at a later time excludes the empty-target fallback at
every earlier surviving time. No continuity in quantum time is assumed. -/
theorem actual_post_noncollapsed_of_later {γ : ℝ} {p : CutSample}
    (hc : Continuous (parentTrace p.1 p.2)) (h0 : ‖parentTrace p.1 p.2 0‖ = 1)
    {s t : ℝ≥0} (hst : s ≤ t) {a b : Component S05.D}
    (ha : (cutReadout γ p).exploration.remaining s = some a)
    (hb : (cutReadout γ p).exploration.remaining t = some b)
    (hnb : Noncollapsed b.chart) : Noncollapsed a.chart := by
  obtain ⟨ht, eb⟩ := P103.remaining_spec hb
  have hs := (P103.remaining_spec ha).2
  have hne : (targetComponent p.1 p.2 (completeAt γ p.1 p.2 t)).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    rw [eb, hn, componentChart_empty] at hnb
    exact constant_not_noncollapsed 0 hnb
  have hsub := P103.target_antitone p.1 p.2 (P103.completeAt_mono γ p.1 p.2 hst ht)
  rcases P103.target_cases p.1 p.2 (completeAt γ p.1 p.2 s) with hU | he
  · rw [hs]
    exact physical_component_noncollapsed hc h0 hU.1
  · exact (hne.mono (he ▸ hsub)).ne_empty rfl |>.elim

/-- The uncountable post-time conclusion reduces to the countable rational
post-time checks, using the actual target component and its inverse clock. -/
theorem actual_posts_noncollapsed_of_rationals {γ : ℝ} {p : CutSample}
    (hc : Continuous (parentTrace p.1 p.2)) (h0 : ‖parentTrace p.1 p.2 0‖ = 1)
    (hr : ∀ q : ℚ, 0 ≤ q → ENNReal.ofReal (q : ℝ) < (cutReadout γ p).exploration.lifetime →
      ∀ c, (cutReadout γ p).exploration.remaining (Real.toNNReal q) = some c →
        Noncollapsed c.chart) :
    ∀ t c, (cutReadout γ p).exploration.remaining t = some c → Noncollapsed c.chart := by
  intro t c ht
  obtain ⟨htl, -⟩ := P103.remaining_spec ht
  obtain ⟨u, htu, hul⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htl
  have htu' : (t : ℝ) < u := by exact_mod_cast htu
  obtain ⟨q, htq, hqu⟩ := exists_rat_btwn htu'
  have hq0 : 0 ≤ (q : ℝ) := t.2.trans htq.le
  have hq : ENNReal.ofReal (q : ℝ) < duration γ p.1 p.2 := by
    refine lt_trans ?_ hul
    change (Real.toNNReal (q : ℝ) : ℝ≥0∞) < (u : ℝ≥0∞)
    exact ENNReal.coe_lt_coe.2
      ((Real.toNNReal_lt_iff_lt_coe hq0).2 hqu)
  have hqr : (Real.toNNReal (q : ℝ) : ℝ≥0∞) < duration γ p.1 p.2 := hq
  have hb : (cutReadout γ p).exploration.remaining (Real.toNNReal q) =
      some (stateAt γ p.1 p.2 (completeAt γ p.1 p.2 (Real.toNNReal q))) := by
    change (if (Real.toNNReal (q : ℝ) : ℝ≥0∞) < duration γ p.1 p.2 then _ else _) = _
    rw [ite_eq_left hqr]
  exact actual_post_noncollapsed_of_later hc h0
    (by exact_mod_cast htq.le.trans (Real.le_coe_toNNReal _)) ht hb
    (hr q (by exact_mod_cast hq0) hq _ hb)

#print axioms P112.comp_chart
#print axioms actual_children_noncollapsed
#print axioms actual_post_noncollapsed_of_later
#print axioms actual_posts_noncollapsed_of_rationals

end CriticalFK.P146

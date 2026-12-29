import CriticalFK.P471TimeChange
import CriticalFK.P471Sources
import CriticalFK.P471Tours

/-! A common stopped trace, with the corresponding domains and tour intervals. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44

structure CommonPrefix (d d' : MarkedD) (g g' : Geometry) (S : ℝ≥0) where
  time : ℝ≥0 → ℝ≥0
  cont : ContinuousOn time (Icc 0 S)
  mono : StrictMonoOn time (Icc 0 S)
  zero : time 0 = 0
  domains : ∀ r ≤ S, targetComponent d g r = targetComponent d' g' (time r)
  trace : ∀ r ≤ S, parentTrace d' g' (time r) = parentTrace d g r
  tours : ∀ r ≤ S, InTour g r ↔ InTour g' (time r)

variable {d d' : MarkedD} {g g' : Geometry} {S : ℝ≥0}

theorem CommonPrefix.inverse (H : CommonPrefix d d' g g' S) :
    ∃ K : CommonPrefix d' d g' g (H.time S),
      (∀ r ≤ S, K.time (H.time r) = r) ∧
      (∀ t ≤ H.time S, K.time t ≤ S ∧ H.time (K.time t) = t) := by
  obtain ⟨ψ, hc, hm, h0, -, hl, hr⟩ := prefix_inverse H.cont H.mono H.zero
  refine ⟨⟨ψ, hc, hm, h0, ?_, ?_, ?_⟩, hl, hr⟩
  · intro t ht
    have e := H.domains (ψ t) (hr t ht).1
    rw [(hr t ht).2] at e
    exact e.symm
  · intro t ht
    have e := H.trace (ψ t) (hr t ht).1
    rw [(hr t ht).2] at e
    exact e.symm
  · intro t ht
    have e := H.tours (ψ t) (hr t ht).1
    rw [(hr t ht).2] at e
    exact e.symm

theorem CommonPrefix.le_time (H : CommonPrefix d d' g g' S) {r : ℝ≥0} (hr : r ≤ S) :
    H.time r ≤ H.time S := H.mono.monotoneOn ⟨zero_le, hr⟩ ⟨zero_le, le_rfl⟩ hr

theorem CommonPrefix.pos_time (H : CommonPrefix d d' g g' S) {r : ℝ≥0} (hr : r ≤ S) :
    0 < H.time r ↔ 0 < r := by
  simpa only [H.zero] using H.mono.lt_iff_lt ⟨le_rfl, zero_le⟩ ⟨zero_le, hr⟩

theorem CommonPrefix.sources (H : CommonPrefix d d' g g' S)
    (hd : P112.Marks d) (hd' : P112.Marks d') (hg : P106.Gen g) (hg' : P106.Gen g')
    {r : ℝ≥0} (hr : r < S) :
    (stateAt 2 d g r).source = (stateAt 2 d' g' (H.time r)).source :=
  sources_along_domains hd hd' hg hg' H.cont H.mono H.domains hr

theorem geometric_trace (d : MarkedD) (g : Geometry) (r : ℝ≥0) :
    parentTrace d g r = parentTrace (S07.geometricMarks d.1.2 d.2) g r := by
  exact congrFun (congrFun (P155.s_trace
    (S07.geometricMarks d.1.2 d.2).1.1 d.1.1) g) r

/-- Target agreement gives the data used by both the clock and the surface readouts. -/
theorem commonPrefix_of_sameUntil (hd : P112.Marks d) (hd' : P112.Marks d')
    (hx : d'.1.2 = d.1.2) (hg : P103.Tame g) (hg' : P103.Tame g') {T : ℝ≥0}
    (h : SameUntil d.1.2 d.2 d'.2 g g' S T)
    (hcol : targetCollar (targetComponent d g S) d'.2) :
    ∃ H : CommonPrefix d d' g g' S, H.time S = T := by
  obtain ⟨φ, hc, hm, h0, hs, he⟩ := h
  have hsub {r : ℝ≥0} (hr : r ≤ S) : Icc (0 : ℝ≥0) r ⊆ Icc 0 S :=
    Icc_subset_Icc_right hr
  refine ⟨⟨φ, hc, hm, h0, ?_, ?_, fun r hr => (he r hr).2⟩, hs⟩
  · intro r hr
    rw [geometric_target d, geometric_target d', hx]
    apply sameUntil_domain hd (hx ▸ hd') hg hg'
      ⟨φ, hc.mono (hsub hr), hm.mono (hsub hr), h0, rfl,
        fun u hu => he u (hu.trans hr)⟩
    obtain ⟨ε, hε, hcol⟩ := hcol
    refine ⟨ε, hε, fun q hq => ?_⟩
    rw [← geometric_target]
    exact P103.target_antitone d g hr (hcol q hq)
  · intro r hr
    rw [geometric_trace d, geometric_trace d', hx]
    exact (he r hr).1

#print axioms commonPrefix_of_sameUntil
end CriticalFK.P471

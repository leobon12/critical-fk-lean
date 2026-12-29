import CriticalFK.P471CommonPrefix
import CriticalFK.P471Births
import CriticalFK.P100Match

/-! The recovered quantum clock agrees on a common geometric prefix. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44

variable {d d' : MarkedD} {g g' : Geometry} {S : ℝ≥0}

/-- A cut has the same index, surface and perimeter in the common prefix. -/
theorem CommonPrefix.raw (H : CommonPrefix d d' g g' S)
    (hd : P112.Marks d) (hg : P100.Fair g) (hf : d'.1.1 = d.1.1)
    {γ : ℝ} {n : ℕ} {c : PinchDisk S05.D} (hcut : rawCut γ d g n = some c)
    (hc : c.time ≤ S) :
    ∃ c', rawCut γ d' g' n = some c' ∧ c'.time = H.time c.time ∧
      c'.perimeter = c.perimeter ∧ c'.disk = c.disk ∧ c'.root = c.root ∧
      c'.chart = c.chart := by
  obtain ⟨hq, hn, rfl⟩ := P100.raw_iff.1 hcut
  change (birthTime d g (rationalPoint n)).toNNReal ≤ S at hc
  have hb := birth_along_domains hd hg H.cont H.mono H.zero H.domains hq hc
  have hr := region_along_domains hd hg H.cont H.mono H.zero H.domains H.trace hq hc
  have hq' := cuts_along_domains hd hg H.cont H.mono H.zero H.domains H.trace hq hc
  refine ⟨P100.recd γ d' g' (rationalPoint n), P100.raw_iff.2 ⟨hq', ?_, rfl⟩, ?_⟩
  · rwa [hr]
  · dsimp only [P100.recd]
    rw [hb, ENNReal.toNNReal_coe, hr, hf, H.trace _ hc]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The positive sign also agrees, as it records the end of a tour. -/
theorem CommonPrefix.raw_positive (H : CommonPrefix d d' g g' S)
    (hd : P112.Marks d) (hg : Toured g) (hg' : Toured g') (hf : d'.1.1 = d.1.1)
    {γ : ℝ} {n : ℕ} {c : PinchDisk S05.D} (hcut : rawCut γ d g n = some c)
    (hc : c.time ≤ S) (hp : c.positive = true) :
    ∃ c', rawCut γ d' g' n = some c' ∧ c'.positive = true ∧
      c'.time = H.time c.time ∧ c'.perimeter = c.perimeter := by
  obtain ⟨c', hc', ht, hl, -⟩ := H.raw hd hg.fair hf hcut hc
  refine ⟨c', hc', ?_, ht, hl⟩
  have hp0 : isPositiveBirth g c.time := by
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hcut
    exact of_decide_eq_true hp
  have hp1 := positive_along_prefix hg hg' H.cont H.mono H.tours hc hp0
  rw [← ht] at hp1
  obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hc'
  exact decide_eq_true hp1

theorem CommonPrefix.window_forward (H : CommonPrefix d d' g g' S)
    (hd : P112.Marks d) (hg : Toured g) (hg' : Toured g') (hf : d'.1.1 = d.1.1)
    {γ ε : ℝ} {r : ℝ≥0} (hr : r ≤ S) {n : ℕ}
    (hn : ∃ c, rawCut γ d g n = some c ∧ c.positive = true ∧ InWindow 0 r ε (2 * ε) c) :
    ∃ c', rawCut γ d' g' n = some c' ∧ c'.positive = true ∧
      InWindow 0 (H.time r) ε (2 * ε) c' := by
  obtain ⟨c, hc, hp, htime, hlen⟩ := hn
  obtain ⟨c', hc', hp', ht, hl⟩ := H.raw_positive hd hg hg' hf hc (htime.2.trans hr) hp
  refine ⟨c', hc', hp', ?_, hl ▸ hlen⟩
  rw [ht]
  exact ⟨(H.pos_time (htime.2.trans hr)).2 htime.1,
    H.mono.monotoneOn ⟨zero_le, htime.2.trans hr⟩ ⟨zero_le, hr⟩ htime.2⟩

/-- The actual finite-window counts are equal, even before proving their finiteness. -/
theorem CommonPrefix.positive_counts (H : CommonPrefix d d' g g' S)
    (hd : P112.Marks d) (hd' : P112.Marks d')
    (hg : Toured g) (hg' : Toured g') (hf : d'.1.1 = d.1.1)
    (γ ε : ℝ) {r : ℝ≥0} (hr : r ≤ S) :
    S05.positiveCount (rawCut γ d g) 0 r ε =
      S05.positiveCount (rawCut γ d' g') 0 (H.time r) ε := by
  obtain ⟨K, hl, -⟩ := H.inverse
  unfold S05.positiveCount
  congr 2
  ext n
  constructor
  · exact H.window_forward hd hg hg' hf hr
  · intro hn
    have hback := K.window_forward hd' hg' hg hf.symm (H.le_time hr) hn
    rwa [hl r hr] at hback

/-- The two branches have exactly the same quantum time on every common prefix. -/
theorem CommonPrefix.clock (H : CommonPrefix d d' g g' S)
    (hd : P112.Marks d) (hd' : P112.Marks d')
    (hg : Toured g) (hg' : Toured g') (hf : d'.1.1 = d.1.1)
    (γ : ℝ) {r : ℝ≥0} (hr : r ≤ S) :
    quantumClock γ d g r = quantumClock γ d' g' (H.time r) := by
  unfold quantumClock recoveredClock
  congr 1
  funext n
  rw [H.positive_counts hd hd' hg hg' hf γ _ hr]

#print axioms CommonPrefix.clock
end CriticalFK.P471

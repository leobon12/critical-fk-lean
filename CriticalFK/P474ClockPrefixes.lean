import CriticalFK.P474Births
import CriticalFK.P474Tours

/-! Equality of recovered quantum clocks on a common geometric prefix. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

structure ClockPrefix (d e : S05.MarkedD) (g h : S05.Geometry)
    (s : ℝ≥0) (φ : ℝ≥0 → ℝ≥0) : Prop where
  marks : P112.Marks d
  marks' : P112.Marks e
  tame : P103.Tame g
  tame' : P103.Tame h
  ends : EndpointRegular g
  ends' : EndpointRegular h
  disk : d.1.1 = e.1.1
  cont : ContinuousOn φ (Icc 0 s)
  mono : StrictMonoOn φ (Icc 0 s)
  zero : φ 0 = 0
  trace : ∀ r ≤ s, S05.parentTrace e h (φ r) = S05.parentTrace d g r
  target : ∀ r ≤ s, S05.targetComponent d g r = S05.targetComponent e h (φ r)
  tours : ∀ r ≤ s, S44.InTour g r ↔ S44.InTour h (φ r)

namespace ClockPrefix
variable {d e : S05.MarkedD} {g h : S05.Geometry}
  {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0} (H : ClockPrefix d e g h s φ)
include H

theorem restrict {r : ℝ≥0} (hr : r ≤ s) : ClockPrefix d e g h r φ where
  marks := H.marks
  marks' := H.marks'
  tame := H.tame
  tame' := H.tame'
  ends := H.ends
  ends' := H.ends'
  disk := H.disk
  cont := H.cont.mono (Icc_subset_Icc_right hr)
  mono := H.mono.mono (Icc_subset_Icc_right hr)
  zero := H.zero
  trace a ha := H.trace a (ha.trans hr)
  target a ha := H.target a (ha.trans hr)
  tours a ha := H.tours a (ha.trans hr)

theorem compl (r : ℝ≥0) (hr : r ≤ s) :
    S05.complementAt d g r = S05.complementAt e h (φ r) :=
  (complement_prefix H.cont H.mono H.zero H.trace hr).symm

theorem birth {q : ℂ} (hq : P100.Cuts d g q)
    (hb : (S05.birthTime d g q).toNNReal ≤ s) :
    S05.birthTime e h q = φ (S05.birthTime d g q).toNNReal :=
  birth_prefix H.marks H.tame H.cont H.mono H.zero H.target hq hb

theorem region {q : ℂ} (hq : P100.Cuts d g q)
    (hb : (S05.birthTime d g q).toNNReal ≤ s) :
    S05.bornRegion d g q = S05.bornRegion e h q :=
  born_prefix H.marks H.tame H.cont H.mono H.zero H.target H.compl hq hb

theorem raw_values {γ : ℝ} {n : ℕ} {ch : S05.PinchDisk S05.D}
    (hn : S05.rawCut γ d g n = some ch) (hs : ch.time ≤ s) :
    ∃ ch', S05.rawCut γ e h n = some ch' ∧
      ch'.time = φ ch.time ∧ ch'.chart = ch.chart ∧
      ch'.perimeter = ch.perimeter ∧ ch'.positive = ch.positive := by
  obtain ⟨hq, hi, rfl⟩ := P100.raw_iff.1 hn
  change (S05.birthTime d g (S05.rationalPoint n)).toNNReal ≤ s at hs
  have et := H.birth hq hs
  have eU := H.region hq hs
  refine ⟨P100.recd γ e h (S05.rationalPoint n), P100.raw_iff.2
    ⟨cuts_prefix H.marks H.tame H.cont H.mono H.zero H.target H.compl hq hs,
      ?_, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [← eU]; exact hi
  · change (S05.birthTime e h _).toNNReal = _
    rw [et, ENNReal.toNNReal_coe]; rfl
  · exact congrArg S05.componentChart eU.symm
  · change ((S05.pulledDisk γ e.1.1
        (S05.componentChart (S05.bornRegion e h _))).2.2 univ).toReal = _
    rw [← H.disk, ← eU]; rfl
  · change decide (S05.isPositiveBirth h (S05.birthTime e h _).toNNReal) = _
    rw [et, ENNReal.toNNReal_coe]
    exact decide_eq_decide.2 (positiveBirth_prefix H.ends H.ends'
      H.cont H.mono H.zero H.tours hs).symm

/-- Every cut on the second prefix has a preimage on the first prefix. -/
theorem raw_back {γ : ℝ} {n : ℕ} {ch' : S05.PinchDisk S05.D}
    (hn : S05.rawCut γ e h n = some ch') (hs : ch'.time ≤ φ s) :
    ∃ ch, S05.rawCut γ d g n = some ch ∧ ch.time ≤ s := by
  obtain ⟨hq, hi, rfl⟩ := P100.raw_iff.1 hn
  let b := (S05.birthTime e h (S05.rationalPoint n)).toNNReal
  change b ≤ φ s at hs
  have hb : b ∈ φ '' Icc 0 s := by
    rw [prefix_image H.cont H.mono H.zero le_rfl]
    exact ⟨zero_le, hs⟩
  obtain ⟨r, hr, her⟩ := hb
  have et : S05.birthTime d g (S05.rationalPoint n) = r := by
    apply birth_eq_of_first_exit
    · rw [H.target r hr.2, her]
      exact cut_off_target H.marks' H.tame' hq
    · intro u hu
      rw [H.target u (hu.le.trans hr.2)]
      apply mem_target_before_birth
      rw [← ENNReal.coe_toNNReal hq.2.1.ne]
      apply ENNReal.coe_lt_coe.2
      change φ u < b
      rw [← her]
      exact H.mono ⟨zero_le, hu.le.trans hr.2⟩ hr hu
  have eU : S05.bornRegion d g (S05.rationalPoint n) =
      S05.bornRegion e h (S05.rationalPoint n) := by
    unfold S05.bornRegion
    rw [et, ENNReal.toNNReal_coe, H.compl r hr.2, her]
  have hq0 : P100.Cuts d g (S05.rationalPoint n) := by
    refine ⟨hq.1, ?_, ?_, ?_⟩
    · rw [et]; exact ENNReal.coe_lt_top
    · rw [eU]; exact hq.2.2.1
    · rw [eU, et, ENNReal.toNNReal_coe, H.target r hr.2, her]
      exact hq.2.2.2
  refine ⟨P100.recd γ d g (S05.rationalPoint n),
    P100.raw_iff.2 ⟨hq0, ?_, rfl⟩, ?_⟩
  · rw [eU]; exact hi
  · change (S05.birthTime d g _).toNNReal ≤ s
    rw [et, ENNReal.toNNReal_coe]; exact hr.2

theorem window_iff {γ : ℝ} {n : ℕ} (ε : ℝ) :
    (∃ ch, S05.rawCut γ d g n = some ch ∧ ch.positive = true ∧
      S05.InWindow 0 s ε (2 * ε) ch) ↔
    (∃ ch, S05.rawCut γ e h n = some ch ∧ ch.positive = true ∧
      S05.InWindow 0 (φ s) ε (2 * ε) ch) := by
  constructor
  · rintro ⟨ch, hn, hp, ht, hl⟩
    obtain ⟨ch', hn', et, _, el, ep⟩ := H.raw_values hn ht.2
    refine ⟨ch', hn', ep.trans hp, ?_, ?_⟩
    · rw [et]
      exact ⟨H.zero ▸ H.mono ⟨zero_le, zero_le⟩ ⟨zero_le, ht.2⟩ ht.1,
        H.mono.monotoneOn ⟨zero_le, ht.2⟩ ⟨zero_le, le_rfl⟩ ht.2⟩
    · rwa [el]
  · rintro ⟨ch', hn', hp, ht, hl⟩
    obtain ⟨ch, hn, hs⟩ := H.raw_back hn' ht.2
    obtain ⟨ch'', hn'', et, _, el, ep⟩ := H.raw_values hn hs
    have he : ch'' = ch' := Option.some.inj (hn''.symm.trans hn')
    subst ch''
    refine ⟨ch, hn, ep.symm.trans hp, ⟨?_, hs⟩, ?_⟩
    · have h0 : φ 0 < φ ch.time := by rw [H.zero, ← et]; exact ht.1
      exact (H.mono.lt_iff_lt ⟨zero_le, zero_le⟩ ⟨zero_le, hs⟩).1 h0
    · rwa [← el]

theorem positiveCount (γ ε : ℝ) :
    S05.positiveCount (S05.rawCut γ d g) 0 s ε =
      S05.positiveCount (S05.rawCut γ e h) 0 (φ s) ε := by
  unfold S05.positiveCount
  congr 1
  apply congrArg Set.ncard
  ext n
  exact H.window_iff ε

theorem quantumClock (γ : ℝ) :
    S05.quantumClock γ d g s = S05.quantumClock γ e h (φ s) := by
  unfold S05.quantumClock S05.recoveredClock
  congr 1
  funext n
  rw [H.positiveCount]

end ClockPrefix
end CriticalFK.P474

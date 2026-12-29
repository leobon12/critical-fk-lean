import CriticalFK.P471PrefixClock
import CriticalFK.P470Same
import CriticalFK.P472Start

/-! P754, part 1: a common prefix keeps every datum of a cut which `MatchedJumps` reads, the side included. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P754
open S05 S44 P471

variable {d d' : MarkedD} {g g' : Geometry} {S : ℝ≥0}

/-- What is known of almost every exploration. -/
structure Real (d : MarkedD) (g : Geometry) : Prop where
  marks : P112.Marks d
  tour : ∃ h, IsTour h g ∧ P470.Lps h

theorem Real.fine (h : Real d g) : P100.Fine2 g := by
  obtain ⟨k, hk, -⟩ := h.tour; exact hk.fine

theorem Real.toured (h : Real d g) : Toured g := by
  obtain ⟨k, hk, -⟩ := h.tour; exact toured_of_isTour hk

theorem cht_id : P112.Cht IGBlueprint.D id := by
  refine ⟨continuousOn_id, differentiableOn_id, ?_, ?_⟩
  · rw [show IGBlueprint.D = Metric.ball (0 : ℂ) 1 from P104.ball_eq]; exact bijOn_id _
  · rw [image_id, P112.closureD]

/-- A common prefix is a link by the identity. -/
theorem par_of_prefix (H : CommonPrefix d d' g g' S) (h : Real d g) (h' : Real d' g')
    (hf : d'.1.1 = d.1.1) (hS : 0 < S) :
    P470.Par id H.time d d' g g' 0 S (H.time S) := by
  have hle : ∀ {s : ℝ≥0}, (s : ℝ≥0∞) < S → s ≤ S := fun hs => (ENNReal.coe_lt_coe.1 hs).le
  refine ⟨h.marks, h'.marks, h.fine, h'.fine, ?_, by exact_mod_cast hS, H.zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [P472.target_start h.marks h.fine.gen]; exact cht_id
  · exact fun s t _ hst ht => H.mono ⟨zero_le, hst.le.trans (hle ht)⟩ ⟨zero_le, hle ht⟩ hst
  · exact fun s _ hs => ENNReal.coe_lt_coe.2
      (H.mono ⟨zero_le, hle hs⟩ ⟨zero_le, le_rfl⟩ (ENNReal.coe_lt_coe.1 hs))
  · intro s' hs'
    obtain ⟨K, -, hr⟩ := H.inverse
    have hs := ENNReal.coe_lt_coe.1 hs'
    obtain ⟨h1, h2⟩ := hr s' hs.le
    refine ⟨K.time s', zero_le, ENNReal.coe_lt_coe.2 (h1.lt_of_ne fun e => ?_), h2⟩
    rw [e] at h2; exact hs.ne h2.symm
  · exact fun s _ hs => (H.trace s (hle hs)).symm
  · exact fun s _ hs => by rw [image_id]; exact H.domains s (hle hs)
  · exact fun s _ hs => H.tours s (hle hs)
  · rw [MoT.chg_id, hf]

/-- **A cut before the end of a common prefix is a cut of the other exploration, with the same index, side, sign and perimeter.** -/
theorem carry (H : CommonPrefix d d' g g' S) (h : Real d g) (h' : Real d' g')
    (hf : d'.1.1 = d.1.1) {n : ℕ} {c : PinchDisk S05.D} (hcut : rawCut 2 d g n = some c)
    (hc : c.time < S) :
    ∃ c', rawCut 2 d' g' n = some c' ∧ c'.time = H.time c.time ∧
      c'.perimeter = c.perimeter ∧ c'.side = c.side ∧ c'.positive = c.positive := by
  obtain ⟨c', hc', ht, hl, -⟩ := H.raw h.marks h.toured.fair hf hcut hc.le
  refine ⟨c', hc', ht, hl, ?_, ?_⟩
  · obtain ⟨k, hk, L⟩ := h.tour
    obtain ⟨k', hk', L'⟩ := h'.tour
    obtain ⟨hq, -, rfl⟩ := P100.raw_iff.1 hcut
    obtain ⟨hq', -, rfl⟩ := P100.raw_iff.1 hc'
    have P := par_of_prefix H h h' hf (zero_le.trans_lt hc)
    have hb : birthTime d g (rationalPoint n) =
        ((birthTime d g (rationalPoint n)).toNNReal : ℝ≥0∞) :=
      (ENNReal.coe_toNNReal hq.2.1.ne).symm
    have hb' := birth_along_domains h.marks h.toured.fair H.cont H.mono H.zero H.domains hq
      (show (birthTime d g (rationalPoint n)).toNNReal ≤ S from hc.le)
    exact (P470.link_side P hk L hk' L' (fun ⟨_, _, _, _, k⟩ => not_lt_zero k.1) (z := rationalPoint n)
      hq hq' (P114.Off.pos h.marks h.fine.gen ⟨hq.2.2.1, hq.2.2.2⟩) (ENNReal.coe_lt_coe.2 hc) hb hb').symm
  · have key : isPositiveBirth g c.time ↔ isPositiveBirth g' c'.time := by
      rw [ht]
      refine ⟨positive_along_prefix h.toured h'.toured H.cont H.mono H.tours hc.le, fun k => ?_⟩
      obtain ⟨K, hl, -⟩ := H.inverse
      have := positive_along_prefix h'.toured h.toured K.cont K.mono K.tours (H.le_time hc.le) k
      rwa [hl _ hc.le] at this
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hcut
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hc'
    exact decide_eq_decide.2 key.symm

#print axioms carry
end CriticalFK.P754

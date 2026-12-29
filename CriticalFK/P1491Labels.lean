import CriticalFK.P1491Close
import CriticalFK.P1172Plan

/-! P1491: the estimate for the LABELS of the frontiers of one disk in the frame of its fan (`LabelFine`), which is used for the clause
`labels` of `P1491.Traced`. Definitions and monotonicity only. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1491
open I01 S48 S03 P660

/-- The number of the side of the frontier which begins at the vertex of an occurrence: `S48.occSlot`, read in the list of slots. On the left side
the target comes first, on the right side the active slot is the last one. -/
def occNumber (f : S08.SlotFrame) (o : F14.Occurrence) : ℕ :=
  match o.side with
  | .left => (f.target :: f.left)[o.height]?.getD 0
  | .right => (f.right ++ [f.active])[o.height]?.getD 0

example : occNumber (frameAt [10,11,12,13,14,15] 3 0) ⟨.left, 0⟩ = 10 ∧ occNumber (frameAt [10,11,12,13,14,15] 3 0) ⟨.left, 1⟩ = 15 ∧
    occNumber (frameAt [10,11,12,13,14,15] 3 0) ⟨.right, 0⟩ = 11 ∧ occNumber (frameAt [10,11,12,13,14,15] 3 0) ⟨.right, 2⟩ = 13 := by decide

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : S48.TreeSpace Ω}

/-- **All labels of the root exploration, up to `ε` before its lifetime, lie at the place of their limit label** (state before or after a jump). -/
def LabelFine (Φ : FanSpace T Z) : Extra Z := fun _ ε x F z => ∃ c, capFan F.cap x.2 [] = some c ∧
  ∀ (i : ℕ) st (o : F14.Occurrence), stateOf (seeded F.cap x.2) c i = some st →
    (i : ℝ) ≤ ((Φ.path z []).1.toReal - ε) * F05.peelingTime x.1.1 → o.Valid st.frame.lengths.left st.frame.lengths.right →
    ∃ (t : ℝ≥0) (post : Bool) (h : ℝ), (t : ℝ≥0∞) < (Φ.path z []).1 ∧ (post = false → 0 < t) ∧ 0 ≤ h ∧
      h ≤ S09.stateHeight (Φ.path z []) (S08.continuumSide o.side) t post ∧ |(i : ℝ) / F05.peelingTime x.1.1 - t| < ε ∧
      |(o.height : ℝ) / x.1.1 - h| < ε ∧
      |(st.frame.lengths.get o.side : ℝ) / x.1.1 - S09.stateHeight (Φ.path z []) (S08.continuumSide o.side) t post| < ε ∧
      ∀ s, sideNumber s = occNumber st.frame o → ∀ p ∈ P1172.sideCell _ s,
        dist (F.place p) (OnePoint.some (S09.Bstate (T.branch (Φ.node z [])) (S08.continuumSide o.side) t post h)) < ε

theorem labelFine_mono {Φ : FanSpace T Z} {d D : ℕ} {ε δ : ℝ} (h : δ ≤ ε) {x : FanInput} {F : Frame x.1} {z : Z} (hx : 0 < x.1.1)
    (H : LabelFine Φ D δ x F z) : LabelFine Φ d ε x F z := by
  obtain ⟨c, hc, H⟩ := H
  refine ⟨c, hc, fun i st o hi hle ho => ?_⟩
  have h0 : 0 ≤ F05.peelingTime (x.1.1 : ℝ) := by unfold F05.peelingTime; positivity
  obtain ⟨t, post, u, h1, h2, h3, h4, h5, h6, h7, h8⟩ := H i st o hi (hle.trans (by gcongr)) ho
  exact ⟨t, post, u, h1, h2, h3, h4, h5.trans_le h, h6.trans_le h, h7.trans_le h, fun s hs p hp => (h8 s hs p hp).trans_le h⟩

/-- The estimates of `P1172` and the labels, in the SAME frame. -/
def Both (Φ : FanSpace T Z) : Extra Z := fun d ε x F z =>
  P660.FineAt P1172.DartFine Φ (P1172.modulus Φ) d ε x F z ∧ LabelFine Φ d ε x F z

end CriticalFK.P1491

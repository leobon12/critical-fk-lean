import CriticalFK.P2037Solid
import CriticalFK.P970
import CriticalFK.P971Final
import CriticalFK.P474ListIncrements
import CriticalFK.P474PlanDefs

/-! P2037, part 3 (deterministic): two branches with one common raw prefix have the same trunk, side increments, jumps and pieces up to every quantum time before
the end of the prefix (`agree_of_prefix`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2037
open S05 (rawCut quantumClock completeAt duration MarkedD Geometry PinchDisk)
open S07 P474

/-- The disk which is cut off at the time q on the side σ. -/
def pieceB (b : CriticalBranch) (σ : S07.Side) (q : ℝ≥0) : Set ℂ :=
  match jumpComponent b q σ with
  | none => ∅
  | some c => c.chart '' Metric.ball 0 1

/-- Up to the time H the two branches are the same, with lengths up to a constant. -/
def AgreeB (b d : CriticalBranch) (H : ℝ≥0) : Prop :=
  ∀ q ≤ H, b.exploration.geometry.trunk q = d.exploration.geometry.trunk q ∧
    ∀ σ, sidePath (branchPath b) σ q - sidePath (branchPath b) σ 0 = sidePath (branchPath d) σ q - sidePath (branchPath d) σ 0 ∧
      (0 < q → sideJump (branchPath b) σ q = sideJump (branchPath d) σ q ∧ pieceB b σ q = pieceB d σ q)

theorem pieceB_of {b : CriticalBranch} (hM : MatchedJumps b) {n : ℕ} {c : PinchDisk S05.D} (hc : b.exploration.offspring n = some c) {σ : S07.Side}
    (hs : c.side = toBool σ) : pieceB b σ c.time = c.chart '' Metric.ball 0 1 := by
  obtain ⟨a, h1, h2, -⟩ := hM.1 n c hc
  obtain rfl : a = σ := P230.toBool_inj (h1.trans hs)
  obtain ⟨c', h3⟩ := P229.component_some hM h2
  obtain ⟨n', h4, h5, h6⟩ := P229.component_mem h3
  obtain rfl : n' = n := (hM.2 _ h2).unique ⟨c', h4, h5, h6⟩ ⟨c, hc, rfl, hs⟩
  obtain rfl : c' = c := Option.some.inj (h4.symm.trans hc)
  unfold pieceB; rw [h3]

/-- All disks of b until H are disks of d. -/
def TwinB (b d : CriticalBranch) (H : ℝ≥0) : Prop :=
  ∀ n ch, b.exploration.offspring n = some ch → ch.time ≤ H →
    ∃ dh, d.exploration.offspring n = some dh ∧ dh.time = ch.time ∧
      dh.side = ch.side ∧ dh.perimeter = ch.perimeter ∧ dh.positive = ch.positive ∧ dh.chart = ch.chart

theorem TwinB.old {b d : CriticalBranch} {H : ℝ≥0} (h : TwinB b d H) : SameOffspringBefore b d H := fun n ch hn ht => by
  obtain ⟨dh, a1, a2, a3, a4, a5, -⟩ := h n ch hn ht
  exact ⟨dh, a1, a2, a3, a4, a5⟩

theorem TwinB.piece {b d : CriticalBranch} {H q : ℝ≥0} (h : TwinB b d H) (h' : TwinB d b H) (hd : MatchedJumps d) (hb : MatchedJumps b) (hq : q ≤ H)
    (σ : S07.Side) : pieceB b σ q = pieceB d σ q := by
  have key : ∀ {b d : CriticalBranch}, TwinB b d H → MatchedJumps d → ∀ c, jumpComponent b q σ = some c → pieceB d σ q = c.chart '' Metric.ball 0 1 := by
    intro b d h hd c hc
    obtain ⟨n, h1, h2, h3⟩ := P229.component_mem hc
    obtain ⟨dh, a1, a2, a3, -, -, a6⟩ := h n c h1 (h2 ▸ hq)
    rw [← a6, ← pieceB_of hd a1 (a3.trans h3), a2, h2]
  cases h1 : jumpComponent b q σ with
  | some c => rw [key h hd c h1]; unfold pieceB; rw [h1]
  | none =>
    cases h2 : jumpComponent d q σ with
    | some c => rw [key h' hb c h2]; unfold pieceB; rw [h2]
    | none => unfold pieceB; rw [h1, h2]

theorem agree_of_twin {b d : CriticalBranch} {H : ℝ≥0} (hb : MatchedJumps b) (hd : MatchedJumps d) (rb : P229.PathRecovery (branchPath b))
    (rd : P229.PathRecovery (branchPath d)) (hbH : (H : ℝ≥0∞) < b.exploration.lifetime) (hdH : (H : ℝ≥0∞) < d.exploration.lifetime)
    (h : TwinB b d H) (h' : TwinB d b H) (ht : ∀ q ≤ H, b.exploration.geometry.trunk q = d.exploration.geometry.trunk q) : AgreeB b d H := by
  intro q hq
  have hi := increments_of_offspring hb hd rb rd hbH hdH h.old h'.old hq
  refine ⟨ht q hq, fun σ => ⟨?_, fun h0 => ⟨matched_jumps_eq hb hd hbH hdH h.old h'.old ⟨h0, hq⟩ σ, h.piece h' hd hb hq σ⟩⟩⟩
  cases σ
  · exact congrArg Prod.fst hi
  · exact congrArg Prod.snd hi

variable {d e : MarkedD} {g h : Geometry} {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0}

/-- **A common prefix.** -/
theorem agree_of_prefix (P : ClockPrefix d e g h s φ) (hs : d.1 = e.1) (S : Solid (d, g)) (S' : Solid (e, h)) {K K' : HField}
    (hK : S44.IsTour K g) (hK' : S44.IsTour K' h) {H : ℝ≥0} (hH : (H : ℝ) < quantumClock 2 d g s) :
    (H : ℝ≥0∞) < duration 2 e h ∧ AgreeB (cutReadout 2 (d, g)) (cutReadout 2 (e, h)) H := by
  have hM := S.fine.matched
  have hM' := S'.fine.matched
  have g0 : g.full 0 = 0 := S.fine.fair.2
  have h0 : h.full 0 = 0 := S'.fine.fair.2
  have hlt : ∀ {q : ℝ≥0}, q ≤ H → (q : ℝ) < quantumClock 2 d g s := fun hq => (NNReal.coe_le_coe.2 hq).trans_lt hH
  have hd : (H : ℝ≥0∞) < duration 2 d g := by
    refine lt_of_lt_of_le ?_ (le_iSup (fun s => ENNReal.ofReal (quantumClock 2 d g s)) s)
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe]
    exact Real.lt_toNNReal_iff_coe_lt.2 hH
  have he : (H : ℝ≥0∞) < duration 2 e h := P.other_lifetime 2 hH
  have fwd : ∀ n ch, (cutReadout 2 (d, g)).exploration.offspring n = some ch → completeAt 2 d g ch.time ≤ s →
      ∃ dh, (cutReadout 2 (e, h)).exploration.offspring n = some dh ∧ dh.time = ch.time ∧
        dh.side = ch.side ∧ dh.perimeter = ch.perimeter ∧ dh.positive = ch.positive ∧ dh.chart = ch.chart := by
    intro n ch hn ht
    obtain ⟨dh, a1, a2, a3, -, -, a6, a7⟩ := P.offspring_values g0 h0 S.key hM hn ht
    exact ⟨dh, a1, a2, (P929.offspring_side_plan P970.Gap1_of P971.Gap2_of P hs hK hK' S.key hM hn a1 ht).symm, a6, a7, a3⟩
  have t1 : TwinB (cutReadout 2 (d, g)) (cutReadout 2 (e, h)) H := fun n ch hn ht => fwd n ch hn (P.complete_le 2 (hlt ht))
  have t2 : TwinB (cutReadout 2 (e, h)) (cutReadout 2 (d, g)) H := by
    intro n ch hn ht
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 e h n).map (S05.pinchChild 2 e h) = some ch from hn)
    have hb : completeAt 2 e h (quantumClock 2 e h x.time).toNNReal = x.time := S'.back n x hx
    have ht' : (quantumClock 2 e h x.time).toNNReal ≤ H := ht
    have hle : x.time ≤ φ s := by
      rw [← hb, ← P.complete 2 (hlt ht')]
      exact P.mono.monotoneOn ⟨zero_le, P.complete_le 2 (hlt ht')⟩ ⟨zero_le, le_rfl⟩ (P.complete_le 2 (hlt ht'))
    obtain ⟨y, hy, hys⟩ := P.raw_back hx hle
    have hy' : (cutReadout 2 (d, g)).exploration.offspring n = some (S05.pinchChild 2 d g y) := by
      show (rawCut 2 d g n).map _ = _; rw [hy]; rfl
    have hyc : completeAt 2 d g (S05.pinchChild 2 d g y).time ≤ s := (S.back n y hy).le.trans hys
    obtain ⟨dh, a1, a2, a3, a4, a5, a6⟩ := fwd n _ hy' hyc
    obtain rfl : dh = S05.pinchChild 2 e h x := Option.some.inj (a1.symm.trans hn)
    exact ⟨_, hy', a2.symm, a3.symm, a4.symm, a5.symm, a6.symm⟩
  exact ⟨he, agree_of_twin hM hM' S.recov S'.recov hd he t1 t2 fun q hq => P.trunk 2 (hlt hq)⟩

end CriticalFK.P2037

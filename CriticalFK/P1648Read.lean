import CriticalFK.P1648Places
import CriticalFK.P1648New
import CriticalFK.P1646
import CriticalFK.P865Labels

/-! P1648: what the four interfaces created by ring slices are, as lists. One sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1648
open I01 S08 S03 P965 P873 P872 P865 P1514

variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks}

theorem port_read {i k : ℕ} {b : Bool} {r} (hi : (mosaicRequests h)[i]? = some r) : chartInterface x P h m (i, b, k) =
    ((if b then (readMosaicPiece x P (mosaicRequests h) m i r).outputs else (readMosaicPiece x P (mosaicRequests h) m i r).inputs)[k]?).getD [] := by
  simp only [chartInterface, pieces_get, pieceAt, hi, Option.map_some]

theorem interface_zip {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) (lo hi : ℕ) (b : Bool) :
    r.interface lo hi b = ((r.interface lo hi b).map Prod.fst).zipIdx := by
  unfold RingPanel.interface; rw [List.zipIdx_map_fst]

/-- Slices of the central ring. -/
theorem central_read {i : ℕ} {a b} (hi : (mosaicRequests h)[i]? = some (.central a b))
    (hv : (readMosaicPiece x P (mosaicRequests h) m i (.central a b)).Valid P (mosaicRequests h) m) {pair}
    (hp : embeddedCut (markedLoop x) = some pair) :
    let lo := ⌊(palmBlue x : ℝ) * mosaicTime m a⌋₊
    let hi := ⌊(palmBlue x : ℝ) * mosaicTime m b⌋₊
    lo < hi ∧ hi ≤ palmBlue x ∧ chartInterface x P h m (i, true, 0) = (arc pair.1.boundary id lo hi).zipIdx ∧
      chartInterface x P h m (i, true, 1) = (arc pair.2.boundary (fun r => (palmRed x - r) % palmRed x)
        (innerBefore (centralPanel x) lo) (innerBefore (centralPanel x) hi)).zipIdx ∧
      ∀ k, chartInterface x P h m (i, true, k + 2) = [] := by
  intro lo hi'
  have h1 := hv.2.2.2
  rw [request_eq] at h1
  obtain ⟨-, -, -, -, -, -, h2, h3⟩ := h1
  have h2 : lo < hi' := h2
  have h3 : hi' ≤ palmBlue x := h3
  obtain ⟨h4, h5⟩ := (P1646.Gap5_of.1 x pair hp).1 lo hi' h2.le h3
  refine ⟨h2, h3, ?_, ?_, fun k => ?_⟩
  · rw [port_read hi]; exact (interface_zip _ _ _ _).trans (congrArg List.zipIdx h4)
  · rw [port_read hi]; exact (interface_zip _ _ _ _).trans (congrArg List.zipIdx h5)
  · rw [port_read hi]; rfl

/-- Slices of the ring of a designated face jump. -/
theorem face_read {i : ℕ} {r} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
    (hv : (readMosaicPiece x P (mosaicRequests h) m i r).Valid P (mosaicRequests h) m) :
    ∃ z e s runs, jumpAt x P h m r.address i z e ∧ (designatedStep x P (mosaicRequests h) m r.address i).isSome ∧ e.step = .face s runs ∧
      let lo := ⌊(runs.length : ℝ) * (cuts m r).1⌋₊
      let hi := ⌊(runs.length : ℝ) * (cuts m r).2⌋₊
      lo < hi ∧ hi ≤ runs.length ∧
      (∃ ρ, ρ ∉ e.after.disk.boundary ∧ chartInterface x P h m (i, true, 0) =
        ((((if s = .left then List.range' lo (hi - lo) else List.range' (runs.length - hi) (hi - lo)).map
          fun r => if r = 0 then ρ else e.after.disk.boundary[r - 1]?.getD 0).zipIdx).filter fun q => q.1 ∈ e.after.disk.boundary)) ∧
      chartInterface x P h m (i, true, 1) = (arc e.child.boundary (fun r => (runs.sum - r) % runs.sum)
        (if s = .left then innerBefore (facePanel x.2.1 z e) lo else runs.sum - innerBefore (facePanel x.2.1 z e) hi)
        (if s = .left then innerBefore (facePanel x.2.1 z e) hi else runs.sum - innerBefore (facePanel x.2.1 z e) lo)).zipIdx ∧
      ∀ k, chartInterface x P h m (i, true, k + 2) = [] := by
  have hj := (ring_jump hr).1
  obtain ⟨z, e, h1, h2, h3, h4⟩ := jump_before hi hj hv
  obtain ⟨c, e', z', s, runs, h5, h6, -, -, -, h7, h8, h9, -⟩ := ring_read hr hv
  cases h2.symm.trans h6
  obtain ⟨o1, o2⟩ := ring_outer hr hv h2 h7
  have hd := (jump_first hj hi hv).1
  have hb : requestStep x P (mosaicRequests h) m r.address (.beforeJump i) = (readMosaicPiece x P (mosaicRequests h) m i r).first := by
    simp [requestStep, hd]
  refine ⟨z, e, s, runs, ⟨by rw [hb]; exact h1, by rw [hb]; exact h2⟩, by simp [hd], h7, ?_⟩
  intro lo hi'
  rw [o1, o2] at h8
  rw [o2] at h9
  obtain ⟨⟨ρ, h10, h11⟩, -, -⟩ := P1646.Gap5_of.2 x r.address _ z e s runs h1 h2 h7
  obtain ⟨h12, h13⟩ := h11 lo hi' h8.le h9
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv.2.2.1
  have hw' : w = e.after := by
    obtain ⟨-, e2, he2, ht⟩ := jump_step hi hj hv
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr
    all_goals
      simp only [readMosaicPiece] at hw h4
      split at hw
      · simp at hw
      · next q hq =>
        simp only [hq] at h4
        simp only [Option.some.injEq] at hw
        rw [← hw]
        simp only [List.cons.injEq, and_true] at h4
        rw [h4]
  subst hw'
  have hP : (readMosaicPiece x P (mosaicRequests h) m i r).panel = facePanel x.2.1 z e := by
    unfold MosaicPiece.panel
    rw [request_eq]
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr
    all_goals simp only [h3, h4, List.head?_cons]
  have ho : (readMosaicPiece x P (mosaicRequests h) m i r).outputs =
      [((facePanel x.2.1 z e).interface lo hi' true).filter (fun a => a.1 ∈ e.after.disk.boundary), (facePanel x.2.1 z e).interface lo hi' false] := by
    unfold MosaicPiece.outputs
    rw [request_eq, hP, o1, o2]
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr
    all_goals simp only [hw]; rfl
  refine ⟨h8, h9, ⟨ρ, h10, ?_⟩, ?_, fun k => ?_⟩
  · rw [port_read hi, ← h12, ← interface_zip]; simp only [if_true, ho]; rfl
  · rw [port_read hi]
    simp only [if_true, ho]
    rw [show ∀ (a b : List (ℕ × ℕ)), ([a, b][1]?).getD [] = b from fun _ _ => rfl, interface_zip, h13]
    split_ifs <;> rfl
  · rw [port_read hi]; simp only [if_true, ho]; rfl

end CriticalFK.P1648

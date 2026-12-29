import CriticalFK.P2128Way
import CriticalFK.P2128Bridge
import CriticalFK.P2128Face
import CriticalFK.P2128Raw
import CriticalFK.P2138Steps
import CriticalFK.P2127Scene

/-! P2128: two sweeps with the same raw word are two runs with the same word (`sweep_way`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2128
open I01 S03 S08 P490 P656 P659 P2127 P872

section one
variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {p : MosaicPiece x} {j : ℕ} {a : S12.Address} {t u : MosaicTime}

/-- The sides which the steps i, i+1, ... of a sweep take off. -/
def rest (p : MosaicPiece x) (i : ℕ) : List (TutteSide (ST1.representative x.2.1.1.1)) :=
  (((List.finRange p.events.length).map fun i : Fin p.events.length => P2046.stepSides (p.eventBefore i) (p.events.get i) (facePanel x.2.1)).drop i).flatten

theorem rest_zero (hr : p.request = .sweep a t u) : rest p 0 = p.sides := by rw [P2138.sweep_join hr]; rfl
theorem rest_end {i : ℕ} (hi : p.events.length ≤ i) : rest p i = [] := by
  unfold rest
  rw [List.drop_eq_nil_of_le (by simpa using hi)]; rfl
theorem rest_step {i : ℕ} {z e} (H : P2138.Step p a i z e) : rest p i = P2046.stepSides (some z) e (facePanel x.2.1) ++ rest p (i+1) := by
  obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 H.event
  unfold rest
  rw [List.drop_eq_getElem_cons (by simpa using h2), List.flatten_cons]
  congr 1
  simp [H.before, h3]

theorem step_good (hb : x.2.2.2 = false) {i : ℕ} {z e} (H : P2138.Step p a i z e) : Go x.2.1 z e ∧ Good z :=
  ⟨⟨(P1291.state_good hb H.state).1, H.valid⟩, ⟨(P1291.state_good hb H.state).1, H.valid.1⟩⟩

theorem step_next (H : P2138.Step p a i z e) : mosaicState x a (p.first + (i+1)) = some e.after := by
  obtain ⟨c, hc⟩ := P1118.caller_of_trace H.trace
  obtain ⟨z', -, -, -, -, h4⟩ := step_data hc H.trace
  exact h4
end one

section two
variable {x x' : PalmSample} {P P' : ℝ} {h h' : ℕ} {m m' : MosaicMarks} {p : MosaicPiece x} {p' : MosaicPiece x'} {j j' : ℕ} {a a' : S12.Address} {t u t' u' : MosaicTime}

theorem step_adv (hb : x.2.2.2 = false) (hb' : x'.2.2.2 = false) (ha : addressBlue a = addressBlue a') {i z e z' e'} (H : P2138.Step p a i z e) (H' : P2138.Step p' a' i z' e')
    (hd : eventDecoration e = eventDecoration e') :
    Adv z e.after z' e'.after (P2046.stepSides (some z) e (facePanel x.2.1)) (P2046.stepSides (some z') e' (facePanel x'.2.1)) := by
  have G := (step_good hb H).1
  have G' := (step_good hb' H').1
  have h1 : e.step = e'.step := congrArg (fun d => d.2.1) hd
  have h2 : e.child.filling = e'.child.filling := congrArg (fun d => d.2.2) hd
  have h3 : z.disk.blue = z'.disk.blue := by rw [state_blue H.state, state_blue H'.state, ha]
  cases hs : e.step with
  | bridge s l =>
    obtain ⟨φ, C⟩ := child_of G.child G'.child G.child_inj G'.child_inj h2 (by
      rw [(P595.event_blue G.ev).2, (P595.event_blue G'.ev).2, ← h1, h3])
    exact bridge_adv G G' C hs (h1 ▸ hs)
  | face s runs =>
    obtain ⟨φ, C⟩ := child_of G.child G'.child G.child_inj G'.child_inj h2 (by
      rw [(P595.event_blue G.ev).2, (P595.event_blue G'.ev).2, ← h1, h3])
    exact face_adv G G' C h3 hs (h1 ▸ hs)

/-- **Two sweeps with the same word.** -/
theorem sweep_way (hb : x.2.2.2 = false) (hb' : x'.2.2.2 = false) (ha : addressBlue a = addressBlue a')
    (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u)) (hp' : p' = readMosaicPiece x' P' (mosaicRequests h') m' j' (.sweep a' t' u'))
    (hd : p.events.map eventDecoration = p'.events.map eventDecoration) (h0 : 0 < p.events.length) (hl : p.events.length = p.last - p.first) (hl' : p'.events.length = p'.last - p'.first)
    {z w z' w'} (hz : p.before = some z) (hw : p.after = some w) (hz' : p'.before = some z') (hw' : p'.after = some w') : Way z z' w w' p.sides p'.sides := by
  have hn : p.events.length = p'.events.length := by simpa using congrArg List.length hd
  have before {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {p : MosaicPiece x} {j : ℕ} {a : S12.Address} {t u : MosaicTime}
      (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u)) : p.before = mosaicState x a p.first ∧ p.after = mosaicState x a p.last ∧ p.request = .sweep a t u := by
    subst hp; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨b1, b2, b3⟩ := before hp
  obtain ⟨b1', b2', b3'⟩ := before hp'
  have key : ∀ k i, k + i = p.events.length → 0 < k → ∀ y y', mosaicState x a (p.first + i) = some y → mosaicState x' a' (p'.first + i) = some y' →
      Way y y' w w' (rest p i) (rest p' i) := by
    intro k
    induction k with
    | zero => intro i _ h; exact absurd h (lt_irrefl _)
    | succ k ih =>
      intro i hi _ y y' hy hy'
      have hi1 : i < p.events.length := by omega
      have he := List.getElem?_eq_getElem hi1
      have he' := List.getElem?_eq_getElem (hn ▸ hi1 : i < p'.events.length)
      obtain ⟨z₁, H⟩ := P2138.step_of hp he
      obtain ⟨z₁', H'⟩ := P2138.step_of hp' he'
      obtain rfl := Option.some.inj (hy.symm.trans H.state)
      obtain rfl := Option.some.inj (hy'.symm.trans H'.state)
      have hdi : eventDecoration p.events[i] = eventDecoration (p'.events[i]'(hn ▸ hi1)) := by
        have := congrArg (fun l => l[i]?) hd
        simpa [he, he'] using this
      obtain ⟨G, G1⟩ := step_good hb H
      obtain ⟨G', G1'⟩ := step_good hb' H'
      rw [rest_step H, rest_step H']
      refine .step G1 G1' G.split.after G'.split.after (applySlot_target H.valid.2.2.1) (step_adv hb hb' ha H H' hdi) ?_
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [rest_end (by omega), rest_end (by omega)]
        have e1 : w = p.events[i].after := Option.some.inj (hw.symm.trans (by rw [b2, ← step_next H]; congr 1; omega))
        have e2 : w' = (p'.events[i]'(hn ▸ hi1)).after := Option.some.inj (hw'.symm.trans (by rw [b2', ← step_next H']; congr 1; omega))
        subst e1 e2
        exact .stop ⟨G.after, H.valid.2.1⟩ ⟨G'.after, H'.valid.2.1⟩
      · exact ih (i+1) (by omega) hk _ _ (step_next H) (step_next H')
  rw [← rest_zero b3, ← rest_zero b3']
  exact key _ 0 rfl h0 _ _ (b1 ▸ hz) (b1' ▸ hz')
end two
end CriticalFK.P2128
#print axioms CriticalFK.P2128.sweep_way

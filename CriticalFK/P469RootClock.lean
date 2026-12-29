import CriticalFK.P469SeamMatch
import CriticalFK.P469Pair

/-! The critical bank clock and the canonical labels of the first beads. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44 MoT.S13V

def initialList (s : Side) (x : Duo) : CutData := cutList s s.opp x (line x.2)

theorem cutList_spec {s t : Side} {x : Duo} {c : Curve}
    (h : ∃ d : CutData, d.Of 2 half (walls (sideOf s)) (Cut.raw (x.1, c)) ∧ Numbered t d) :
    (cutList s t x c).Of 2 half (walls (sideOf s)) (Cut.raw (x.1, c)) ∧
      Numbered t (cutList s t x c) := by
  rw [cutList, dite_eq_left h]
  exact h.choose_spec

theorem initialList_spec {x : Duo}
    (h : ∀ s, GoodNode s 0 ⟨0, x, id⟩) :
    IsCut 2 (Cut.raw (x.1, line x.2)) (fun s => initialList s x) ∧
      ∀ s, Numbered s.opp (initialList s x) := by
  have hs (s : Side) := cutList_spec (by simpa [nodeLine] using (h s).old)
  exact ⟨fun s => (hs s).1, fun s => (hs s).2⟩

theorem bead_single (s : Side) (x : Duo) (k : ℕ) :
    bead s x [k] = ((initialList s x).out k).map
      (fun p => ⟨p.1, (p.2, psiIn ((initialList s x).piece k) x.2),
        ((initialList s x).piece k).F⟩) := by
  simp [bead, Node.piece, nodeLine, initialList]

theorem trunkLen_initialList (s : Side) (x : Duo) :
    trunkLen s x = chainLen 2 s.opp (initialList s x).out := by
  unfold trunkLen chainLen
  apply tsum_congr
  intro k
  rw [bead_single]
  cases (initialList s x).out k <;> rfl

theorem initialList_lst {x : Duo} (h : ∀ s, GoodNode s 0 ⟨0, x, id⟩) (s : Side) :
    P291.Lst (x.1, line x.2) s (initialList s x) := by
  have hg : GoodCut 2 (x.1, line x.2) := by simpa [nodeLine] using (h s).cut
  have hd := (initialList_spec h).1
  have hM := (hg.2.2.2 _ hd).2
  exact P291.lst ⟨hg.1, hg.2.1⟩
    (hM.null 0 0 x.1 _ (P291.raw_zero (x.1, line x.2))) (hd s)

theorem initial_clocks {x : Duo} (h : ∀ s, GoodNode s 0 ⟨0, x, id⟩)
    (hF : trunkLen .left x < ⊤) :
    (∀ s, ContinuousOn (seamClock (initialList s x) s) (Icc 0 1) ∧
      StrictMonoOn (seamClock (initialList s x) s) (Icc 0 1) ∧
      seamClock (initialList s x) s 0 = 0 ∧
      seamClock (initialList s x) s 1 = (trunkLen s x).toReal) ∧
    EqOn (seamClock (initialList .left x) .left)
      (seamClock (initialList .right x) .right) (Icc 0 1) := by
  have hg : GoodCut 2 (x.1, line x.2) := by simpa [nodeLine] using (h .left).cut
  simpa only [← trunkLen_initialList] using
    goodCut_clocks hg (initialList_spec h).1 ((trunkLen_initialList .left x) ▸ hF)

theorem initial_start {x : Duo} {s : Side} {k : ℕ}
    (h : ∀ s, GoodNode s 0 ⟨0, x, id⟩)
    (hC : S42.Canonical (nestLens s x))
    (hk : ((initialList s x).out k).isSome) :
    seamClock (initialList s x) s (((initialList s x).piece k).a s.opp) =
      (nestLens s x).start [k] := by
  obtain ⟨⟨l, g⟩, he⟩ := Option.isSome_iff_exists.1 hk
  have hn : nestLens s x [k] = some (l, ((len 2 s g).toReal, (len 2 s.opp g).toReal)) := by
    simp [nestLens, bead_single, he]
  have hl : lab (initialList s x).out k = l := by simp [lab, he]
  have hc : l = S42.trunkBefore ((nestLens s x).row []) k := (hC.2 [] k _ hn).1
  rw [seamClock_start (initialList_lst h s) hk,
    ← ((initialList_spec h).2 s k hk).2.1, hl,
    hc, S42.Nest.start, S42.Nest.start, zero_add]

theorem chainStart_le_chainLen (r : RawChain HField) (s : Side) (k : ℕ) :
    chainStart 2 r s k ≤ chainLen 2 s r := by
  apply ENNReal.tsum_le_tsum
  intro j
  by_cases hj : (r j).isSome
  · obtain ⟨⟨l, g⟩, he⟩ := Option.isSome_iff_exists.1 hj
    simp only [he, Option.elim_some, fieldAt_eq he]
    split_ifs <;> simp
  · simp only [hj, Bool.false_eq_true, false_and, ite_false]
    exact bot_le

theorem initial_end {x : Duo} {s : Side} {k : ℕ}
    (h : ∀ s, GoodNode s 0 ⟨0, x, id⟩)
    (hC : S42.Canonical (nestLens s x)) (hF : trunkLen s x < ⊤)
    (hk : ((initialList s x).out k).isSome) :
    seamClock (initialList s x) s (((initialList s x).piece k).b s.opp) =
      (nestLens s x).start [k] + (len 2 s.opp (fieldAt (initialList s x).out k)).toReal := by
  have hf : chainLen 2 s.opp (initialList s x).out < ⊤ := (trunkLen_initialList s x) ▸ hF
  have ha := (chainStart_le_chainLen (initialList s x).out s.opp k).trans_lt hf
  have hb : len 2 s.opp (fieldAt (initialList s x).out k) < ⊤ := by
    obtain ⟨⟨l, g⟩, he⟩ := Option.isSome_iff_exists.1 hk
    have heq : ((initialList s x).out k).elim 0 (fun p => len 2 s.opp p.2) =
        len 2 s.opp (fieldAt (initialList s x).out k) := by
      rw [he, fieldAt_eq he]; rfl
    have hb := ENNReal.le_tsum (f := fun j => ((initialList s x).out j).elim 0
      (fun p => len 2 s.opp p.2)) k
    rw [heq] at hb
    exact hb.trans_lt hf
  rw [seamClock, timeMass_end (initialList_lst h s) hk, ENNReal.toReal_add ha.ne hb.ne,
    ← seamClock_start (initialList_lst h s) hk, initial_start h hC hk]

/-- The deterministic bank-clock construction applies almost surely to the root cut. -/
theorem ae_initial_clocks (hB : Q14_beads) (hF : Q14_family) (h12 : S42.Q12_pair) :
    ∀ᵐ x ∂duoLaw,
      (∀ s, ContinuousOn (seamClock (initialList s x) s) (Icc 0 1) ∧
        StrictMonoOn (seamClock (initialList s x) s) (Icc 0 1) ∧
        seamClock (initialList s x) s 0 = 0 ∧
        seamClock (initialList s x) s 1 = (trunkLen s x).toReal) ∧
      EqOn (seamClock (initialList .left x) .left)
        (seamClock (initialList .right x) .right) (Icc 0 1) := by
  obtain ⟨V, -, hV⟩ := nest_pair_clock hF h12
  filter_upwards [hB.1, hV] with x hx hv
  have hg : ∀ s, GoodNode s 0 ⟨0, x, id⟩ := fun s => hx s [] _ rfl
  exact initial_clocks hg (ENNReal.toReal_pos_iff.1 hv.1).2

end CriticalFK.P469

#print axioms CriticalFK.P469.ae_initial_clocks
#print axioms CriticalFK.P469.initial_start
#print axioms CriticalFK.P469.initial_end

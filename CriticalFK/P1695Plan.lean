import CriticalFK.P1695Same
import CriticalFK.P1695Main
import CriticalFK.P1692Parts

/-! P1695: plan for `Gap6'`, the repaired text of `P560.Gap6`: first node of a named branch.

The route of a named caller e is read backwards from its stop (`chain_unique`, compiled): the last piece is the entry of the terminal, whose route is in
the cut; each sweep in front of it repeats its increments from the axes; between two sweeps there is a mark, where the route is continuous, or a
designated jump, whose size and side are the same in both runs. That equal times come from the text of the chart is proved (`same_times`, `one_jump` in
`P1695Same`). Open pieces: the chain of ONE run (`Gap1`), the jumps (`Gap3` with `Gap2` for the side of a bridge, `Gap4`), the source (`Gap5`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1695
open I01 S08 P1153 P1163 P560

/-- The chain of one repaired run. The caller e has one terminal, with the time s and the entry number (b, ι) of the cut, the same for all runs of the chart.
The times converge; the sweeps, the stop and the route after the stop are as in `Chain`; sign and direction are those of the mode of the entry.
Idea: times: `P1160.end_of`, `P1160.end_life`, `P1692.jump_end`; a mark goes to its value (`Run'.marks`), which is no jump time, not 0, not the
lifetime (`Tame`). Which symbols can stand at the ends: `P1692.sweep_not_jump` and `Separate`. Sweep: its path is the word of the window
(`P1693`: `sweep_word`, `elapsed_eq`), so in the limit the increments of the route (J1 convergence at continuity points, then right continuity). Cover: outside
of the sweeps and before the stop a step is designated or cuts off a tiny disk (`Tiling`, premise by `P1696.holds_ev`), but jumps are dense
(`P1693.dense_infinite`, `P1696.window_cut`); so there is no gap, and a terminal exists since no end is the lifetime. Tail: `Continuation`, `P1696.entry_tail`,
`P1696.term_spot`. Signs: `terminalSign`. -/
def Gap1 : Prop :=
  P560.Gap1 → ∀ (c : FiniteChartCode) (e : S12.Address), (∃ P x m t C a v, Spot c P x m t C e a v) →
    ∃ (s : MosaicTime) (b : Option (Fin c.blocks)) (ι : ℕ), ∀ P x m t C a v, Spot c P x m t C e a v →
      ∃ val, Times c P x m e val ∧
        Chain (reqs c) e (fun n => C.1.2.2 (sweepRank (reqs c) n)) (P1163.pathOf (C.2.2 b ι)) (path v) s val ∧
        (∀ (n : ℕ) y z, (reqs c)[n]? = some (.sweep e y z) → ((val z - val y : ℝ≥0) : ℝ) = C.1.2.1 (sweepRank (reqs c) n)) ∧
        life v = val s + rootDuration (C.2.2 b ι) ∧ (C.2.1 b ι).2.1 = (v.2.1, v.2.2.1)

/-- The pieces of a named caller g and of the callers below it consume the boundary of g, up to o(P) slots. Idea: induction over the names, from the longest.
A slot of the boundary of g leaves it at some step k, or it is there at the stop and is an input of the terminal. Step k in a sweep: input of the sweep.
Designated face: only the active slot, one for each request. Designated bridge: two slots, or the boundary of the child, which is named (`Tiling`,
`P1696.volume_big`): induction. The other steps lie between two neighbouring pieces, at most one interval for each piece, whose limiting length is 0 and which
contains no macroscopic jump (`Gap1`); the slots which leave in such an interval are at most the oscillation of the side lengths there, o(P) by the
J1 convergence of the route. Files: `P865Labels`, `P1159.cut_side`, `P1159.owned_window`, `P1696Flags`. -/
def Gap2 : Prop :=
  P560.Gap1 → Gap1 → ∀ (c : FiniteChartCode) (g : S12.Address) P x m t C a v, Spot c P x m t C g a v → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ d, mosaicCaller (x n) g = some d →
      ((d.disk.boundary.toFinset.filter fun u => ¬ ∃ (j : ℕ) (r : MosaicRequest) (o : ℕ), (reqs c)[j]? = some r ∧ o < 2 ∧
        (r.address = g ∨ P594.Above g r.address) ∧ u ∈ (chartInterface (x n) (P n) c.key.requests (m n) (j, false, o)).map Prod.fst).card : ℝ) ≤ ε * P n

/-- A designated bridge is the same jump in both runs, size and side. Size: the axis `.bridge i` over the scale. Side: suppose left in the first run
and right in the second. A sweep i₀ ends at this jump. By `Low` the left slots next to the active one, a number of order P, were made by i₀, so they are in its output
number 0, and they lie on the boundary of the child, a named caller f. By `Gap2` one of them is an input of a piece at f or below. So this transport of the code is
not empty (`FiniteChartCode.transports`, `portSignature` is not needed). In the second run the disk of f is the child of the same step: its perimeter is the same,
the subtrees at f are the same (`Twin.below`), and two callers have different perimeters (`Extra.apart`). There it lies on the right, and no dart of
it is a left slot, so the transport is empty. The codes are equal: contradiction. Files `P865Labels` (`outer_label`), `I01DefsSlotChart`. -/
def Gap3 : Prop :=
  P560.Gap1 → Gap1 → Gap2 → ∀ (c : FiniteChartCode) (e : S12.Address) P x m P' x' m' t t' C f f' v v' val val',
    Twin c e P x m P' x' m' t t' C f f' → Spot c P x m t C e (f e) v → Spot c P' x' m' t' C e (f' e) v' →
      Times c P x m e val → Times c P' x' m' e val' → ∀ i, Uses (reqs c) e (.beforeJump i) → ∀ κ, (reqs c)[i]? = some (.bridge e κ) →
        leap (path v) (val (.beforeJump i)) = leap (path v') (val' (.beforeJump i))

/-- A designated face is the same jump in both runs. Size: the sum of the axes `.outer` over the requests of the ring, which are the same in both runs
(`one_jump`, compiled; the sum over a ring is `P865.ring_lengths`). Side: it is the direction of the detached disk (`EmbeddedFace`, `callerDirection`), which is a named
caller f (`Tiling`, `P1696.volume_big`); in both runs f has the same perimeter as the jump, so by `Twin.below` and `Extra.apart` it is the same
caller with the same subtree, so with the same direction. -/
def Gap4 : Prop :=
  P560.Gap1 → Gap1 → ∀ (c : FiniteChartCode) (e : S12.Address) P x m P' x' m' t t' C f f' v v' val val',
    Twin c e P x m P' x' m' t t' C f f' → Spot c P x m t C e (f e) v → Spot c P' x' m' t' C e (f' e) v' →
      Times c P x m e val → Times c P' x' m' e val' → ∀ i, Uses (reqs c) e (.beforeJump i) → ∀ r, (reqs c)[i]? = some r → r.isJump = true → r.isChunk = true →
        leap (path v) (val (.beforeJump i)) = leap (path v') (val' (.beforeJump i))

/-- The source of a named caller, when its route is known. Idea: a caller which is only stopped at `.start` is its own entry, up to the root of an inherited
rim, so the source is the one of the entry. An explored caller e is fresh exactly if the key (e, 0) is in `c.key.marks` (`poolBirth`, `P1697.marks_eq`,
`P1697.explored_cases`); then the axis of this key is the source index over the scale, and the source is its quotient by the perimeter, the sum of
the route at time 0. If e is not fresh the source is 0. -/
def Gap5 : Prop :=
  P560.Gap1 → Gap1 → ∀ (c : FiniteChartCode) (e : S12.Address) P x m t t' P' x' m' C a a' v v',
    Spot c P x m t C e a v → Spot c P' x' m' t' C e a' v' → path v = path v' → v.2.2.2.1 = v'.2.2.2.1

theorem below_nil (a : S12.Address) : below a [] = a := by unfold below; split_ifs with h <;> simp [h]

theorem jumpCut_kind {q : MosaicRequests} {e : S12.Address} {i : ℕ} {r : MosaicRequest} (hr : q[i]? = some r) (h : r.isJump = true) (ha : r.address = e) :
    (∃ κ, r = .bridge e κ) ∨ r.isChunk = true := by
  cases r <;> simp_all [MosaicRequest.isJump, MosaicRequest.isChunk, MosaicRequest.address]

/-- A cut at a jump designates a request of the same caller. -/
theorem cut_request {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (h : c.Realized x P m) {e : S12.Address} {i : ℕ}
    (hi : Uses (reqs c) e (.beforeJump i)) : ∃ r, (reqs c)[i]? = some r ∧ r.isJump = true ∧ r.address = e := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 ((uses_valid h hi).2.2 i (.inl rfl))
  obtain ⟨r, h2, h3, h4, -⟩ := P1692.designated_piece hs
  exact ⟨r, h2, h4, h3⟩

/-- **The repaired statement from its pieces.** -/
theorem Gap6'_plan (g1 : CriticalFK.P1695.Gap1) (g2 : CriticalFK.P1695.Gap2) (g3 : CriticalFK.P1695.Gap3) (g4 : CriticalFK.P1695.Gap4)
    (g5 : CriticalFK.P1695.Gap5) : CriticalFK.P1695.Gap6' := by
  intro h1 c hc e P x m P' x' m' t t' C f f' tw r r' _
  obtain ⟨v, hv, -⟩ := r.run.fine.good.node (f e)
  obtain ⟨v', hv', -⟩ := r'.run.fine.good.node (f' e)
  have S : Spot c P x m t C e (f e) v := ⟨r, tw.mem, tw.at_ e tw.mem, hv⟩
  have S' : Spot c P' x' m' t' C e (f' e) v' := ⟨r', tw.mem, tw.at' e tw.mem, hv'⟩
  obtain ⟨s, b, ι, hs⟩ := g1 h1 c e ⟨_, _, _, _, _, _, _, S⟩
  obtain ⟨val, T, K, D, l, sg⟩ := hs _ _ _ _ _ _ _ S
  obtain ⟨val', T', K', D', l', sg'⟩ := hs _ _ _ _ _ _ _ S'
  obtain ⟨hp, hsv⟩ := chain_unique K K' (same_times S S' T T' K K')
    (fun n y z hn => NNReal.coe_injective ((D n y z hn).trans (D' n y z hn).symm)) fun i hi => by
      obtain ⟨q, h2, h3, h4⟩ := cut_request (r.run.real 0) hi
      rw [← K.cut, ← K'.cut]
      rcases jumpCut_kind h2 h3 h4 with ⟨κ, rfl⟩ | h5
      · exact g3 h1 g1 g2 c e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tw S S' T T' i hi κ h2
      · exact g4 h1 g1 c e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tw S S' T T' i hi q h2 h3 h5
  have hsrc := g5 h1 g1 c e _ _ _ _ _ _ _ _ _ _ _ _ _ S S' hp
  have hl : life v = life v' := by rw [l, l', hsv]
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (sg.symm.trans sg')
  have e1 : subtree (f e) t [] = .inr (Encodable.encode ([] : S12.Address), v.2) := by unfold subtree rekey; rw [below_nil, hv]; rfl
  have e2 : subtree (f' e) t' [] = .inr (Encodable.encode ([] : S12.Address), v'.2) := by unfold subtree rekey; rw [below_nil, hv']; rfl
  refine Prod.ext ?_ ?_
  · change headOf _ = headOf _
    simp only [headOf, e1, e2, Sum.map_inr, headFun]
    change v.2.2.2.2.1 = v'.2.2.2.2.1 at hl
    rw [hs1, hs2, hsrc, hl]
  · change P1163.pathOf _ = P1163.pathOf _
    simp only [P1163.pathOf, e1, e2, Sum.elim_inr]
    exact hp

/-- The reconstruction with the pieces of this plan and the other pieces of P560. -/
theorem TreeChartReconstruct_plan' (g1 : CriticalFK.P1695.Gap1) (g2 : CriticalFK.P1695.Gap2) (g3 : CriticalFK.P1695.Gap3)
    (g4 : CriticalFK.P1695.Gap4) (g5 : CriticalFK.P1695.Gap5) (h2 : FineTrees') (h3 : P560.Gap3) (h7 : P560.Gap7) (h8 : P560.Gap8)
    (h1 : P560.Gap1) (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (k3 : CriticalFK.I01.ChartCutBorel)
    (k4 : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.I01.TreeChartReconstruct :=
  TreeChartReconstruct_repaired h1 h2 h3 (Gap6'_plan g1 g2 g3 g4 g5) h7 h8 k1 k2 k3 k4

/-- The same for maps of random and of exact size with one common map (`P594.Gap7`). -/
theorem PairReconstruct_plan' (g1 : CriticalFK.P1695.Gap1) (g2 : CriticalFK.P1695.Gap2) (g3 : CriticalFK.P1695.Gap3)
    (g4 : CriticalFK.P1695.Gap4) (g5 : CriticalFK.P1695.Gap5) (h2 : FineTrees') (h3 : P560.Gap3) (h7 : P560.Gap7) (h8 : P560.Gap8)
    (h1 : P560.Gap1) (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (k3 : CriticalFK.I01.ChartCutBorel)
    (k4 : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.P594.PairReconstruct :=
  PairReconstruct_repaired h1 h2 h3 (Gap6'_plan g1 g2 g3 g4 g5) h7 h8 k1 k2 k3 k4

end CriticalFK.P1695
#print axioms CriticalFK.P1695.Gap6'_plan
#print axioms CriticalFK.P1695.TreeChartReconstruct_plan'
#print axioms CriticalFK.P1695.PairReconstruct_plan'

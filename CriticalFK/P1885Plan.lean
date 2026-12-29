import CriticalFK.P1885Place
import CriticalFK.P1883

/-! P1885: PLAN for `P1801.Gap3` (the good sample has a slot of every class). Proved: the assembly (`filled_of`, P1885Defs): it is enough that two ends follow each other in a source of the good sample only in the
pairs which are forced (`Rare`), because these are neighbours at every realization (`Forced`); the places of the ends at a good sample (`place_ev`, P1885Place). Open: eight pieces. The first three are finite, without
probability; the others speak about ONE good sample (`Site`). Coordinates (`Cd`): target 0, left height g at -(g+1), right height g at g+1, active slot at both ends; `Suc s v w`: w stands one place after v. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1885
open I01 S08 P965 P1645 P1647 P1338
open P1649 (On IsA IsT Bd Rim)
open P1801 (OnceAll Work IsEnd Cover)
open P866 (Steady OnStable)
open P1800 (labels)

/-- The pair of two neighbours of the source `s` with the properties `V` and `W` is forced. -/
def Pair (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (s : BoundaryPort) (V W : ℕ → Prop) : Prop :=
  ∀ v w, Suc c x P m s v w → V v → W w → Ty c x P m v true ∨ Ty c x P m w false

/-- **What an end below the caller `n` says about its place on the rim of `n`**, at one good sample. `e j` is an end of a consumer of `b`, for the infinitely many `j` with `Q j`. -/
structure Falls {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (c : FiniteChartCode) : Prop where
  /-- If its place from the begin of the rim is a constant, it is the source of a caller which is not fresh, or the first slot of a fresh disk. -/
  low : ∀ (n b : S12.Address) (Q : ℕ → Prop) (e : ℕ → ℕ), P865.Under n b → (∃ᶠ j in atTop, Q j) → (∀ᶠ j in atTop, Q j → CEnd c (p.finite j ω) (p.scale j) m b (e j)) →
    ∀ q : ℕ, (∀ᶠ j in atTop, Q j → Rim (p.finite j ω) n q (e j)) → ∃ᶠ j in atTop, Q j ∧ Ty c (p.finite j ω) (p.scale j) m (e j) false
  /-- If its place from the end of the rim is a constant, it is the last slot of a fresh disk. -/
  high : ∀ (n b : S12.Address) (Q : ℕ → Prop) (e : ℕ → ℕ), P865.Under n b → (∃ᶠ j in atTop, Q j) → (∀ᶠ j in atTop, Q j → CEnd c (p.finite j ω) (p.scale j) m b (e j)) →
    ∀ q : ℕ, (∀ᶠ j in atTop, Q j → ∃ r, Rim (p.finite j ω) n r (e j) ∧ (r : ℤ) + 1 + q = rimLen (p.finite j ω) n) →
      ∃ᶠ j in atTop, Q j ∧ Ty c (p.finite j ω) (p.scale j) m (e j) true
  /-- A place which is read above `n` is not far from both. -/
  deep : ∀ (n b : S12.Address) (Q : ℕ → Prop) (e : ℕ → ℕ), P865.Under n b → (∃ᶠ j in atTop, Q j) → (∀ᶠ j in atTop, Q j → CEnd c (p.finite j ω) (p.scale j) m b (e j)) →
    ∀ y : ℕ → ℤ, KK p ω c.key.requests m n y → Above p ω c.key.requests m n y → (∀ᶠ j in atTop, Q j → ∃ r, Rim (p.finite j ω) n r (e j) ∧ (r : ℤ) = y j) →
      Tendsto y atTop atTop → Tendsto (fun j => rimLen (p.finite j ω) n - y j) atTop atTop → False

/-- NEIGHBOURS STAY NEIGHBOURS (`Keep`, P1885Defs); finite, no probability. `ops`: induction on the caller (from the top), inside on the operations in the order of time. When they are made: a sweep, outer slots of a ring (`P1884.sweep_new`, `ring_new`): the
position in the port gives the height, so neighbours have neighbouring places, the active slot at the end. One operation later (`P1884.before`, `op_over`): old slots keep side and height (`P1649.On.later`, `P1885.low_of`), so `Adj` stays while both stay. If one goes and
the other stays, the one which goes is the active slot, i.e. the head of the operation (`P1884.root`), or the lowest eaten slot of a side, i.e. the last label of the port k (`P1884.cut_at`), or the paired slot (`bridge_low`): an end. New on a child: `P1884.born_op` (some designated
operation), `bridge_low` for a bridge (place p of the child is the height L-1-p on the left, L-k+p on the right; outside stand the active and the paired slot, both ends), `ring_loc`, `ring_spot`, `inner_slot` for a ring, `central_slot` for a root (inner sides are read
backwards; the interfaces with number 1 run against the boundary). Rim to boundary at the step 0: `P1884.start_ex`, `left_pos`, `right_pos`; between the source and its neighbour the rim is cut, but the source is the active slot, at both ends of `Cd`. The two slots of one source come together
(`P1884.source_cases`, `made`). -/
def Gap1 : Prop := OnStable fun c => P1629.Normal c → Steady c → (∀ x P m, c.Realized x P m → OnceAll c x P m) → Cover c → Keep c

/-- THE SLOTS OF ONE SOURCE COME TOGETHER AND GO DOWN ONE LINE (`Joint`, P1885Defs); finite, no probability. The maker of a slot is unique: `P1884.source_cases` (central, an operation of a caller n for which the slot is new, inner side of a ring), `P1884.made`,
`mk_new`, `off_new`, `inner_only`, `inner_off`. `same`: if the maker is an operation of n, both exist from its end on, and a slot which is gone does not come back (`P1649.On.later`, `P1884.op_apart`); if not, both stood on the rim at the step 0 (`P1884.start_ex`). `down`: if the
source was made on the mother or above, a slot below the child came through the rim of the child (`P1884.born_op`, `bridge_low`); a source made on the child or below has no slot on the mother (`off_new`, `inner_off`). `line`: two children take different slots: a bridge removes what it takes
(`P1884.op_apart`, `bridge_low`), inner sides are new. `tree`: follow both slots down while they are together (`Keep.ops`, `Keep.rims`); when they part, the one which does not go into the child is the active or the paired slot of the bridge, so it is
gone afterwards and lives on this caller or above only. `own`: slices of one ring do not overlap (`P1883.slice_apart`; central: `NormalQ.central`, `P1884.central_slot`), and the two ports of a sweep share the new active slot only, with position 0 (`P1884.sweep_new`). -/
def Gap2 : Prop := OnStable fun c => P1629.Normal c → Steady c → (∀ x P m, c.Realized x P m → OnceAll c x P m) → Cover c → Keep c → Joint c

/-- THE NEIGHBOUR OF A FORCED END IS AN END, AT EVERY REALIZATION (`Forced`, P1885Defs); finite, no probability. The type passes over: `P1801.match_end`, `P1884.zero_time`, `P866.SameWalk.fresh`, `P1884.work_pass`. Then at the second realization, with `Keep.ops`: the neighbour is on the
boundary (or an end, done), and `Adj` gives its place. `paired`: the place is `sideLen U + 1` on the side k (`P1885.place_of`, case `paired`), the neighbour has the height `sideLen U`: the next active slot (`P1884.bridge_read`, `bridge_low`); an operation begins at U (`P1884.terminal_work`,
`op_over`), and its active slot is the first label of a port (`P1884.root`, for a terminal `stop_last`). `target`: the neighbour is the lowest slot of the right side, last label of the port (i, false, 1) (`stop_ports` in P1649Jump, used at the end of `P1885.place_of`), or the active slot. `source`: the caller is not fresh,
so it was born at a bridge with source 0 (`P1345.source_old`, `P1884.born_op`, `bridge_low`); on the mother the source stands beside the active slot (left bridge) or beside the paired slot (right bridge): both are ends. `first`, `last`: `Keep.rims` for the fresh disk; the neighbour on the
rim, read around, is the other end of the port, which shows the whole rim. -/
def Gap3 : Prop := OnStable fun c => P1629.Normal c → Steady c → (∀ x P m, c.Realized x P m → OnceAll c x P m) → Cover c → Keep c → Forced c

/-- THE PLACE OF AN END ON A RIM (`Falls`), at one good sample; no measure theory. Induction along the line from n down to b (`P865.Under`), all three clauses at once. The end is on the rim of the next child too (`Joint.down` with one slot, `Cover` gives its source). Places of the ends: `P1885.place_ev`.
(A) n not fresh: source 0 (`P1345.source_old`), left height L(0)-r for the place r ≥ 1, target L(0)+1, right height r-L(0)-2 (`P1884.start_ex`, `left_pos`, `right_pos`). b = n: the heights of the ends are least lengths plus 0 or 1, so a constant distance r ≥ 1 from the begin, or any constant distance from the end, contradicts
`Good.lows_sp` (`P1885.sp_near`); r = 0 is the source: `Ty.source` with `P1884.first_work`. Far from both: `Good.left_two`, `right_two`, and `no_one` for the target. b below: the slot goes into a bridge child at a step T; from the begin its place there is r-1+L(T)-L(0), from the end the same with R:
equal (constant r-1, or the same distance from the end) or infinitely far (`lows_sp`), and then it is far from both on the child, by the paired slot at the height sideLen U + 1; the new reading is `Above.up`, `KK` goes up by `Seen.up`; r = 0 is the active slot at 0 and goes into no child.
(B) n fresh: the source is free, `Good.free` and `Good.gen`: a slot with a reading from above which is an end of n itself, not at birth, is impossible; a terminal at birth has the places 0 and rimLen-1 only (`Plc.first`, `Plc.last`; `Good.rim_top`), which gives `Ty.first`, `Ty.last`; b below: the place on the child
contains the source of n once, so it is far from both. Children of bridges are not fresh, children behind rings have new slots (`P1884.inner_off`), so they do not occur below. -/
def Gap4 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (c : FiniteChartCode), Site p ω m c → Falls p ω m c

/-- TWO ENDS OF ONE CALLER, at one good sample; no measure theory. `P1885.place_ev` gives the operations i, i' and the places of v and w. Let T be the earlier of the two times; by `Joint.same` both slots stand on the caller at T, by `Keep.ops` they are neighbours there (`Adj`), and an old slot keeps its height
(`P1649.On.later`). All heights are least lengths plus 0 (active slot later: its height is the length then; `low`) or plus 1 (`paired`); two least lengths of one side are equal or far apart (`Good.lows_sp`, `P1885.sp_near`), and every least length tends to infinity (`P1885.low_top`), so nothing but the target and `bottom` stands near the target.
Left: only v paired and w at the height sideLen U can differ by 1: `Ty.paired` for v. Right: only w paired: `Ty.paired` for w. Over the target: v is the target and w is `bottom` (`Ty.target`, both of a terminal; `P1884.last_le`: nothing comes after a terminal). The active slot at T beside the top of a side:
sideLen T - 1 is no least length plus 0 or 1. Fresh disk retained at birth: `Keep.rims`; v last (`Ty.last`) or w first (`Ty.first`), otherwise an end of the caller has the place 1 or rimLen - 2: `Good.free`, `Good.rim_top`. -/
def Gap5 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (c : FiniteChartCode), Site p ω m c →
  ∀ s ∈ P1801.prts c, s.2.1 = true → ∀ n, ∀ᶠ j in atTop, Pair c (p.finite j ω) (p.scale j) m s (CEnd c (p.finite j ω) (p.scale j) m n) (CEnd c (p.finite j ω) (p.scale j) m n)

/-- TWO ENDS OF DIFFERENT CALLERS, at one good sample; no measure theory. By contradiction: Q j := there is such a pair which is not forced, infinitely often (choose the pair). `Joint.tree`: one caller is below the other; say w is an end of b, which is under the child a u, and v is an end of a (the other case is the mirror image). By `Joint.down`
w is on the rim of the child, which was born at a bridge at a step T0 of a (`P1884.born_op`, `bridge_low`; behind a ring w would be new). Place of v by `P1885.place_ev`; `Joint.same` and `Keep.ops` at the earlier of the two times. If v is there at T0, it is the active slot (left bridge) or the paired slot (right bridge), and w has the place 0 of the child:
`Falls.low` with q = 0 gives `Ty w false`. If v went before T0: v is the paired slot of a left bridge (`Ty.paired`), or w has the height low - 1 (or sideLen T - 1, v active) on the left, hence the place L(T0) - low on the child: equal to 0 (`Falls.low`) or far from both ends (`Good.lows_sp`, `Above.up`): `Falls.deep`. After T0: v would be the
active or paired slot of the bridge, which is gone. For v below and w above use `Falls.high` and the right side, `Ty.paired` for w. First and last slot of a fresh disk retained at birth: `Keep.rims`, and `Falls.low` or `Falls.high` with q = 1 for the caller itself. -/
def Gap6 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (c : FiniteChartCode), Site p ω m c → Falls p ω m c →
  ∀ s ∈ P1801.prts c, s.2.1 = true → ∀ a b, a ≠ b → ∀ᶠ j in atTop, Pair c (p.finite j ω) (p.scale j) m s (CEnd c (p.finite j ω) (p.scale j) m a) (CEnd c (p.finite j ω) (p.scale j) m b)

/-- ONE OF THE TWO IS AN END OF A SOURCE, THE SOURCE s IS MADE BY A SWEEP; at one good sample, no measure theory. By `Joint.own` this slot is the first or last label of s itself. Heights: `P1884.sweep_new`: the position d has the height sideLen U - d, position 0 is the new active slot. Labels go down to the height low(T, U) (`P1804.sweep_slot`,
`P1647.interface_eq`). Not both are ends of s: sideLen U - low is 0 or tends to infinity (`Good.lows_sp`). So the other one is an end of a consumer (`P1885.isEnd_cases`) of a caller b, equal to n or below n (`Joint.line`; the maker is unique). Case 1: the active slot at U and the top of a side, height sideLen U - 1. b = n: no (`P1885.place_ev`,
`P1885.sp_near`). b below: its place on the child is L(T1) - L(U) from the begin (left) or R(T1) - R(U) from the end (right): 0 gives `Falls.low`, `Falls.high`, otherwise it is far from both: `Falls.deep`. Case 2: the last label, height low, and the slot above it, height low + 1. b = n: only a paired slot (`Ty.paired`, on the left for v, on
the right for w). b below: far from both ends of the child: `Falls.deep` with `Above.up`. -/
def Gap7 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (c : FiniteChartCode), Site p ω m c → Falls p ω m c →
  ∀ s ∈ P1801.prts c, s.2.1 = true → (∃ n t u, (P865.reqs c)[s.1]? = some (.sweep n t u)) → ∀ᶠ j in atTop,
    Pair c (p.finite j ω) (p.scale j) m s (SEnd c (p.finite j ω) (p.scale j) m) (IsEnd c (p.finite j ω) (p.scale j) m) ∧
    Pair c (p.finite j ω) (p.scale j) m s (IsEnd c (p.finite j ω) (p.scale j) m) (SEnd c (p.finite j ω) (p.scale j) m)

/-- ONE OF THE TWO IS AN END OF A SOURCE, THE SOURCE s IS A SLICE (of the central ring, or outer or inner side of a slice of a ring); at one good sample, no measure theory. By `Joint.own` this slot is the first or last label of s. A slice goes between two marks, and a mark which is not `.start` or `.stop` is free:
`Good.mark_time` (strictly between 0 and 1), `Good.no_ring`, `P1338.InCut`, `inner_cut`; so the slice is long, not both are ends of s, and the other one is an end of a consumer of a caller b. Central: places on the rim of [] or [0] (`P1884.central_slot`): next to a free mark: `Falls.deep` with `Above.ring`; next to the place 0 or the last place: `Falls.low`,
`Falls.high` with q = 0, 1 or 2. Inner side: the same on the rim of the child behind the ring, read backwards (`P1884.inner_slot`, `ring_loc`, `ring_spot`); b is this child or below it: go up from b to the first caller whose rim does not have the slot (`P1884.born_op`, `made`, `inner_only`). Outer side (`P1884.ring_new`): heights sideLen U + 1 - mark - d on the left, and the same
from the other end on the right. The lowest slot of the ring has the height sideLen T, the highest is the new active slot: both exactly as in the two cases of a sweep (`Ty.paired`, or `Falls` on the child); next to a free mark: an end of the caller n itself would tie the mark to least lengths (`Good.no_ring`), and on a child the place is far from both
ends (`Falls.deep`, `Above.up`). Compare `P1338Outer`, `P1338Inner`. -/
def Gap8 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (c : FiniteChartCode), Site p ω m c → Falls p ω m c →
  ∀ s ∈ P1801.prts c, s.2.1 = true → (¬ ∃ n t u, (P865.reqs c)[s.1]? = some (.sweep n t u)) → ∀ᶠ j in atTop,
    Pair c (p.finite j ω) (p.scale j) m s (SEnd c (p.finite j ω) (p.scale j) m) (IsEnd c (p.finite j ω) (p.scale j) m) ∧
    Pair c (p.finite j ω) (p.scale j) m s (IsEnd c (p.finite j ω) (p.scale j) m) (SEnd c (p.finite j ω) (p.scale j) m)

/-- No two ends of a source follow each other at a good sample, except in the forced pairs. -/
theorem rare_ev (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode}
    (Z : Site p ω m c) (F : Falls p ω m c) : ∀ᶠ j in atTop, Rare c (p.finite j ω) (p.scale j) m := by
  have fin : ({s | s ∈ P1801.prts c} : Set BoundaryPort).Finite := (P1801.prts c).finite_toSet
  have H1 : ∀ᶠ j in atTop, ∀ s ∈ {s | s ∈ P1801.prts c}, s.2.1 = true → ∀ (i : ℕ) (r : MosaicRequest), (P865.reqs c)[i]? = some r → ∀ (i' : ℕ) (r' : MosaicRequest), (P865.reqs c)[i']? = some r' →
      Pair c (p.finite j ω) (p.scale j) m s (CEnd c (p.finite j ω) (p.scale j) m r.address) (CEnd c (p.finite j ω) (p.scale j) m r'.address) := by
    refine fin.eventually_all.2 fun s hs => eventually_imp_distrib_left.2 fun ho => ?_
    refine all_reqs (Q := fun _ r j => ∀ (i' : ℕ) (r' : MosaicRequest), (P865.reqs c)[i']? = some r' → Pair c (p.finite j ω) (p.scale j) m s
      (CEnd c (p.finite j ω) (p.scale j) m r.address) (CEnd c (p.finite j ω) (p.scale j) m r'.address)) fun i r hi => ?_
    refine all_reqs (Q := fun _ r' j => Pair c (p.finite j ω) (p.scale j) m s
      (CEnd c (p.finite j ω) (p.scale j) m r.address) (CEnd c (p.finite j ω) (p.scale j) m r'.address)) fun i' r' hi' => ?_
    by_cases h : r.address = r'.address
    · rw [← h]; exact h5 Ω p ω m c Z s hs ho _
    · exact h6 Ω p ω m c Z F s hs ho _ _ h
  have H2 : ∀ᶠ j in atTop, ∀ s ∈ {s | s ∈ P1801.prts c}, s.2.1 = true →
      Pair c (p.finite j ω) (p.scale j) m s (SEnd c (p.finite j ω) (p.scale j) m) (IsEnd c (p.finite j ω) (p.scale j) m) ∧
      Pair c (p.finite j ω) (p.scale j) m s (IsEnd c (p.finite j ω) (p.scale j) m) (SEnd c (p.finite j ω) (p.scale j) m) := by
    refine fin.eventually_all.2 fun s hs => eventually_imp_distrib_left.2 fun ho => ?_
    by_cases h : ∃ n t u, (P865.reqs c)[s.1]? = some (.sweep n t u)
    · exact h7 Ω p ω m c Z F s hs ho h
    · exact h8 Ω p ω m c Z F s hs ho h
  filter_upwards [H1, H2] with j k1 k2 s hs ho v w hvw hv hw
  obtain ⟨k3, k4⟩ := k2 s hs ho
  rcases isEnd_cases hv with h1 | ⟨a, h1⟩
  · exact k3 v w hvw h1 hw
  rcases isEnd_cases hw with h2 | ⟨b, h2⟩
  · exact k4 v w hvw hv h2
  obtain ⟨i, r, -, -, hi, rfl, -⟩ := id h1
  obtain ⟨i', r', -, -, hi', rfl, -⟩ := id h2
  exact k1 s hs ho i r hi i' r' hi' v w hvw h1 h2

/-- **`P1801.Gap3`** from the eight pieces. -/
theorem Gap3_plan (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h1 : CriticalFK.P1885.Gap1) (h2 : CriticalFK.P1885.Gap2) (h3 : CriticalFK.P1885.Gap3)
    (h4 : CriticalFK.P1885.Gap4) (h5 : CriticalFK.P1885.Gap5) (h6 : CriticalFK.P1885.Gap6) (h7 : CriticalFK.P1885.Gap7) (h8 : CriticalFK.P1885.Gap8) : CriticalFK.P1801.Gap3 := by
  intro Ω _ p hp hm
  filter_upwards [P1801.nice_ae hT hF hp hm, P1801.plain_ae hT hF Ω p hp hm, P1883.Gap1_of Ω p hp hm, h1 Ω p hp hm, h2 Ω p hp hm, h3 Ω p hp hm] with ω a1 a2 a3 a4 a5 a6
  filter_upwards [a1, a2, a3, a4, a5, a6] with m b1 b2 b3 b4 b5 b6 c hc hn hs
  obtain ⟨G, hN⟩ := b1 c hc
  obtain ⟨-, -, hO⟩ := b2 c hc hn hs
  obtain ⟨hC, -⟩ := b3 c hc hn hs
  have hK := b4 c hc hn hs hO hC
  have Z : Site p ω m c := ⟨G, hc, hN, hn, hs, hO, hC, hK, b5 c hc hn hs hO hC hK⟩
  filter_upwards [hc, rare_ev h5 h6 h7 h8 Z (h4 Ω p ω m c Z)] with j hj hR
  exact filled_of hj hO (b6 c hc hn hs hO hC hK) hR

end CriticalFK.P1885
#print axioms CriticalFK.P1885.Gap3_plan

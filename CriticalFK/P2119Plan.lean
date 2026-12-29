import CriticalFK.P2119Pair

/-! P2119. THE PLAN of `P1191.Gap2` (unexplored fillings). Proved: averaging, limits, codes which are not `Shut`, the product law from the exchange
(`P2119Main`, `P2119Fixed`, `P2119Swap`) and the exact mass of every cell (`P2119Law.CellLaw_of`). Left: facts on single maps. x is a realized chart of
a `Shut` code; IT NEED NOT BE BALANCED (`H22.Balanced` fails with small probability only, but at a single key this helps nothing): there may be a
designated jump whose disk is not entered; then this disk has no triangle, since the pieces cover the sphere, and it is no nuisance entry. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2119
open I01 P564
open P1302 (callers)

/-- ANOTHER FILLING IN ONE ENTRY GIVES A MAP. x is a chart, i a nuisance entry at the place s, G a filling with its perimeter. There is a
map y with G at this place and all other data the same. Way: `P1980.Gap1_of: P1893.Build` with the blueprint of x (`P1984.print`, `P1984.views`), runs and steps those
of x, one step filling or one rest replaced by G; `P1984.Swap` is then trivial (`Alike.refl`, equal cutoffs). Copy `P1984Trim`, `Swap` (structure only), `Print`, `Legal`, `Jumps`,
`Born`, `Play` with `P2119.Good` for `H22.Whole` and `seen` for `H22.poolLen` (longer lists are legal); they use of `Whole`: callers exist, positive perimeters, parents read their
targets, which stand in `P2119Whole`, `P2119Reads`, `P2119Tree`; of `P1921.St` only clauses without `Closed` (copy `kin_of`, `ent_eq`). `Pair.kin` is `Game.kin`; places: `P1984Place`
(jumps are found among equal steps). Seeds in (0,1) and `Aimed`: `P1980`, `Game.aimed`. The coin of the central loop is one seed which no caller reads: change it if necessary. -/
def Gap1 : Prop := ∀ c : FiniteChartCode, c.Separable → Shut c → ∀ P : ℝ, 1 < P → ∀ m N x, Fine c P m x →
  ∀ i s (G : S08.Filling), site c P m x i = some s → (header c P m x).2 i = some G.1 →
    ∃ y, Typical c y ∧ Pair c P m N x y ∧ Exchanged c P m N x y i s G

/-- THE NEW MAP IS A REALIZED CHART OF THE SAME CODE. Clauses of `finiteMosaicAdmissible` for y: marks and separate places are the same numbers; `Valid`: same
steps; disjoint and apart: callers form a tree (`Pair.kin.right: P1984.Half`, `Half.nest`, P1983Lay, P1983Rings, P865, P872). COVER: a triangle of y is central, or made at a seen step of a
caller, or in a disk cut off, or in a rest (go down the tree as in `P1983Cover`, `P865.central_full`, `ring_full`). Steps: no step is forgotten (`NoGap` follows from `Linked` and `Realized`), so each one is in
a sweep or designated. A designated disk which is not entered has the same filling in y, and it has no triangle because x is covered; the exchanged place is an entry,
so its piece covers it. Code: `P1984.Match.code_eq` (P1984Ports, P1984Code); its field `jump` (each designated disk is entered) may fail here: copy these files with the
equality of steps of `Pair` in its place. Valid key: `P1983.marks_y`, `P1984.Kin.birth`, `index`. -/
def Gap2 : Prop := ∀ c : FiniteChartCode, c.Separable → Shut c → ∀ P : ℝ, 1 < P → ∀ m N x y, Fine c P m x → Typical c y → Pair c P m N x y →
  (∃ i s G, Exchanged c P m N x y i s G) → c.Realized y P m

/-- THE SAME DATA, THE SAME STEPS. Two charts with the same `full` are a `Pair`. Way: `P2119Whole.same_data` gives codes, entered steps, births and lists of all callers;
the steps are in the codes. `Kin.left`, `right`: `P1984.whole_half` for `Good`. `src`: a reader which is a birth has a recorded source (`P1920.birth_mark`). `few`: `index_lt`, `One.index_shown`. Places:
follow the proof of P2119Event: y and x have the same capped disks, `Two` (`P1972.Twin.pieces`, `PcR`) goes to a map with the disks of y and the tapes of x, `One` (`P1404.Soft`,
`One.all_soft`) to y; both keep first, last, outerStart, outerStop of every piece. -/
def Gap3 : Prop := ∀ c : FiniteChartCode, c.Separable → Shut c → ∀ P : ℝ, 1 < P → ∀ m N x y, Fine c P m x → Fine c P m y →
  full c P m N y = full c P m N x → Pair c P m N x y

/-- THE KEY. Two charts which are a `Pair` with the same data, but for one nuisance filling, have the same raw key. Follow `P1921Back` (`Full.key_eq`) and `P1984Key`
(`Game.key`): outer and inner numbers of the slices are read from equal steps and places; marks of births: source and entries of the lists (`P1921Back.mark`); the words of the free
sweeps are the steps; the atoms of the blocks are read from the retained pieces, and no nuisance entry lies in a group (first line of `site`), so their fillings are equal
(`P1984Read.kept_sweep`, `disk`). Do not use `P1751.Closed`: a designated disk need not be entered. -/
def Gap4 : Prop := ∀ c : FiniteChartCode, c.Separable → Shut c → ∀ P : ℝ, 1 < P → ∀ m N x y, Fine c P m x → Fine c P m y →
  Pair c P m N x y → Near c P m N x y → rawChartKey c y P m = rawChartKey c x P m

/-- HEADER AND PLACES. Under the hypotheses of the key also the modes of all entries, with the first N labels, the perimeters of the nuisance entries and their places agree.
The order of the entries reads perimeters only. An entry with an own list has the mode (true, sign, direction, no labels); the direction is the coin for the two roots (`Pair.coin`) and the
side of the step for a ring; the flag `positive` is read from the step. An entry with an inherited list shows the places of the entries j < N on its boundary: the birth has a
recorded source, so `seen` is at least N, and `Pair.kin` gives slot numbers and frames (`P1984.Kin.perm`, `img`, `frames`, `target_at`, `idxOf_map`); a disk cut off: `P1984.step_rel`; a rest: the
frame after the last step. `cutMode` forgets all other labels. Blocks: the lists `blockDisks` are read from the atoms, whose fillings are equal. -/
def Gap5 : Prop := ∀ c : FiniteChartCode, c.Separable → Shut c → ∀ P : ℝ, 1 < P → ∀ m N x y, Fine c P m x → Fine c P m y →
  Pair c P m N x y → Near c P m N x y → cutHeader N (header c P m y) = cutHeader N (header c P m x) ∧ site c P m y = site c P m x

/-- THE PLACE OF AN ENTRY. A nuisance entry has a place in the code, its filling stands there, and two entries have different places. Terminal: its cell is the disk after the last seen
step (`P1921Shape.St.rest_terminal`, its proof without `Closed`; `P1598.termDisk`, `restOf`); one terminal for each caller (`separate`). Sweep: entry number k is event t of the piece, that is step
first + t of the caller; this step is not entered (`P1921Shape.not_entered`, or `P1597.InSweep`: retained pieces are disjoint and a caller has triangles or a terminal of positive perimeter). `mergeSort` of the numbers by
perimeter agrees with `mergeSort` of the callers by perimeter (stable: `List.map_mergeSort`). Two sweeps of one caller have disjoint steps (`P1921.St.sweep_unique`). -/
def Gap6 : Prop := ∀ c : FiniteChartCode, c.Separable → Shut c → ∀ P : ℝ, 1 < P → ∀ m N x, Fine c P m x →
  (∀ i n, (header c P m x).2 i = some n → ∃ s, site c P m x i = some s ∧ got c s (full c P m N x) = some (fill c P m x i)) ∧
  ∀ i i' n n' s, (header c P m x).2 i = some n → (header c P m x).2 i' = some n' → site c P m x i = some s → site c P m x i' = some s → i = i'

theorem fill_none {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {i : ℕ} (h : (header c P m x).2 i = none) :
    fill c P m x i = ⟨0, S03.pointDisk⟩ := by
  have e : nuisanceEntry c x P m i = none := Option.map_eq_none_iff.1 h
  rw [fill, e]; rfl

theorem read_same (h3 : CriticalFK.P2119.Gap3) (h4 : CriticalFK.P2119.Gap4) (h5 : CriticalFK.P2119.Gap5) (h6 : CriticalFK.P2119.Gap6) : ReadSame := by
  intro c hc hs P hP m N x y hx tx hy ty h
  have p := h3 c hc hs P hP m N x y ⟨hx, tx⟩ ⟨hy, ty⟩ h
  obtain ⟨k1, k2⟩ := h5 c hc hs P hP m N x y ⟨hx, tx⟩ ⟨hy, ty⟩ p (.inl h)
  have k3 : (header c P m y).2 = (header c P m x).2 := by
    have := congrArg (fun h : Header => h.2) k1; exact this
  refine ⟨h4 c hc hs P hP m N x y ⟨hx, tx⟩ ⟨hy, ty⟩ p (.inl h), k1, k2, funext fun i => ?_⟩
  cases e : (header c P m x).2 i with
  | none => rw [fill_none e, fill_none (by rw [k3]; exact e)]
  | some n =>
    obtain ⟨s, g1, g2⟩ := (h6 c hc hs P hP m N x ⟨hx, tx⟩).1 i n e
    obtain ⟨s', g1', g2'⟩ := (h6 c hc hs P hP m N y ⟨hy, ty⟩).1 i n (by rw [k3]; exact e)
    rw [k2, g1] at g1'
    obtain rfl := Option.some.inj g1'
    rw [h, g2] at g2'
    exact (Option.some.inj g2').symm

theorem surgery (h1 : CriticalFK.P2119.Gap1) (h2 : CriticalFK.P2119.Gap2) (h4 : CriticalFK.P2119.Gap4) (h5 : CriticalFK.P2119.Gap5)
    (h6 : CriticalFK.P2119.Gap6) : Surgery := by
  intro c hc hs P hP m N x hx tx i n hi
  obtain ⟨s, g1, g2⟩ := (h6 c hc hs P hP m N x ⟨hx, tx⟩).1 i n hi
  refine ⟨s, g1, g2, fun G hG => ?_⟩
  obtain ⟨y, ty, p, E⟩ := h1 c hc hs P hP m N x ⟨hx, tx⟩ i s G g1 (by rw [hi, hG])
  have hy := h2 c hc hs P hP m N x y ⟨hx, tx⟩ ty p ⟨i, s, G, E⟩
  have hn : Near c P m N x y := .inr ⟨i, s, G, E⟩
  obtain ⟨k1, k2⟩ := h5 c hc hs P hP m N x y ⟨hx, tx⟩ ⟨hy, ty⟩ p hn
  have k3 : (header c P m y).2 = (header c P m x).2 := by
    have := congrArg (fun h : Header => h.2) k1; exact this
  refine ⟨y, hy, ty, E.2.2, h4 c hc hs P hP m N x y ⟨hx, tx⟩ ⟨hy, ty⟩ p hn, k1, by rw [k2, g1], fun i' => ?_⟩
  cases e : (header c P m x).2 i' with
  | none =>
    have hne : i' ≠ i := by rintro rfl; rw [hi] at e; cases e
    rw [ite_eq_right hne, fill_none e, fill_none (by rw [k3]; exact e)]
  | some n' =>
    obtain ⟨s', q1, q2⟩ := (h6 c hc hs P hP m N y ⟨hy, ty⟩).1 i' n' (by rw [k3]; exact e)
    rw [k2] at q1
    rw [E.2.2] at q2
    by_cases hne : i' = i
    · subst hne
      obtain rfl := Option.some.inj (g1.symm.trans q1)
      rw [got_put g2] at q2
      rw [ite_eq_left rfl, Option.some.inj q2]
    · obtain ⟨s'', r1, r2⟩ := (h6 c hc hs P hP m N x ⟨hx, tx⟩).1 i' n' e
      obtain rfl := Option.some.inj (r1.symm.trans q1)
      have hss : s'' ≠ s := by
        rintro rfl
        exact hne ((h6 c hc hs P hP m N x ⟨hx, tx⟩).2 i' i n' n s'' e hi r1 g1)
      rw [got_put_ne (codes_length c P m N x) hss, r2] at q2
      rw [ite_eq_right hne, Option.some.inj q2]

/-- **THE PLAN.** -/
theorem Gap2_plan (h1 : CriticalFK.P2119.Gap1) (h2 : CriticalFK.P2119.Gap2) (h3 : CriticalFK.P2119.Gap3) (h4 : CriticalFK.P2119.Gap4)
    (h5 : CriticalFK.P2119.Gap5) (h6 : CriticalFK.P2119.Gap6) (hcb : CriticalFK.I01.ChartCutBorel) (ht : CriticalFK.S48.TreeExists)
    (hf : CriticalFK.S48.FanTheorem) : CriticalFK.P1191.Gap2 :=
  Gap2_from CellLaw_of (read_same h3 h4 h5 h6) (surgery h1 h2 h4 h5 h6) hcb ht hf

end CriticalFK.P2119
#print axioms CriticalFK.P2119.Gap2_plan

import CriticalFK.H22Surgery
import CriticalFK.P1920Aimed

/-! P1893. The surgery statement `H22.Surgery` with a repaired condition on target lists, and its three consequences.
The clause `H22.SameArc` is too weak: it does not see the origin of a ring which a slice contains, nor the wrap of the
places at the active slot. Here the condition is exact: the code read off the interfaces with the new targets is the code c again. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1893
open I01 P1299 P1402
open H22 (Shows Live Whole layout pool TakenBy box IsProper TwinsExist hiddenOf ae_live mapsAt)
open P1751 (requests rimLen NPart npart npMass Even AtKeys)
open P1752 (Mark Spot spots Twin)

/-- The chart code as a function of the interfaces alone. -/
def codeFrom (key : SlotChartKey) (groups : List (List ℕ)) (I : BoundaryPort → List (ℕ × ℕ)) : FiniteChartCode where
  key := key
  groups := groups
  ports := portSignature ((chartPorts key.requests true ++ chartPorts key.requests false).map fun q => (I q).map Prod.fst)
  transports := (chartPorts key.requests true).flatMap fun s => (chartPorts key.requests false).map fun t =>
    transportSignature (I s) (I t) (transportReversed (I s) (I t))
  rows := groups.map fun g => (g.flatMap (pieceRows key.requests) ++
    (g.flatMap (piecePorts · true)).flatMap fun s => (g.flatMap (piecePorts · false)).flatMap fun t =>
      (List.range (transportValues (I s) (I t) (transportReversed (I s) (I t))).length).flatMap fun r =>
        [SlotRowQuery.transport s t (transportReversed (I s) (I t)) r, SlotRowQuery.threshold s t (transportReversed (I s) (I t)) r]).dedup

theorem codeFrom_chart (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (groups : List (List ℕ)) :
    finiteChartCode x P h m groups = codeFrom (chartKey x h) groups (chartInterface x P h m) := rfl

/-- The callers whose target is shown but not recorded: a disk cut off by a bridge which is kept whole and has the list of an earlier birth.
All its requests are `terminal a start`. -/
def Loose (c : FiniteChartCode) (x : PalmSample) (a : S12.Address) : Prop :=
  a ∈ P1302.callers c ∧ poolBirth x a ≠ a ∧ ¬ P1302.readsTarget c a

/-- The interfaces of a caller which is kept whole, if its target were the slot t. -/
def wholeInputs (x : PalmSample) (a : S12.Address) (t : ℕ) : List (List (ℕ × ℕ)) :=
  match mosaicCaller x a with
  | none => []
  | some e =>
    let w := frameAt e.disk.boundary e.sourceIndex (e.disk.boundary.idxOf t)
    [(w.active :: w.left.reverse ++ [w.target]).zipIdx, sideLabels w .right]

/-- The interfaces of the chart x, with the targets T for the loose callers. -/
def ifaceWith (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (T : S12.Address → ℕ) (q : BoundaryPort) : List (ℕ × ℕ) :=
  match (requests c)[q.1]? with
  | some (.terminal a .start) => if q.2.1 = false ∧ Loose c x a then ((wholeInputs x a (T a))[q.2.2]?).getD []
      else chartInterface x P c.key.requests m q
  | _ => chartInterface x P c.key.requests m q

/-- The slot t of the map is what the caller a finds in the list l of its birth b. -/
def Finds (x : PalmSample) (b a : S12.Address) (l : List ℕ) (t : ℕ) : Prop :=
  ∃ i v d, TakenBy x b a l i ∧ l[i]? = some v ∧ mosaicCaller x b = some d ∧ d.originalRim[v]? = some t

/-- Everything of a good chart but its code; the clauses after `Balanced` hold for almost every map with a marked link. -/
def Draft (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop :=
  finiteMosaicAdmissible x P c.key.requests m ∧ c.key.Valid x ∧ H22.Balanced c P x m ∧
    x.2.2.2 = false ∧ 0 < palmBlue x ∧ S03.centralWindow (palmBlue x) (palmRed x) ∧ P1920.Aimed c x ∧ ∀ q, 0 < x.2.1.2 q ∧ x.2.1.2 q < 1

/-- Target lists which fit to the map x. Every caller which shows its target finds one; a target which a request reads stays what it is in x;
the list ends with the last target which is shown; and WITH THE NEW TARGETS THE CODE READ OFF THE INTERFACES IS c. -/
def FitsAt (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (G : S12.Address → Option (ℕ × List ℕ)) : Prop :=
  (∀ b ∈ P1302.callers c, (poolBirth x b ≠ b → G b = none) ∧ (poolBirth x b = b → ∃ l, G b = some (rimLen x b, l) ∧
    (∀ v ∈ l, v < rimLen x b) ∧
    (∀ a ∈ P1302.callers c, poolBirth x a = b → Shows c a b → ∃ i, TakenBy x b a l i ∧
      (P1302.readsTarget c a → targetPoolIndex x a = some i ∧ ∀ q, pool c x b = some q → l[i]? = q.2[i]?)) ∧
    (l ≠ [] → ∃ a ∈ P1302.callers c, poolBirth x a = b ∧ Shows c a b ∧ TakenBy x b a l (l.length - 1)))) ∧
  ∃ T : S12.Address → ℕ, (∀ a, Loose c x a → ∀ q, G (poolBirth x a) = some q → Finds x (poolBirth x a) a q.2 (T a)) ∧
    codeFrom c.key c.groups (ifaceWith c P m x T) = c

/-- Lists which fit to one typical map with the data of x (such maps exist for every live x: `P1893.draft_of`). -/
def ListsFit (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (G : S12.Address → Option (ℕ × List ℕ)) : Prop :=
  ∃ y ∈ H22.cls c P m x, Draft c P m y ∧ FitsAt c P m y G

/-- **THE SURGERY**, repaired. Let x be a chart of positive mass with the key k near a good scale.
(1) At every usual key k' near by there are twins of x, of positive mass: the same ranks, the marks at the same places.
(2) At the same key and marks, the nuisance data (decorations, runs, free terminal disks) and the target lists may be replaced by any
others which fit. (The own lists are allowed separately, so that nobody has to prove that they fit.) -/
def Surgery : Prop := OnScales fun c bound P =>
  ∃ (ok : ℕ → RawChartKey c → Prop) (U : Set ChartScales), Usual c P ok ∧ Full c P U ∧
    ∀ s ∈ U, ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀ : ℕ, ∀ j ≥ n₀, ∀ k, KeyFine c (P j) k → ok j k → keyScales c (P j) k ∈ V →
      ∀ m x, boundedChartMarks c bound m → Live c (P j) m x → rawChartKey c x (P j) m = k →
        (IsProper (spots c x (P j) m) → ∀ j' ≥ n₀, ∀ k', KeyFine c (P j') k' → ok j' k' → keyScales c (P j') k' ∈ V →
          ∃ u' v', boundedChartMarks c bound (u',m.2) ∧ IsProper v' ∧ Twin c k (m.2, spots c x (P j) m) k' (m.2, v') ∧
            pairLaw (P j') {y | Live c (P j') (u',m.2) y ∧ rawChartKey c y (P j') (u',m.2) = k' ∧ spots c y (P j') (u',m.2) = v'} ≠ 0) ∧
        ∀ n G, npMass c (P j) m x n ≠ 0 → Even c (P j) n → (G = pool c x ∨ ListsFit c (P j) m x G) →
          ∃ y ∈ box c (P j) m k (layout c (P j) m x, (P1302.callers c).map G) n, True

/-- `H22.twins_of` for the repaired statement. -/
theorem twins_of (h : Surgery) : TwinsExist := by
  intro c hc bound P hP hlim
  obtain ⟨ok, U, h1, h2, h3⟩ := h c hc bound P hP hlim
  refine ⟨ok, U, h1, h2, fun s hs => ?_⟩
  obtain ⟨V, hV, hsV, n₀, h4⟩ := h3 s hs
  refine ⟨V, hV, hsV, n₀, fun j hj j' hj' k k' f o f' o' q q' z hz => ?_⟩
  obtain ⟨⟨u, hb, hm⟩, hp⟩ := hz
  obtain ⟨r, v⟩ := z
  obtain ⟨x, ⟨hx, hxs⟩, hl⟩ : ∃ x, (x ∈ mapsAt c (P j) k (u,r) ∧ spots c x (P j) (u,r) = v) ∧ Live c (P j) (u,r) x := by
    by_contra hno
    push Not at hno
    refine hm (measure_mono_null (fun x hx => ?_) (ae_live (c := c) (P := P j) (m := (u,r))))
    exact ⟨hx.1.1, hno x hx⟩
  subst hxs
  obtain ⟨u', v', b1, b2, b3, b4⟩ := (h4 j hj k f o q (u,r) x hb hl hx.2).1 hp j' hj' k' f' o' q'
  refine ⟨(r, v'), ⟨⟨u', b1, fun h0 => b4 (measure_mono_null ?_ h0)⟩, b2⟩, b3⟩
  rintro y ⟨y1, y2, y3⟩
  exact ⟨⟨y1.1, y2⟩, y3⟩

/-- `H22.exchange_of` for the repaired statement. -/
theorem exchange_of (h : Surgery) : H22.Gap3 := by
  intro c hc bound P hP hlim
  obtain ⟨ok, U, h1, h2, h3⟩ := h c hc bound P hP hlim
  refine ⟨ok, U, h1, h2, fun s hs K _ δ _ => ?_⟩
  obtain ⟨V, hV, hsV, n₀, h4⟩ := h3 s hs
  refine ⟨V, hV, hsV, (eventually_ge_atTop n₀).mono fun j hj k hk hkV _ m hb x hx hxk n hn he => ?_⟩
  obtain ⟨y, hy, -⟩ := (h4 j hj k hk.1 hk.2 hkV m x hb hx hxk).2 n (pool c x) hn he (.inl rfl)
  exact ⟨y, hy⟩

/-- `H22.lists_of` with the repaired `ListsFit`: every fitting list occurs. -/
theorem lists_of (h : Surgery) : OnScales fun c bound P =>
    ∃ (ok : ℕ → RawChartKey c → Prop) (U : Set ChartScales), Usual c P ok ∧ Full c P U ∧
      AtKeys c P ok U fun _ j k => ∀ m, boundedChartMarks c bound m → ∀ x, Live c (P j) m x → rawChartKey c x (P j) m = k →
        Even c (P j) (npart c (P j) m x) → npMass c (P j) m x (npart c (P j) m x) ≠ 0 →
        ∀ G, ListsFit c (P j) m x G → (layout c (P j) m x, (P1302.callers c).map G) ∈ hiddenOf c (P j) m k := by
  intro c hc bound P hP hlim
  obtain ⟨ok, U, h1, h2, h3⟩ := h c hc bound P hP hlim
  refine ⟨ok, U, h1, h2, fun s hs K _ δ _ => ?_⟩
  obtain ⟨V, hV, hsV, n₀, h4⟩ := h3 s hs
  refine ⟨V, hV, hsV, (eventually_ge_atTop n₀).mono fun j hj k hk hkV _ m hb x hx hxk he hn G hG => ?_⟩
  obtain ⟨y, hy, -⟩ := (h4 j hj k hk.1 hk.2 hkV m x hb hx hxk).2 _ G hn he (.inr hG)
  exact ⟨y, hy.1, hy.2.1, hy.2.2.1⟩

end CriticalFK.P1893
#print axioms CriticalFK.P1893.twins_of
#print axioms CriticalFK.P1893.exchange_of
#print axioms CriticalFK.P1893.lists_of

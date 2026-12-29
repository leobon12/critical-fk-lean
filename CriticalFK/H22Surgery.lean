import CriticalFK.H22Plan
import CriticalFK.P1752Count

/-! H22. ONE common statement of the surgery on maps, and what follows from it: the twins of `P1752.Gap3` and the exchange of
`P1751.Gap3`, both for the repaired good event (`H22Defs`). The pools in its second half are what `P1751.Gap7` needs. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.H22
open I01 P1299 P1402
open P1751 (piecesOf rimLen NPart npart npMass Even AtKeys)
open P1752 (Mark Spot spots Twin)

/-- Realized pairs (ranks, spots) of one key, and the proper ones (`P1752.types`, `P1752.proper` for the repaired event). -/
def types (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (k : RawChartKey c) : Set (List ℕ × (Mark c → Spot)) :=
  {z | ∃ u, boundedChartMarks c bound (u,z.1) ∧ pairLaw P {x | x ∈ mapsAt c P k (u,z.1) ∧ spots c x P (u,z.1) = z.2} ≠ 0}
def IsProper {c : FiniteChartCode} (v : Mark c → Spot) : Prop := ∀ κ l, (v κ).2 = some l → (v κ).1 < l
def proper (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (k : RawChartKey c) : Set (List ℕ × (Mark c → Spot)) :=
  {z ∈ types c bound P k | IsProper z.2}

/-- `P1752.TwinsExist` for the repaired event. -/
def TwinsExist : Prop := OnScales fun c bound P =>
  ∃ (ok : ℕ → RawChartKey c → Prop) (U : Set ChartScales), Usual c P ok ∧ Full c P U ∧
    ∀ s ∈ U, ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀ : ℕ, ∀ j ≥ n₀, ∀ j' ≥ n₀, ∀ k k',
      KeyFine c (P j) k → ok j k → KeyFine c (P j') k' → ok j' k' →
      keyScales c (P j) k ∈ V → keyScales c (P j') k' ∈ V →
      ∀ z ∈ proper c bound (P j) k, ∃ z' ∈ proper c bound (P j') k', Twin c k z k' z'

/-- Entry number i of the list l of slots on the rim of the birth b is the first one which the caller a may take as its target. -/
def TakenBy (x : PalmSample) (b a : S12.Address) (l : List ℕ) (i : ℕ) : Prop :=
  let may := fun v : ℕ => ∃ d e t, mosaicCaller x b = some d ∧ mosaicCaller x a = some e ∧ d.originalRim[v]? = some t ∧
    t ∈ e.eligible ∧ t ≠ e.active
  (∃ v, l[i]? = some v ∧ may v) ∧ ∀ i' < i, ∀ v, l[i']? = some v → ¬ may v

/-- The interfaces of the other pieces which contain the slot w. -/
def portsAt (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (a : S12.Address) (w : ℕ) : Set BoundaryPort :=
  {q | (P1751.requests c)[q.1]? ≠ some (.terminal a .start) ∧ w ∈ (chartInterface x P c.key.requests m q).map Prod.fst}

/-- Place of a slot on the boundary of a caller, counted from its source. -/
def placeAt {n : ℕ+} {M : ST1.Decorated n} (e : FanCaller M) (w : ℕ) : ℕ :=
  (e.disk.boundary.idxOf w + e.disk.boundary.length - e.sourceIndex) % e.disk.boundary.length

/-- No interface of another piece ends between the slots t and t', nor within two steps of them. So the disk a, kept whole, has the same
incidences with the target t' as with the target t; on another arc the code of the chart would change. -/
def SameArc (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (a : S12.Address) (t t' : ℕ) : Prop :=
  ∃ e, mosaicCaller x a = some e ∧ ∀ w ∈ e.disk.boundary, min (placeAt e t) (placeAt e t') ≤ placeAt e w + 2 →
    placeAt e w ≤ max (placeAt e t) (placeAt e t') + 2 → portsAt c P m x a w = portsAt c P m x a t

/-- Target lists which fit to the chart x: every caller which shows its target finds one; a target which a request reads stays what
it is in x; a target which no request reads stays on its arc; and the list ends with the last target which is shown. -/
def ListsFit (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (G : S12.Address → Option (ℕ × List ℕ)) : Prop :=
  ∀ b ∈ P1302.callers c, (poolBirth x b ≠ b → G b = none) ∧ (poolBirth x b = b → ∃ l, G b = some (rimLen x b, l) ∧
    (∀ v ∈ l, v < rimLen x b) ∧
    (∀ a ∈ P1302.callers c, poolBirth x a = b → Shows c a b → ∃ i, TakenBy x b a l i ∧
      (P1302.readsTarget c a → targetPoolIndex x a = some i ∧ ∀ q, pool c x b = some q → l[i]? = q.2[i]?) ∧
      (¬ P1302.readsTarget c a → ∃ d e v t t', mosaicCaller x b = some d ∧ mosaicCaller x a = some e ∧ l[i]? = some v ∧
        d.originalRim[v]? = some t' ∧ e.target x.2.1 = some t ∧ SameArc c P m x a t t')) ∧
    (l ≠ [] → ∃ a ∈ P1302.callers c, poolBirth x a = b ∧ Shows c a b ∧ TakenBy x b a l (l.length - 1)))

/-- **THE SURGERY.** Let x be a chart of positive mass with the key k near a good scale.
(1) At every usual key k' near by there are twins of x, of positive mass: the same ranks, the marks at the same places.
(2) At the same key and marks, the nuisance data (decorations, runs, free terminal disks) and the target lists may be replaced by any
others which fit. (The own lists are allowed separately: a target of x may stand at the very end of its arc.) -/
def Surgery : Prop := OnScales fun c bound P =>
  ∃ (ok : ℕ → RawChartKey c → Prop) (U : Set ChartScales), Usual c P ok ∧ Full c P U ∧
    ∀ s ∈ U, ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀ : ℕ, ∀ j ≥ n₀, ∀ k, KeyFine c (P j) k → ok j k → keyScales c (P j) k ∈ V →
      ∀ m x, boundedChartMarks c bound m → Live c (P j) m x → rawChartKey c x (P j) m = k →
        (IsProper (spots c x (P j) m) → ∀ j' ≥ n₀, ∀ k', KeyFine c (P j') k' → ok j' k' → keyScales c (P j') k' ∈ V →
          ∃ u' v', boundedChartMarks c bound (u',m.2) ∧ IsProper v' ∧ Twin c k (m.2, spots c x (P j) m) k' (m.2, v') ∧
            pairLaw (P j') {y | Live c (P j') (u',m.2) y ∧ rawChartKey c y (P j') (u',m.2) = k' ∧ spots c y (P j') (u',m.2) = v'} ≠ 0) ∧
        ∀ n G, npMass c (P j) m x n ≠ 0 → Even c (P j) n → (G = pool c x ∨ ListsFit c (P j) m x G) →
          ∃ y ∈ box c (P j) m k (layout c (P j) m x, (P1302.callers c).map G) n, True

/-- The twins of `P1752.Gap3`. -/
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

/-- The exchange of the nuisance data: `P1751.Gap3` for the repaired event. -/
theorem exchange_of (h : Surgery) : Gap3 := by
  intro c hc bound P hP hlim
  obtain ⟨ok, U, h1, h2, h3⟩ := h c hc bound P hP hlim
  refine ⟨ok, U, h1, h2, fun s hs K _ δ _ => ?_⟩
  obtain ⟨V, hV, hsV, n₀, h4⟩ := h3 s hs
  refine ⟨V, hV, hsV, (eventually_ge_atTop n₀).mono fun j hj k hk hkV _ m hb x hx hxk n hn he => ?_⟩
  obtain ⟨y, hy, -⟩ := (h4 j hj k hk.1 hk.2 hkV m x hb hx hxk).2 n (pool c x) hn he (.inl rfl)
  exact ⟨y, hy⟩

/-- For the sum over the hidden data (`Gap7`): every fitting list occurs. -/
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

#print axioms twins_of
#print axioms exchange_of
#print axioms lists_of
end CriticalFK.H22

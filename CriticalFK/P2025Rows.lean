import CriticalFK.P2025Branch

/-! P2025: the rows `.transport` and `.threshold` of twin blocks: their form, their limits, and the matching of their numbers; `rows_of`: all rows convert if the branches do. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2025
open I01 P701 P1622 P1624 P1998

section rows
variable {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem transport_form {g : List ℕ} {h : ℕ} {r : SlotRowQuery} (hr : r ∈ transportRows x P h m g) : ∃ i ∈ g, ∃ u < 2, ∃ l ∈ g, ∃ v < 2, ∃ rev k,
    (r = .transport (i,true,u) (l,false,v) rev k ∨ r = .threshold (i,true,u) (l,false,v) rev k) ∧ SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ transportRows x P h m g := by
  obtain ⟨s, hs, hr⟩ := List.mem_flatMap.1 hr
  obtain ⟨t, ht, hr⟩ := List.mem_flatMap.1 hr
  obtain ⟨k, hk, hr⟩ := List.mem_flatMap.1 hr
  have mem : SlotRowQuery.transport s t (transportReversed (chartInterface x P h m s) (chartInterface x P h m t)) k ∈ transportRows x P h m g :=
    List.mem_flatMap.2 ⟨s, hs, List.mem_flatMap.2 ⟨t, ht, List.mem_flatMap.2 ⟨k, hk, List.mem_cons_self⟩⟩⟩
  obtain ⟨i, hi, hs⟩ := List.mem_flatMap.1 hs
  obtain ⟨l, hl, ht⟩ := List.mem_flatMap.1 ht
  simp only [piecePorts, List.mem_cons, List.not_mem_nil, or_false] at hs ht hr
  obtain ⟨u, hu, rfl⟩ : ∃ u < 2, s = (i,true,u) := by rcases hs with rfl | rfl <;> exact ⟨_, by norm_num, rfl⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v < 2, t = (l,false,v) := by rcases ht with rfl | rfl <;> exact ⟨_, by norm_num, rfl⟩
  exact ⟨i, hi, u, hu, l, hl, v, hv, _, k, hr, mem⟩

/-- A row of a block between two interfaces: both pieces are in its group. -/
theorem row_form (hx : c.Realized x P m) {r : SlotRowQuery} (hr : r ∈ c.rows[b]) (h : (∃ p q rev k, r = .transport p q rev k) ∨ ∃ p q rev k, r = .threshold p q rev k) :
    ∃ i ∈ c.groups.getD b.val [], ∃ u < 2, ∃ l ∈ c.groups.getD b.val [], ∃ v < 2, ∃ rev k,
      (r = .transport (i,true,u) (l,false,v) rev k ∨ r = .threshold (i,true,u) (l,false,v) rev k) ∧ SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b] := by
  rw [rows_eq hx b] at hr ⊢
  rw [List.mem_dedup, List.mem_append] at hr
  rcases hr with hr | hr
  · exfalso
    obtain ⟨j, -, hr⟩ := List.mem_flatMap.1 hr
    unfold pieceRows at hr
    split at hr
    · simp only [List.mem_append] at hr
      rcases hr with (hr | hr) | hr <;> split_ifs at hr <;> rcases h with ⟨p, q, rev, k, rfl⟩ | ⟨p, q, rev, k, rfl⟩ <;> simp at hr
    · simp at hr
  · obtain ⟨i, hi, u, hu, l, hl, v, hv, rev, k, h1, h2⟩ := transport_form hr
    exact ⟨i, hi, u, hu, l, hl, v, hv, rev, k, h1, List.mem_dedup.2 (List.mem_append_right _ h2)⟩
end rows

/-! ### One surface -/

/-- The scale grows, every row has its limit, and rows between interfaces have their form. -/
def Basics : SurfaceStatement := fun x L c b s =>
  Tendsto x.primary.scale atTop atTop ∧
  (∀ r ∈ c.rows[b], Tendsto (fun j => (((slotRowValue c.key (x.primary.finite j s.1) (x.primary.scale j) s.2 r).getD 0 : ℤ) : ℝ) / x.primary.scale j) atTop (𝓝 (rowValue c (L.cut c s).1 r))) ∧
  ∀ r ∈ c.rows[b], ((∃ p q rev k, r = .transport p q rev k) ∨ ∃ p q rev k, r = .threshold p q rev k) →
    ∃ i ∈ c.groups.getD b.val [], ∃ u < 2, ∃ l ∈ c.groups.getD b.val [], ∃ v < 2, ∃ rev k,
      (r = .transport (i,true,u) (l,false,v) rev k ∨ r = .threshold (i,true,u) (l,false,v) rev k) ∧ SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b]

theorem basics_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : OnSurfaces Basics := by
  intro κ Ω _ x T F L hb c hc _
  have hp := P599.marked_of_surface κ x hb.1
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨B, -, hg, hB⟩ := P1469.good_set h1 h3 hp
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
    (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (X.finite j)))
  filter_upwards [P1469.whole_ae h1 h3 hp hc hg hB bound, (ae_allCharts x.primary c _).1 (P1772.cut_limit h1 h3 hb hc) bound, ae_restrict_mem hS]
    with z a1 a2 hz b
  obtain ⟨w, hw⟩ := a1 hz
  obtain ⟨N, g, h⟩ := P1772.late_run (hw.strong hg X.scale) a2
  exact ⟨X.scale, fun r hr => (tendsto_add_atTop_iff_nat N).1 (row_tendsto hc.1 g h hr), fun r hr => row_form (h.real 0) hr⟩

/-! ### Twins -/
section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}
  {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ} {z a : ℂ} {e e' : LocalChartType} {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)}

theorem local_flip (h : SameLocal e e') : SameLocal e' e := ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.symm⟩

/-- The twin of a row between two interfaces is the row with the same number between the interfaces of the twins. -/
theorem transports_twin {q : Ω' × MosaicMarks} (hs : SameLocal e e') (hy : Basics y N e'.1 e'.2 q) {i i' l l' u v : ℕ} {rev : Bool} {k : ℕ} (hi : (groupOf e).idxOf i = (groupOf e').idxOf i')
    (hl : (groupOf e).idxOf l = (groupOf e').idxOf l') (h : SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ e.1.rows[e.2]) :
    SlotRowQuery.transport (i',true,u) (l',false,v) rev k ∈ e'.1.rows[e'.2] := by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem h
  have hlen : (e'.1.rows[e'.2]).length = (e.1.rows[e.2]).length := by have := congrArg List.length hs.2.2.1; simpa using this.symm
  obtain ⟨r', hr'⟩ : ∃ r', e'.1.rows[e'.2][n]? = some r' := ⟨_, List.getElem?_eq_getElem (hlen ▸ (List.getElem?_eq_some_iff.1 hn).1)⟩
  have h1 := local_row hs hn hr'
  have mr := List.mem_of_getElem? hr'
  cases r' with
  | transport p' q' rev' k' =>
    simp only [localRow, SlotRowQuery.transport.injEq, Prod.mk.injEq] at h1
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, rfl, rfl⟩ := h1
    obtain ⟨i2, hi2, u2, -, l2, hl2, v2, -, _, _, h2, -⟩ := hy.2.2 _ mr (.inl ⟨_, _, _, _, rfl⟩)
    simp only [reduceCtorEq, or_false, SlotRowQuery.transport.injEq] at h2
    obtain ⟨rfl, rfl, -, -⟩ := h2
    have b1 : i2 = i' := (List.idxOf_inj hi2).1 (a1.symm.trans hi)
    have b2 : l2 = l' := (List.idxOf_inj hl2).1 (a3.symm.trans hl)
    rw [← b1, ← b2]
    simp only [Prod.mk.injEq, true_and] at a2 a4
    rw [a2, a4]; exact mr
  | _ => simp [localRow] at h1

/-- One side of `branch_twin` from the statements on one surface. -/
theorem side_of {c : FiniteChartCode} {b : Fin c.blocks} {s : Ω × MosaicMarks} (h1 : Basics x L c b s) (h2 : PlacesGiveLabels x L c b s) (h3 : BranchShape x L c b s) {p p' : BoundaryPort} {rev : Bool}
    {R : ℕ → Prop} (hR : ∀ k, R k ↔ SlotRowQuery.transport p p' rev k ∈ c.rows[b]) (hk : ∃ k, R k) {V : ℕ → ℝ} (hV : ∀ k, V k = rowValue c (L.cut c s).1 (.transport p p' rev k)) :
    Side x c s p p' rev R ((HasKind c IsSweep p.1 ∨ HasKind c IsRing p.1) ∧ (HasKind c IsSweep p'.1 ∨ HasKind c IsTerminal p'.1)) V := by
  have hk' : ∃ k, SlotRowQuery.transport p p' rev k ∈ c.rows[b] := hk.imp fun k => (hR k).1
  have h4 := h3 p p' rev hk'
  constructor
  · exact h1.1
  · exact h2 p p' rev hk'
  · exact fun k hk => h4.1 k ((hR k).1 hk)
  · exact fun k k' hkk h h' => h4.2.1 k k' hkk ((hR k).1 h) ((hR k').1 h')
  · intro w α ω hA
    obtain ⟨b1, b2, k, b3, b4⟩ := h4.2.2.1 w α ω hA
    exact ⟨⟨b1, b2⟩, k, (hR k).2 b3, b4⟩
  · exact fun k k' ω ω' v h h' => h4.2.2.2 k k' ω ω' v ((hR k).1 h) ((hR k').1 h')
  · intro k hk
    have h5 := h1.2.1 (.transport p p' rev k) ((hR k).1 hk)
    rw [← hV k] at h5
    simp only [slotRowValue] at h5
    exact h5

/-- **Transports convert.** -/
theorem transport_convert (ht : 0 < t) (ha : a ≠ 0) (hs : SameLocal e e') (bx : Basics x L e.1 e.2 q.1) (by' : Basics y N e'.1 e'.2 q.2)
    (lx : PlacesGiveLabels x L e.1 e.2 q.1) (ly : PlacesGiveLabels y N e'.1 e'.2 q.2) (sx : BranchShape x L e.1 e.2 q.1) (sy : BranchShape y N e'.1 e'.2 q.2)
    (r1 : SweepRims x y L N t z a e e' q) (r2 : RingRims x y L N t z a e e' q) (r3 : TerminalRims x y L N t z a e e' q) (r4 : ShortBranches x y L N t z a e e' q)
    {i i' l l' u v : ℕ} {rev : Bool} {k : ℕ} (hu : u < 2) (hv : v < 2) (hi : (groupOf e).idxOf i = (groupOf e').idxOf i') (hl : (groupOf e).idxOf l = (groupOf e').idxOf l')
    (mi : i ∈ groupOf e) (ml : l ∈ groupOf e) (mi' : i' ∈ groupOf e') (ml' : l' ∈ groupOf e') (hk : SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ e.1.rows[e.2]) :
    rowValue e'.1 (N.cut e'.1 q.2).1 (.transport (i',true,u) (l',false,v) rev k) = rowValue e.1 (L.cut e.1 q.1).1 (.transport (i,true,u) (l,false,v) rev k) / t := by
  have iff : ∀ k, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ e.1.rows[e.2] ↔ SlotRowQuery.transport (i',true,u) (l',false,v) rev k ∈ e'.1.rows[e'.2] := fun k =>
    ⟨transports_twin hs by' hi hl, transports_twin (local_flip hs) bx hi.symm hl.symm⟩
  have g1 := List.getElem?_idxOf mi
  have g1' := List.getElem?_idxOf mi'
  have g2 := List.getElem?_idxOf ml
  have g2' := List.getElem?_idxOf ml'
  rw [← hi] at g1'
  rw [← hl] at g2'
  obtain ⟨R, hR⟩ : ∃ R : ℕ → Prop, ∀ k, R k ↔ SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ e.1.rows[e.2] := ⟨_, fun _ => Iff.rfl⟩
  have hR' : ∀ k, R k ↔ SlotRowQuery.transport (i',true,u) (l',false,v) rev k ∈ e'.1.rows[e'.2] := fun k => (hR k).trans (iff k)
  obtain ⟨V, hV⟩ : ∃ V : ℕ → ℝ, ∀ k, V k = rowValue e.1 (L.cut e.1 q.1).1 (.transport (i,true,u) (l,false,v) rev k) := ⟨_, fun _ => rfl⟩
  obtain ⟨V', hV'⟩ : ∃ V' : ℕ → ℝ, ∀ k, V' k = rowValue e'.1 (N.cut e'.1 q.2).1 (.transport (i',true,u) (l',false,v) rev k) := ⟨_, fun _ => rfl⟩
  have hk1 := (hR k).2 hk
  have Sx := side_of bx lx sx hR ⟨k, hk1⟩ hV
  have Sy := side_of by' ly sy hR' ⟨k, hk1⟩ hV'
  have hfin : {k | R k}.Finite := by
    have : {k | R k} = (fun k => SlotRowQuery.transport (i,true,u) (l,false,v) rev k) ⁻¹' {r | r ∈ e.1.rows[e.2]} := ext hR
    rw [this]
    exact (List.finite_toSet (e.1.rows[e.2])).preimage fun a _ b _ h => by simpa using h
  rw [← hV, ← hV']
  refine branch_twin ht hfin Sx Sy ?_ ?_ k hk1
  · rintro ⟨k1, k2⟩ δ α ω
    refine overlap_convert (z := z) ht ha ?_ ?_
    · rcases k1 with k1 | k1
      · exact r1.1 _ i i' g1 g1' k1 u hu
      · exact r2 _ i i' g1 g1' k1 u hu
    · rcases k2 with k2 | k2
      · exact r1.2 _ l l' g2 g2' k2 v hv
      · exact r3 _ l l' g2 g2' k2 v hv
  · intro k ω hk hl hn
    obtain ⟨k', b1, b2, b3, b4⟩ := r4 _ _ i i' l l' g1 g1' g2 g2' u v rev k ω _ ((hR k).1 hk) hl (Sx.vals k hk) hn
    exact ⟨k', (hR' k').2 b1, b2, b3, b4⟩

/-- **All rows of twin blocks convert.** -/
theorem rows_of (ht : 0 < t) (ha : a ≠ 0) (hs : SameLocal e e') (ex : EasyRows x L e.1 e.2 q.1) (ey : EasyRows y N e'.1 e'.2 q.2) (bx : Basics x L e.1 e.2 q.1) (by' : Basics y N e'.1 e'.2 q.2)
    (lx : PlacesGiveLabels x L e.1 e.2 q.1) (ly : PlacesGiveLabels y N e'.1 e'.2 q.2) (sx : BranchShape x L e.1 e.2 q.1) (sy : BranchShape y N e'.1 e'.2 q.2)
    (r1 : SweepRims x y L N t z a e e' q) (r2 : RingRims x y L N t z a e e' q) (r3 : TerminalRims x y L N t z a e e' q) (r4 : ShortBranches x y L N t z a e e' q)
    (hT : TwinTrees x y L N t e e' q) (hS : TwinSweeps x y L N t e e' q) {n : ℕ} {r r'} (hr : e.1.rows[e.2][n]? = some r) (hr' : e'.1.rows[e'.2][n]? = some r') (ho : ∀ j, r ≠ .outer j) :
    rowValue e'.1 (N.cut e'.1 q.2).1 r' = rowValue e.1 (L.cut e.1 q.1).1 r / t := by
  have mr := List.mem_of_getElem? hr
  have mr' := List.mem_of_getElem? hr'
  have h1 := local_row hs hr hr'
  cases r with
  | outer j => exact absurd rfl (ho j)
  | left i => exact easy_twin ht hs hT hS ex ey hr hr' (.inl ⟨i, rfl⟩)
  | right i => exact easy_twin ht hs hT hS ex ey hr hr' (.inr (.inl ⟨i, rfl⟩))
  | terminal i => exact easy_twin ht hs hT hS ex ey hr hr' (.inr (.inr ⟨i, rfl⟩))
  | transport p p2 rev k =>
    obtain ⟨i, mi, u, hu, l, ml, v, hv, rev1, k1, h2, h3⟩ := bx.2.2 _ mr (.inl ⟨_, _, _, _, rfl⟩)
    simp only [reduceCtorEq, or_false, SlotRowQuery.transport.injEq] at h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
    cases r' with
    | transport p' p2' rev' k' =>
      obtain ⟨i', mi', u', -, l', ml', v', -, rev1, k1, h2, -⟩ := by'.2.2 _ mr' (.inl ⟨_, _, _, _, rfl⟩)
      simp only [reduceCtorEq, or_false, SlotRowQuery.transport.injEq] at h2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
      simp only [localRow, SlotRowQuery.transport.injEq, Prod.mk.injEq, true_and] at h1
      obtain ⟨⟨a1, rfl⟩, ⟨a3, rfl⟩, rfl, rfl⟩ := h1
      exact transport_convert ht ha hs bx by' lx ly sx sy r1 r2 r3 r4 hu hv a1 a3 mi ml mi' ml' h3
    | _ => simp [localRow] at h1
  | threshold p p2 rev k =>
    obtain ⟨i, mi, u, hu, l, ml, v, hv, rev1, k1, h2, h3⟩ := bx.2.2 _ mr (.inr ⟨_, _, _, _, rfl⟩)
    simp only [reduceCtorEq, false_or, SlotRowQuery.threshold.injEq] at h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
    cases r' with
    | threshold p' p2' rev' k' =>
      obtain ⟨i', mi', u', -, l', ml', v', -, rev1, k1, h2, -⟩ := by'.2.2 _ mr' (.inr ⟨_, _, _, _, rfl⟩)
      simp only [reduceCtorEq, false_or, SlotRowQuery.threshold.injEq] at h2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
      simp only [localRow, SlotRowQuery.threshold.injEq, Prod.mk.injEq, true_and] at h1
      obtain ⟨⟨a1, rfl⟩, ⟨a3, rfl⟩, rfl, rfl⟩ := h1
      -- a threshold has the value of its transport
      have t1 : ∀ c S p q rev k, rowValue c S (.threshold p q rev k) = rowValue c S (.transport p q rev k) := fun c S p q rev k => by
        unfold rowValue; rw [P552.thresholdRow_eq_transportRow]
      rw [t1, t1]
      exact transport_convert ht ha hs bx by' lx ly sx sy r1 r2 r3 r4 hu hv a1 a3 mi ml mi' ml' h3
    | _ => simp [localRow] at h1
end

end CriticalFK.P2025

import CriticalFK.P2025Term
import CriticalFK.P1998Entries

/-! P2025: the rows `.left`, `.right`, `.terminal` of twin blocks: on one surface they are read from sweeps and entries (`easy_ae`), and rows with one
number in twin blocks ask for sweeps, terminals with one number (`SameLocal`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2025
open I01 P701 P1622 P1624 P1998

/-- The group of a block. -/
abbrev groupOf (e : LocalChartType) : List ℕ := e.1.groups.getD e.2.val []

section rows
variable {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem rows_eq (hx : c.Realized x P m) (b : Fin c.blocks) : c.rows[b] = ((c.groups.getD b.val []).flatMap (pieceRows c.key.requests) ++
    transportRows x P c.key.requests m (c.groups.getD b.val [])).dedup := by
  have hs := P552.realized_rows c x P m hx
  have hb : b.val < c.groups.length := by
    have hb := b.isLt
    change b.val < c.rows.length at hb
    simpa only [hs, List.length_map] using hb
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  simpa only [Fin.getElem_fin, List.getElem?_eq_getElem b.isLt, List.getElem?_map, List.getElem?_eq_getElem hb, Option.map_some, Option.some.injEq] using
    congrArg (fun rows => rows[b.val]?) hs

/-- Both sides of a sweep are rows of its block. -/
theorem both_sides (hx : c.Realized x P m) {r : ℕ} (h : SlotRowQuery.left r ∈ c.rows[b] ∨ SlotRowQuery.right r ∈ c.rows[b]) :
    SlotRowQuery.left r ∈ c.rows[b] ∧ SlotRowQuery.right r ∈ c.rows[b] := by
  rw [rows_eq hx b] at h ⊢
  have key : (∃ i ∈ c.groups.getD b.val [], ∃ q, (mosaicRequests c.key.requests)[i]? = some q ∧ q.isSweep = true ∧
      r = sweepRank (mosaicRequests c.key.requests) i) := by
    have : ∀ z, (z = SlotRowQuery.left r ∨ z = SlotRowQuery.right r) → z ∈ ((c.groups.getD b.val []).flatMap (pieceRows c.key.requests) ++
        transportRows x P c.key.requests m (c.groups.getD b.val [])).dedup → (∃ i ∈ c.groups.getD b.val [], ∃ q, (mosaicRequests c.key.requests)[i]? = some q ∧
          q.isSweep = true ∧ r = sweepRank (mosaicRequests c.key.requests) i) := by
      intro z hz h
      rw [List.mem_dedup, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
        refine ⟨j, hj, ?_⟩
        unfold pieceRows at h
        split at h
        · rename_i q hq
          simp only [List.mem_append] at h
          rcases h with (h | h) | h
          · split_ifs at h <;> rcases hz with rfl | rfl <;> simp at h
          · split_ifs at h with ht
            · exact ⟨q, hq, ht, by rcases hz with rfl | rfl <;> simpa using h⟩
            · simp at h
          · split_ifs at h <;> rcases hz with rfl | rfl <;> simp at h
        · simp at h
      · obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
        obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
        obtain ⟨r, _, h⟩ := List.mem_flatMap.mp h
        rcases hz with rfl | rfl <;> simp at h
    rcases h with h | h
    · exact this _ (.inl rfl) h
    · exact this _ (.inr rfl) h
  obtain ⟨i, hi, q, hq, hs, rfl⟩ := key
  constructor <;>
  · refine List.mem_dedup.2 (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hi, ?_⟩))
    unfold pieceRows
    rw [hq]
    simp [hs]

theorem layout_of_left {r : ℕ} (h : SlotRowQuery.left r ∈ c.rows[b]) : r ∈ (compiledLayout c b).sweeps := by
  simp only [compiledLayout, List.mem_dedup, List.mem_filterMap]
  exact ⟨_, h, rfl⟩

theorem layout_of_terminal {r : ℕ} (h : SlotRowQuery.terminal r ∈ c.rows[b]) : r ∈ (compiledLayout c b).terminals := by
  simp only [compiledLayout, List.mem_dedup, List.mem_filterMap]
  exact ⟨_, h, rfl⟩

end rows

/-! ### One surface -/

/-- The rows of sweeps and terminals are read from the sweeps and the entries of the block. -/
def EasyRows : SurfaceStatement := fun _ L c b s =>
  (∀ r, SlotRowQuery.left r ∈ c.rows[b] ∨ SlotRowQuery.right r ∈ c.rows[b] → r ∈ (compiledLayout c b).sweeps ∧
    EndsAt ((L.cut c s).1.2.2 r) (WithLp.toLp 2 ![rowValue c (L.cut c s).1 (.left r), rowValue c (L.cut c s).1 (.right r)])) ∧
  (∀ ι i, (compiledLayout c b).terminals[ι]? = some i → rowValue c (L.cut c s).1 (.terminal i) = nodePerimeter (trees L c b s ι [])) ∧
  ∀ i, SlotRowQuery.terminal i ∈ c.rows[b] → i ∈ c.groups.getD b.val []

theorem easy_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : OnSurfaces EasyRows := by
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
  refine ⟨fun r hr => ?_, fun ι i hi => row_terminal hc.1 g h hi, fun i hi => ?_⟩
  · have h5 := both_sides (h.real 0) hr
    exact ⟨layout_of_left h5.1, row_left hc.1 g h h5 (layout_of_left h5.1)⟩
  · obtain ⟨⟨g', hg', hi'⟩, -⟩ := P1118.terminal_group (h.real 0) hi
    rw [List.getD_eq_getElem?_getD, hg']; exact hi'

/-! ### Rows with one number -/

theorem absent_perimeter (u : Unit) : nodePerimeter (.inl u) = 0 := by
  change nodePath (.inl u) 0 0 + nodePath (.inl u) 0 1 = 0
  rw [show nodePath (.inl u) 0 = 0 from ?_]
  · simp
  · change stepWordPath 0 [] 0 = 0
    ext k; fin_cases k <;> simp [stepWordPath, GMCTilings.stepPath] <;> split_ifs <;> simp [GMCTilings.stepFun]

theorem dedup_map {A B : Type} [DecidableEq A] [DecidableEq B] {f : A → B} : ∀ {l : List A}, (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) →
    (l.map f).dedup = l.dedup.map f
  | [], _ => rfl
  | a :: l, h => by
    have ih := dedup_map (f := f) (l := l) fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons]
    by_cases ha : a ∈ l
    · rw [List.dedup_cons_of_mem ha, List.dedup_cons_of_mem (List.mem_map_of_mem ha), ih]
    · rw [List.dedup_cons_of_notMem ha, List.dedup_cons_of_notMem, ih, List.map_cons]
      intro h'
      obtain ⟨b, hb, he⟩ := List.mem_map.1 h'
      exact ha (h b (List.mem_cons_of_mem _ hb) a List.mem_cons_self he ▸ hb)

/-- Row number k in both blocks. -/
theorem local_row {e e' : LocalChartType} (hs : SameLocal e e') {k : ℕ} {r r'} (hr : e.1.rows[e.2][k]? = some r) (hr' : e'.1.rows[e'.2][k]? = some r') :
    localRow e r = localRow e' r' := by
  have h := congrArg (fun l => l[k]?) hs.2.2.1
  simp only [List.getElem?_map, hr, hr', Option.map_some] at h
  exact Option.some.inj h

/-- The terminals of twin blocks have one list of numbers. -/
theorem terminals_twin {e e' : LocalChartType} (hs : SameLocal e e') (h : ∀ i, SlotRowQuery.terminal i ∈ e.1.rows[e.2] → i ∈ groupOf e)
    (h' : ∀ i, SlotRowQuery.terminal i ∈ e'.1.rows[e'.2] → i ∈ groupOf e') :
    (compiledLayout e.1 e.2).terminals.map (groupOf e).idxOf = (compiledLayout e'.1 e'.2).terminals.map (groupOf e').idxOf := by
  have key : ∀ (e : LocalChartType), (∀ i, SlotRowQuery.terminal i ∈ e.1.rows[e.2] → i ∈ groupOf e) →
      (compiledLayout e.1 e.2).terminals.map (groupOf e).idxOf =
        ((e.1.rows[e.2].map (localRow e)).filterMap fun q => match q with | .terminal i => some i | _ => none).dedup := by
    intro e h
    have h1 : ((e.1.rows[e.2].map (localRow e)).filterMap fun q => match q with | .terminal i => some i | _ => none) =
        (e.1.rows[e.2].filterMap fun q => match q with | .terminal i => some i | _ => none).map (groupOf e).idxOf := by
      rw [List.filterMap_map, List.map_filterMap]
      congr 1; funext q; cases q <;> rfl
    rw [h1, dedup_map]
    · simp only [compiledLayout]; congr!
    · have mem : ∀ a ∈ (e.1.rows[e.2].filterMap fun q => match q with | .terminal i => some i | _ => none), a ∈ groupOf e := by
        intro a ha
        obtain ⟨q, hq, hqa⟩ := List.mem_filterMap.1 ha
        cases q <;> simp only [reduceCtorEq, Option.some.injEq] at hqa
        subst hqa; exact h _ hq
      intro a ha b _ hab
      exact (List.idxOf_inj (mem a ha)).1 hab
  rw [key e h, key e' h', hs.2.2.1]

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}
  {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ} {e e' : LocalChartType} {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)}

/-- **Ends of sweeps and perimeters of terminals convert.** -/
theorem easy_twin (ht : 0 < t) (hs : SameLocal e e') (hT : TwinTrees x y L N t e e' q) (hS : TwinSweeps x y L N t e e' q)
    (hx : EasyRows x L e.1 e.2 q.1) (hy : EasyRows y N e'.1 e'.2 q.2) {k : ℕ} {r r'} (hr : e.1.rows[e.2][k]? = some r)
    (hr' : e'.1.rows[e'.2][k]? = some r') (h : (∃ i, r = .left i) ∨ (∃ i, r = .right i) ∨ ∃ i, r = .terminal i) :
    rowValue e'.1 (N.cut e'.1 q.2).1 r' = rowValue e.1 (L.cut e.1 q.1).1 r / t := by
  have hl := local_row hs hr hr'
  have mr := List.mem_of_getElem? hr
  have mr' := List.mem_of_getElem? hr'
  have sweep : ∀ i i', (compiledLayout e.1 e.2).sweeps.idxOf i = (compiledLayout e'.1 e'.2).sweeps.idxOf i' →
      (SlotRowQuery.left i ∈ e.1.rows[e.2] ∨ SlotRowQuery.right i ∈ e.1.rows[e.2]) →
      (SlotRowQuery.left i' ∈ e'.1.rows[e'.2] ∨ SlotRowQuery.right i' ∈ e'.1.rows[e'.2]) →
      rowValue e'.1 (N.cut e'.1 q.2).1 (.left i') = rowValue e.1 (L.cut e.1 q.1).1 (.left i) / t ∧
      rowValue e'.1 (N.cut e'.1 q.2).1 (.right i') = rowValue e.1 (L.cut e.1 q.1).1 (.right i) / t := by
    intro i i' hii h1 h2
    obtain ⟨m1, v1⟩ := hx.1 i h1
    obtain ⟨m2, v2⟩ := hy.1 i' h2
    have g1 := List.getElem?_idxOf m1
    have g2 := List.getElem?_idxOf m2
    rw [← hii] at g2
    rw [(hS _ i i' g1 g2).2] at v2
    have h3 := v2.unique (v1.convert ht)
    have a := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h3
    have b := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h3
    simp only [PiLp.smul_apply, smul_eq_mul] at a b
    refine ⟨?_, ?_⟩
    · rw [div_eq_inv_mul]; simpa using a
    · rw [div_eq_inv_mul]; simpa using b
  rcases h with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · cases r' <;> simp only [localRow, reduceCtorEq, SlotRowQuery.left.injEq] at hl
    exact (sweep _ _ hl (.inl mr) (.inl mr')).1
  · cases r' <;> simp only [localRow, reduceCtorEq, SlotRowQuery.right.injEq] at hl
    exact (sweep _ _ hl (.inr mr) (.inr mr')).2
  · cases r' <;> simp only [localRow, reduceCtorEq, SlotRowQuery.terminal.injEq] at hl
    rename_i i'
    obtain ⟨ι, hι⟩ := List.getElem?_of_mem (layout_of_terminal mr)
    have h1 := congrArg (fun l => l[ι]?) (terminals_twin hs hx.2.2 hy.2.2)
    simp only [List.getElem?_map, hι, Option.map_some] at h1
    obtain ⟨i'', hι', h2⟩ := Option.map_eq_some_iff.1 h1.symm
    have h3 : i' = i'' := (List.idxOf_inj (hy.2.2 _ mr')).1 (hl.symm.trans h2.symm)
    subst h3
    rw [hx.2.1 ι i hι, hy.2.1 ι i' hι', hT ι]
    unfold convertTree
    cases trees L e.1 e.2 q.1 ι [] with
    | inl u => exact (absent_perimeter _).trans (by rw [absent_perimeter, zero_div])
    | inr v =>
      change convertPath t v.2.2.2.2.2.2.1 0 0 + convertPath t v.2.2.2.2.2.2.1 0 1 = (v.2.2.2.2.2.2.1 0 0 + v.2.2.2.2.2.2.1 0 1) / t
      rw [P597.convertPath_apply t ht, mul_zero]
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
end

end CriticalFK.P2025

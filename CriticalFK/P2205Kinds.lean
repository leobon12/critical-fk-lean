import CriticalFK.P2205Defs

/-! P2205: `kinds_ae`: rows run from passages and rings to passages, terminals and jumps. `Twin`: what the assembly uses of two twins; kinds and rows of twins. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2205
open I01 P701 P1622 P1624 P1998 P2025

section
variable {c : FiniteChartCode} {b : Fin c.blocks} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem piece_request {h i : ℕ} {z : MosaicPiece x} (hz : (finiteMosaicPieces x P h m)[i]? = some z) : (mosaicRequests h)[i]? = some z.request := by
  simp only [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  rw [hr]
  cases r <;> simp only [Function.comp_apply, readMosaicPiece] <;> (try split) <;> rfl

/-- An interface which is not empty belongs to a piece. -/
theorem port_piece {h : ℕ} {q : BoundaryPort} {a} (ha : a ∈ chartInterface x P h m q) : ∃ z : MosaicPiece x, (mosaicRequests h)[q.1]? = some z.request ∧ (if q.2.1 then z.outputs else z.inputs) ≠ [] := by
  unfold chartInterface at ha
  split at ha
  · simp at ha
  · rename_i z hz
    refine ⟨z, piece_request hz, fun h => ?_⟩
    rw [h] at ha; simp at ha

theorem row_kinds (hx : c.Realized x P m) {i u l v rev k} (hr : SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b]) :
    (HasKind c IsSweep i ∨ HasKind c IsRing i) ∧ (HasKind c IsSweep l ∨ HasKind c IsTerminal l ∨ HasKind c IsJump l) := by
  rw [rows_eq hx b, List.mem_dedup, List.mem_append] at hr
  rcases hr with hr | hr
  · exfalso
    obtain ⟨j, -, hr⟩ := List.mem_flatMap.1 hr
    unfold pieceRows at hr
    split at hr
    · simp only [List.mem_append] at hr
      rcases hr with (hr | hr) | hr <;> split_ifs at hr <;> simp at hr
    · simp at hr
  obtain ⟨p, -, hr⟩ := List.mem_flatMap.1 hr
  obtain ⟨q, -, hr⟩ := List.mem_flatMap.1 hr
  obtain ⟨k', hk, hr⟩ := List.mem_flatMap.1 hr
  simp only [List.mem_cons, SlotRowQuery.transport.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hr
  obtain ⟨rfl, rfl, -, -⟩ := hr
  rw [List.mem_range] at hk
  obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt hk)
  unfold transportValues at hw
  rw [List.mem_dedup] at hw
  obtain ⟨a, ha, hw⟩ := List.mem_flatMap.1 hw
  obtain ⟨d, hd, -⟩ := List.mem_map.1 hw
  obtain ⟨z, h1, h2⟩ := port_piece ha
  obtain ⟨z', h3, h4⟩ := port_piece (List.mem_filter.1 hd).1
  simp only [↓reduceIte, Bool.false_eq_true] at h2 h4
  constructor
  · unfold MosaicPiece.outputs at h2
    cases e : z.request <;> rw [e] at h1 <;> simp only [e, ne_eq, not_true_eq_false] at h2
    · exact .inl ⟨_, h1, rfl⟩
    · exact .inr ⟨_, h1, rfl⟩
    · exact .inr ⟨_, h1, rfl⟩
    · exact .inr ⟨_, h1, rfl⟩
  · unfold MosaicPiece.inputs at h4
    cases e : z'.request <;> rw [e] at h3 <;> simp only [e, ne_eq, not_true_eq_false] at h4
    · exact .inl ⟨_, h3, rfl⟩
    · exact .inr (.inr ⟨_, h3, rfl⟩)
    · exact .inr (.inr ⟨_, h3, rfl⟩)
    · exact .inr (.inr ⟨_, h3, rfl⟩)
    · exact .inr (.inl ⟨_, h3, _, _, rfl⟩)
end

theorem kinds_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : OnSurfaces RowKinds := by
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
  exact fun i u l v rev k hr => row_kinds (h.real 0) hr

/-! ### Kinds of twins -/

/-- A property which only depends on the number of the kind. -/
def ByKind (K : MosaicRequest → Prop) : Prop := ∀ r r', requestKind r = requestKind r' → (K r ↔ K r')

theorem sweep_byKind : ByKind IsSweep := by intro r r' h; cases r <;> cases r' <;> simp_all [requestKind, IsSweep, MosaicRequest.isSweep]
theorem ring_byKind : ByKind IsRing := by intro r r' h; cases r <;> cases r' <;> simp_all [requestKind, IsRing, MosaicRequest.isChunk]
theorem jump_byKind : ByKind IsJump := by intro r r' h; cases r <;> cases r' <;> simp_all [requestKind, IsJump, MosaicRequest.isJump]
theorem terminal_byKind : ByKind IsTerminal := by intro r r' h; cases r <;> cases r' <;> simp_all [requestKind, IsTerminal]

theorem kind_twin {e e' : LocalChartType} (hs : SameLocal e e') {K : MosaicRequest → Prop} (hK : ByKind K) {n i i' : ℕ} (hi : (groupOf e)[n]? = some i) (hi' : (groupOf e')[n]? = some i') :
    HasKind e.1 K i → HasKind e'.1 K i' := by
  rintro ⟨r, hr, h⟩
  have h1 := congrArg (·[n]?) hs.2.1
  change (((groupOf e).map _)[n]?) = (((groupOf e').map _)[n]?) at h1
  simp only [List.getElem?_map, hi, hi', Option.map_some, hr, Option.some.injEq] at h1
  obtain ⟨r', hr', h2⟩ := Option.map_eq_some_iff.1 h1.symm
  exact ⟨r', hr', (hK _ _ (congrArg Prod.fst h2).symm).1 h⟩

end CriticalFK.P2205

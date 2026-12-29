import CriticalFK.P875Weights

/-! P875: slot counts for the CORRECTED bridge interface (`P876.pieceInputs`). Coordinates are
counted in `P875Weights`. New here: the consumer positions of a bridge, and the root slot of a
birth is special (across a reversed ring interface it would be counted twice). -/
noncomputable section
open Set CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P875
open I01

section Sample
variable (h : ℕ) (x : PalmSample) (P : ℝ) (m : MosaicMarks)

/-- Full lists before filtering; a bridge consumes its two slots at position 0. -/
def fullPorts {x : PalmSample} (p : MosaicPiece x) (output : Bool) : List (List (ℕ × ℕ)) :=
  if output then rawPorts p true else match p.request with
    | .bridge _ _ => P876.pieceInputs p
    | _ => rawPorts p false

def fullInterface (q : BoundaryPort) : List (ℕ × ℕ) :=
  match (finiteMosaicPieces x P h m)[q.1]? with
  | none => []
  | some p => ((fullPorts p q.2.1)[q.2.2]?).getD []

/-- The first common occurrence on the r-th branch, with its two positions. -/
def matched (s t : BoundaryPort) (rev : Bool) (r : ℕ) : Option ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((P876.interface x P h m s).flatMap fun a =>
    ((P876.interface x P h m t).filter (fun b => b.1 = a.1)).map fun b => (a,b)).find?
    fun q => some ((q.2.2 : ℤ) - (if rev then -1 else 1) * (q.1.2 : ℤ)) =
      (transportValues (P876.interface x P h m s) (P876.interface x P h m t) rev)[r]?

/-- Weight up to the matched slot in the consumer, minus (reversed: plus) in the source. In the
reversed case the source count is strict, so the matched slot itself is counted once. -/
def branchCount (s t : BoundaryPort) (rev : Bool) (r : ℕ) : Weight →ₗ[ℤ] ℤ :=
  match matched h x P m s t rev r with
  | none => 0
  | some (a,b) =>
    total (((fullInterface h x P m t).filter (fun q => q.2 ≤ b.2)).map Prod.fst) +
      if rev then total (((fullInterface h x P m s).filter (fun q => q.2 < a.2)).map Prod.fst)
      else - total (((fullInterface h x P m s).filter (fun q => q.2 ≤ a.2)).map Prod.fst)

def countOf : SlotRowQuery → Weight →ₗ[ℤ] ℤ
  | .transport s t rev r | .threshold s t rev r => branchCount h x P m s t rev r
  | q => queryCount h x P m q

/-- Distinguished slots: those of `Special` and the roots of the birth rims. -/
def Marked (marks : List BirthMark) (n : ℕ) : Prop :=
  Special h x P m marks n ∨
    ∃ k ∈ marks, ∃ c, mosaicCaller x k.1 = some c ∧ c.disk.boundary[0]? = some n

end Sample

section Code
variable (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)

def rowsCount : Weight →ₗ[ℤ] ((b : Fin c.blocks) → IntVec (c.dim b)) :=
  LinearMap.pi fun b => LinearMap.pi fun i => countOf c.key.requests x P m c.rows[b][i]

/-- Balanced weights without a distinguished slot. -/
def balanced : Submodule ℤ Weight where
  carrier := {w | (∀ n, Marked c.key.requests x P m c.key.marks n → w n = 0) ∧
    ∀ j < c.key.schema.chunks, ringCount c.key.requests x P m false j w =
      ringCount c.key.requests x P m true j w}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    exact ⟨fun n hn => by rw [Finsupp.add_apply, h₁ n hn, h₃ n hn, add_zero],
      fun j hj => by rw [map_add, map_add, h₂ j hj, h₄ j hj]⟩
  smul_mem' := by
    rintro t a ⟨h₁, h₂⟩
    exact ⟨fun n hn => by rw [Finsupp.smul_apply, h₁ n hn, smul_zero],
      fun j hj => by rw [map_smul, map_smul, h₂ j hj]⟩

end Code

/-- A compilable code of the corrected chain has a realization. -/
theorem compilable_realized (c : FiniteChartCode) (hc : P876.Compilable c) :
    ∃ x P m, P876.Realized c x P m := by
  by_contra hn
  have he := hc.1 (.unit 0) (.unit 1) fun x P m hx => absurd ⟨x, P, m, hx⟩ hn
  have := congrArg S12.IntegerRow.constant he
  norm_num [S12.SlotExpression.compile] at this

theorem realized_rows (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (hx : P876.Realized c x P m) : c.rows = c.groups.map fun g =>
      (g.flatMap (pieceRows c.key.requests) ++ P876.rowsOf x P c.key.requests m g).dedup := by
  conv_lhs => rw [← hx.2]
  rfl

theorem rowsOf_not_retained (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (g : List ℕ)
    (q : SlotRowQuery) (hq : q ∈ P876.rowsOf x P h m g) : q.isRetainedCoordinate = false := by
  obtain ⟨a, _, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨b, _, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨r, _, hq⟩ := List.mem_flatMap.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> rfl

theorem retained_key_mem (c : FiniteChartCode) (hc : P876.Compilable c) (b : Fin c.blocks)
    (q : SlotRowQuery) (hq : q ∈ c.rows[b]) (hr : q.isRetainedCoordinate = true) :
    P553.retainedKey q ∈ c.key.schema.first := by
  obtain ⟨x, P, m, hx⟩ := compilable_realized c hc
  have hs := realized_rows c x P m hx
  have hm : c.rows[b] ∈ c.rows := List.getElem_mem b.isLt
  obtain ⟨g, -, he⟩ := List.mem_map.mp ((congrArg (c.rows[b] ∈ ·) hs).mp hm)
  have hq' : q ∈ (g.flatMap (pieceRows c.key.requests) ++
      P876.rowsOf x P c.key.requests m g).dedup := by
    rw [he]; exact hq
  rw [List.mem_dedup, List.mem_append] at hq'
  have hk : P553.retainedKey q ∈ (mosaicSchema (mosaicRequests c.key.requests)).first := by
    rcases hq' with h | h
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
      exact P553.pieceRows_key_mem _ _ _ hi hr
    · have := rowsOf_not_retained _ _ _ _ _ _ h
      simp_all
  exact List.mem_append_left _ (List.mem_filter.mpr ⟨hk, P553.retainedKey_not_fresh q hr⟩)

theorem row_unique (c : FiniteChartCode) (hc : P876.Compilable c) (q : SlotRowQuery)
    (e : S12.SlotExpression c.key.schema.first.length c.key.schema.chunks)
    (h : P876.RowCompiles c q e) : (P876.row c q).compile = e.compile := by
  refine hc.1 _ _ fun x P m hx => ?_
  have h₁ : P876.RowCompiles c q (P876.row c q) := by
    simp only [P876.row, dite_eq_left (⟨e,h⟩ : ∃ e, P876.RowCompiles c q e)]
    exact (⟨e,h⟩ : ∃ e, P876.RowCompiles c q e).choose_spec
  exact Option.some.inj ((h₁ x P m hx).symm.trans (h x P m hx))

theorem retained_row (c : FiniteChartCode) (hc : P876.Compilable c)
    (b : Fin c.blocks) (j : Fin (c.dim b)) (hr : c.rows[b][j].isRetainedCoordinate = true)
    (i : Fin c.key.schema.first.length)
    (hi : c.key.schema.first[i] = P553.retainedKey c.rows[b][j]) :
    (P876.row c c.rows[b][j]).compile = (S12.SlotExpression.first i).compile := by
  apply row_unique c hc
  intro x P m hx
  obtain ⟨e, he⟩ := hc.2 b j
  have hv := he x P m hx
  have hk := P553.retained_value c.key x P m c.rows[b][j] hr i hi
  have hs : P876.rowValue c.key x P m c.rows[b][j] = slotRowValue c.key x P m c.rows[b][j] := by
    generalize c.rows[b][j] = q at hr
    cases q <;> simp_all [SlotRowQuery.isRetainedCoordinate, P876.rowValue]
  rw [← hs, hv] at hk
  simpa only [Option.getD_some, S12.SlotExpression.eval] using hv.trans (congrArg some hk)

/-- Retained rows need no geometry: the matrix row is the coordinate. -/
theorem retained_count (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (hc : P876.Compilable c) (b : Fin c.blocks) (i : Fin (c.dim b))
    (hr : c.rows[b][i].isRetainedCoordinate = true) (w : Weight) :
    (P876.program c).compile.M (coordinateCount c x P m w) b i = rowsCount c x P m w b i := by
  have hk := retained_key_mem c hc b _ (List.getElem_mem i.isLt) hr
  have hl := List.idxOf_lt_length_iff.mpr hk
  set l : Fin c.key.schema.first.length := ⟨_, hl⟩
  have he : c.key.schema.first[l] = P553.retainedKey c.rows[b][i] := List.getElem_idxOf hl
  change (P876.row c c.rows[b][i]).compile.first _ = countOf c.key.requests x P m c.rows[b][i] w
  rw [retained_row c hc b i hr l he]
  change keyCount c.key.requests x P m c.key.schema.first[l] w = _
  rw [he]
  generalize c.rows[b][i] = q at hr
  cases q <;> simp_all [SlotRowQuery.isRetainedCoordinate, P553.retainedKey, keyCount,
    queryCount, countOf]

/-- Transfer from weights to coordinates for the corrected matrix. -/
theorem counts_mem_span (c : FiniteChartCode) (β : ℕ → ℕ) (N : Submodule ℤ Weight)
    (D : Weight →ₗ[ℤ] IntVec c.key.schema.first.length)
    (R : Weight →ₗ[ℤ] ((b : Fin c.blocks) → IntVec (c.dim b)))
    (hM : ∀ w ∈ N, (P876.program c).compile.M (D w) = R w)
    (hR : ∀ w ∈ N, R w ∈ Submodule.span ℤ (R '' {u | u ∈ N ∧ SinglePatch (R u) ∧
      ∀ b, R u b ∈ intBox (c.dim b) (β ((P876.program c).complexity b))}))
    (w : Weight) (hw : w ∈ N) : D w ∈ Submodule.span ℤ (P876.patchVectors c β) := by
  set S := {u | u ∈ N ∧ SinglePatch (R u) ∧
      ∀ b, R u b ∈ intBox (c.dim b) (β ((P876.program c).complexity b))}
  have h := hR w hw
  rw [Submodule.span_image] at h
  obtain ⟨u, hu, he⟩ := h
  have huN : u ∈ N := (Submodule.span_le.mpr fun a ha => ha.1 : Submodule.span ℤ S ≤ N) hu
  have h₁ : D u ∈ Submodule.span ℤ (P876.patchVectors c β) := by
    have : Submodule.span ℤ S ≤ (Submodule.span ℤ (P876.patchVectors c β)).comap D := by
      refine Submodule.span_le.mpr fun a ha => Submodule.subset_span ⟨?_, ?_⟩
      · rw [hM a ha.1]; exact ha.2.1
      · rw [hM a ha.1]; exact ha.2.2
    exact this hu
  have h₂ : D (w - u) ∈ Submodule.span ℤ (P876.patchVectors c β) := by
    have h0 : (P876.program c).compile.M (D (w - u)) = 0 := by
      rw [hM _ (N.sub_mem hw huN), map_sub, he, sub_self]
    refine Submodule.subset_span ⟨fun b _ _ => .inl (by rw [h0]; rfl), fun b i => ?_⟩
    rw [h0]
    simp
  have h₃ := Submodule.add_mem _ h₂ h₁
  rwa [← map_add, sub_add_cancel] at h₃

#print axioms retained_count
#print axioms counts_mem_span

end CriticalFK.P875

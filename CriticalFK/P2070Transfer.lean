import CriticalFK.P2070Expr

/-! P2070: **the transfer**. If every row of the common list of rows has one expression for both codes, then `Separable` and the local type pass from c to c' (`separable_of`, `local_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 P866 F07 S12 P1995

variable {c c' : FiniteChartCode}

/-! ### Coordinates -/

/-- Columns of an independent code have different keys. -/
theorem key_inj (h : c.Independent) {i j : Fin c.key.schema.first.length} (e : c.key.schema.first[i] = c.key.schema.first[j]) : i = j := by
  have h1 := h (.first i) (.first j) fun x P m _ => by
    simp only [SlotExpression.eval, chartCoordinates]
    rw [e]
  have h2 : (LinearMap.proj i : IntVec _ →ₗ[ℤ] ℤ) = LinearMap.proj j := congrArg IntegerRow.first h1
  have h3 := congrArg (fun M => M (Pi.single i 1)) h2
  simp only [LinearMap.proj_apply, Pi.single_apply, ite_true] at h3
  by_contra hne
  rw [ite_eq_right (fun h => hne h.symm)] at h3
  cases h3

theorem mateKey_right (hf : SameForm (reqs c) (reqs c')) {k k1 k2 : CoordinateKey} (h1 : MateKey c c' k k1) (h2 : MateKey c c' k k2) : k1 = k2 := by
  cases k <;> cases k1 <;> cases k2 <;> first | exact h1.elim | exact h2.elim | exact h1.symm.trans h2 | skip
  obtain ⟨rfl, rfl, a, a', m1, rfl, rfl⟩ := h1
  obtain ⟨-, rfl, b, b', m2, e, rfl⟩ := h2
  rw [(mate_inj hf m1 m2).1 (Encodable.encode_injective e)]

theorem mateKey_left (hf : SameForm (reqs c) (reqs c')) {k k1 k2 : CoordinateKey} (h1 : MateKey c c' k1 k) (h2 : MateKey c c' k2 k) : k1 = k2 := by
  cases k <;> cases k1 <;> cases k2 <;> first | exact h1.elim | exact h2.elim | exact h1.trans h2.symm | skip
  obtain ⟨rfl, rfl, a, a', m1, rfl, rfl⟩ := h1
  obtain ⟨rfl, -, b, b', m2, rfl, e⟩ := h2
  rw [(mate_inj hf m1 m2).2 (Encodable.encode_injective e)]

/-! ### Requests with the same chunks -/

theorem filter_length {α : Type*} {l l' : List α} {p : α → Bool} (h : l'.map p = l.map p) (n : ℕ) : ((l'.take n).filter p).length = ((l.take n).filter p).length := by
  have key : ∀ l : List α, (l.filter p).length = ((l.map p).filter id).length := fun l => by rw [List.filter_map, List.length_map]; rfl
  rw [key, key, List.map_take, List.map_take, h]

theorem form_map {q q' : MosaicRequests} (h : SameForm q q') {β : Type*} (f : MosaicRequest → β) (hf : ∀ r r', SameRequest r r' → f r' = f r) : q'.map f = q.map f := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases hi : q[i]? with
  | none => rw [List.getElem?_eq_none (by rw [h.length]; exact List.getElem?_eq_none_iff.1 hi)]
  | some r =>
    obtain ⟨r', h1, h2, -⟩ := form_get h hi
    rw [h1]; exact congrArg some (hf r r' h2)

theorem chunkRank_same {q q' : MosaicRequests} (h : SameForm q q') (i : ℕ) : chunkRank q' i = chunkRank q i :=
  filter_length (form_map h _ fun _ _ => SR.chunk) i

theorem chunks_same (h : SameForm (reqs c) (reqs c')) : c'.key.schema.chunks = c.key.schema.chunks := by
  have := filter_length (form_map h MosaicRequest.isChunk fun _ _ => SR.chunk) (reqs c).length
  rw [List.take_length, ← h.length, List.take_length] at this
  exact this

/-! ### The transfer -/

/-- Every row has one expression for both codes. -/
def RowsTwin (c c' : FiniteChartCode) : Prop :=
  ∀ (b : Fin c.blocks), ∀ q ∈ c.rows[b], ∃ e e', SameExpr (Col c c') e e' ∧ RowCompiles c q e ∧ RowCompiles c' q e'

/-- Everything which the local type reads from the matrix. The rows are one list, so the codes are written with their parts. -/
theorem parts {k k' : SlotChartKey} {g g' : List (List ℕ)} {p p' : List (List (Option ℕ))} {t t' : List (List (ℕ × ℤ))} {R : List (List SlotRowQuery)}
    (hf : SameForm (mosaicRequests k.requests) (mosaicRequests k'.requests)) (hc : (⟨k, g, p, t, R⟩ : FiniteChartCode).Compilable) (hi : (⟨k', g', p', t', R⟩ : FiniteChartCode).Independent)
    (h : RowsTwin ⟨k, g, p, t, R⟩ ⟨k', g', p', t', R⟩) :
    (⟨k', g', p', t', R⟩ : FiniteChartCode).Compilable ∧
      SameProgram (dim := fun b : Fin R.length => R[b].length) (compiledProgram ⟨k, g, p, t, R⟩) (compiledProgram ⟨k', g', p', t', R⟩) := by
  have hc' : (⟨k', g', p', t', R⟩ : FiniteChartCode).Compilable := ⟨hi, fun b i => by
    obtain ⟨e, e', -, -, h3⟩ := h b _ (List.getElem_mem i.isLt); exact ⟨e', h3⟩⟩
  refine ⟨hc', sameProgram_of (K := Col ⟨k, g, p, t, R⟩ ⟨k', g', p', t', R⟩) _ _ (fun i i' j' h1 h2 => key_inj hi (mateKey_right hf h1 h2)) (fun i j i' h1 h2 => key_inj hc.1 (mateKey_left hf h1 h2)) rfl
    fun b i => ?_⟩
  obtain ⟨e, e', h1, h2, h3⟩ := h b _ (List.getElem_mem i.isLt)
  exact ⟨e, e', h1, compiledRow_unique _ hc _ _ h2, compiledRow_unique _ hc' _ _ h3⟩

theorem local_mem {c : FiniteChartCode} {b : Fin c.blocks} {j : Fin c.key.schema.chunks} : j ∈ c.localChunks b ↔ SlotRowQuery.outer j.val ∈ c.rows[b] := by
  simp [FiniteChartCode.localChunks]

/-- **`Separable` passes over.** -/
theorem separable_of (hf : SameForm (reqs c) (reqs c')) (hR : c'.rows = c.rows) (hg : c'.groups = c.groups) (hs : c.Separable) (hi : c'.Independent) (h : RowsTwin c c') : c'.Separable := by
  have hn := chunks_same hf
  obtain ⟨k, g, p, t, R⟩ := c
  obtain ⟨k', g', p', t', R'⟩ := c'
  obtain rfl : R' = R := hR
  obtain ⟨h1, h2, ⟨⟨h3, h3'⟩, h4⟩, h5⟩ := hs
  obtain ⟨hc', S⟩ := parts hf h1 hi h
  refine ⟨hc', S.split h2, ⟨⟨fun b z => ?_, hg ▸ h3'⟩, h4⟩, fun b a ha => ?_⟩
  · obtain ⟨y, hy⟩ := h3 b z
    obtain ⟨y', hy'⟩ : (compiledProgram ⟨k, g, p, t, R'⟩).compile.M y ∈ LinearMap.range (compiledProgram ⟨k', g', p', t', R'⟩).compile.M := S.range ▸ ⟨y, rfl⟩
    exact ⟨y', by rw [hy']; exact hy⟩
  · have hl : a.val < (⟨k, g, p, t, R'⟩ : FiniteChartCode).key.schema.chunks := by rw [← hn]; exact a.isLt
    have h6 := h5 b ⟨a.val, hl⟩ fun h => ha (local_mem.2 (show SlotRowQuery.outer a.val ∈ R'[b] from (local_mem (c := ⟨k, g, p, t, R'⟩)).1 h))
    rw [← S.lattice b]
    have : (compiledProgram ⟨k', g', p', t', R'⟩).compile.column a b = (compiledProgram ⟨k, g, p, t, R'⟩).compile.column ⟨a.val, hl⟩ b :=
      congrFun (S.disc ⟨a.val, hl⟩ a rfl).symm b
    rw [this]; exact h6

theorem finRange_filter {n n' : ℕ} (h : n = n') {p : Fin n → Prop} {p' : Fin n' → Prop} [DecidablePred p] [DecidablePred p'] (hp : ∀ (i : Fin n) (i' : Fin n'), i.val = i'.val → (p i ↔ p' i')) :
    ((List.finRange n).filter fun i => p i).map (·.val) = ((List.finRange n').filter fun i => p' i).map (·.val) := by
  subst h
  exact congrArg _ (List.filter_congr fun i _ => by simpa using hp i i rfl)

/-- The heads of the central ring. -/
theorem heads_iff (hf : SameForm (reqs c) (reqs c')) (n : ℕ) : (∃ i u, (reqs c)[i]? = some (.central .start u) ∧ chunkRank (reqs c) i = n) → ∃ i u, (reqs c')[i]? = some (.central .start u) ∧ chunkRank (reqs c') i = n := by
  rintro ⟨i, u, h1, h2⟩
  obtain ⟨r', h3, h4, -⟩ := form_get hf h1
  cases r' <;> first | exact h4.elim | skip
  rename_i t' u'
  cases t' <;> first | exact h4.1.elim | exact ⟨i, u', h3, by rw [chunkRank_same hf]; exact h2⟩

/-- **The local type passes over.** -/
theorem local_of (hf : SameForm (reqs c) (reqs c')) (hR : c'.rows = c.rows) (hg : c'.groups = c.groups) (hc : c.Compilable) (hi : c'.Independent) (h : RowsTwin c c')
    (b : Fin c.blocks) (b' : Fin c'.blocks) (hb : b'.val = b.val) (hw : blockWiring ⟨c, b⟩ = blockWiring ⟨c', b'⟩) : I01.SameLocal ⟨c, b⟩ ⟨c', b'⟩ := by
  have hn := chunks_same hf
  obtain ⟨k, g, p, t, R⟩ := c
  obtain ⟨k', g', p', t', R'⟩ := c'
  obtain rfl : R' = R := hR
  obtain rfl : g' = g := hg
  obtain rfl : b' = b := Fin.ext hb
  obtain ⟨hc', S⟩ := parts hf hc hi h
  have eC : (compiledLayout ⟨k, g', p, t, R'⟩ b').chunks.map (·.val) = (compiledLayout ⟨k', g', p', t', R'⟩ b').chunks.map (·.val) :=
    finRange_filter hn.symm (p := fun i => i ∈ (⟨k, g', p, t, R'⟩ : FiniteChartCode).localChunks b') (p' := fun i => i ∈ (⟨k', g', p', t', R'⟩ : FiniteChartCode).localChunks b')
      fun i i' e => by rw [local_mem, local_mem, e]
  have eH : (compiledLayout ⟨k, g', p, t, R'⟩ b').heads.map (·.val) = (compiledLayout ⟨k', g', p', t', R'⟩ b').heads.map (·.val) :=
    finRange_filter hn.symm fun i i' e => by rw [e]; exact ⟨heads_iff hf _, heads_iff (form_symm hf) _⟩
  refine ⟨hw, ?_, ?_, rfl, ?_, rfl, recipe_same hn.symm S b' rfl eC rfl eH⟩
  · unfold blockKinds
    refine List.map_congr_left fun i _ => ?_
    change ((mosaicRequests k.requests)[i]?).map _ = ((mosaicRequests k'.requests)[i]?).map _
    cases hi : (mosaicRequests k.requests)[i]? with
    | none => rw [List.getElem?_eq_none (by rw [hf.length]; exact List.getElem?_eq_none_iff.1 hi)]
    | some r =>
      obtain ⟨r', h1, h2, h3, -⟩ := form_get hf hi
      rw [h1]
      exact congrArg some (Prod.ext (SR.kind h2).symm h3.symm)
  · refine List.map_congr_left fun q _ => ?_
    cases q <;> first | rfl | skip
    unfold localRow
    dsimp only
    rw [eC]
  · have := congrArg List.length eC
    rwa [List.length_map, List.length_map] at this

end CriticalFK.P2070

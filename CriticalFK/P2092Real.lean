import CriticalFK.P2092Twin

/-! P2092: the integers of the own key of a chart: signs, equal sizes of bridges at one step, rows of the terminals. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2092
open I01 P1402 P1893 P1987
open P1302 (callers childStep readsTarget stopStep)
open P1751 (requests)
open P1752 (pieceOf isCut outerOf durOf sweepSet)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample}

theorem val_key (hn : c.key.schema.first.Nodup) {q : S12.CoordinateKey} (hq : q ∈ c.key.schema.first) (hf : ∀ b n, q ≠ .freshMark b n) :
    val c (keyOf c P m x) q = mosaicFirstValue x P c.key.requests m q := by
  obtain ⟨r, hr, h⟩ := List.getElem_of_mem hq
  have h1 := P1302.firstValue_at hn (keyOf c P m x).2.2.1 ⟨r, hr⟩
  change firstValue c _ c.key.schema.first[r] = _ at h1
  rw [h] at h1
  refine h1.trans ?_
  change (chartCoordinates c.key x P m).Y ⟨r, hr⟩ = _
  simp only [chartCoordinates]
  change (match c.key.schema.first[r] with | .freshMark birth j => _ | a => _) = _
  rw [h]
  cases q <;> first | rfl | exact absurd rfl (hf _ _)

theorem val_mark (hn : c.key.schema.first.Nodup) {b n : ℕ} (hq : S12.CoordinateKey.freshMark b n ∈ c.key.schema.first) :
    val c (keyOf c P m x) (.freshMark b n) = birthMarkValue x ((Encodable.decode b).getD [], n) := by
  obtain ⟨r, hr, h⟩ := List.getElem_of_mem hq
  have h1 := P1302.firstValue_at hn (keyOf c P m x).2.2.1 ⟨r, hr⟩
  change firstValue c _ c.key.schema.first[r] = _ at h1
  rw [h] at h1
  refine h1.trans ?_
  change (chartCoordinates c.key x P m).Y ⟨r, hr⟩ = _
  simp only [chartCoordinates]
  change (match c.key.schema.first[r] with | .freshMark birth j => _ | a => _) = _
  rw [h]

theorem mark_in {b : S12.Address} {n : ℕ} (h : (b, n) ∈ c.key.marks) : S12.CoordinateKey.freshMark (Encodable.encode b) n ∈ c.key.schema.first :=
  List.mem_append_right _ (List.mem_map.2 ⟨(b, n), h, rfl⟩)

theorem own_mark (hn : c.key.schema.first.Nodup) {b n} (h : (b, n) ∈ c.key.marks) : 0 ≤ val c (keyOf c P m x) (.freshMark (Encodable.encode b) n) := by
  rw [val_mark hn (mark_in h)]
  unfold birthMarkValue
  split
  · exact le_rfl
  · split
    · exact Int.natCast_nonneg _
    · exact Int.natCast_nonneg _

theorem own_bridge (hn : c.key.schema.first.Nodup) {j a ε} (h : (requests c)[j]? = some (.bridge a ε)) :
    val c (keyOf c P m x) (.bridge j) = P865.cutAt x P m c.key.requests j ∧ 0 ≤ val c (keyOf c P m x) (.bridge j) := by
  have h1 := val_key (P := P) (m := m) (x := x) hn (P1960.bridge_mem h) nofun
  refine ⟨h1, ?_⟩
  rw [h1]
  dsimp only [mosaicFirstValue]
  split
  · exact Int.natCast_nonneg _
  · exact le_rfl

/-- Two requests of one bridge have one size. -/
theorem own_same (D : Draft c P m x) (hn : c.key.schema.first.Nodup) {j j' a ε ε'} (h : (requests c)[j]? = some (.bridge a ε)) (h' : (requests c)[j']? = some (.bridge a ε'))
    (he : designatedStep x P (requests c) m a j = designatedStep x P (requests c) m a j') : val c (keyOf c P m x) (.bridge j) = val c (keyOf c P m x) (.bridge j') := by
  have G := P1986.st' D
  obtain ⟨e, g1, -, g2, g3⟩ := P1960.jump_get G.real h rfl
  obtain ⟨e', g1', -, g2', -⟩ := P1960.jump_get G.real h' rfl
  have h1 := P1921.piece_desig G h rfl
  have h2 := P1921.piece_desig G h' rfl
  have h3 : (pieceOf c x P m j (.bridge a ε)).first = (pieceOf c x P m j' (.bridge a ε')).first := Option.some.inj (h1.symm.trans (he.trans h2))
  change (mosaicTrace x a)[(pieceOf c x P m j (.bridge a ε)).first]? = _ at g2
  change (mosaicTrace x a)[(pieceOf c x P m j' (.bridge a ε')).first]? = _ at g2'
  rw [h3, g2', Option.some.injEq] at g2
  subst g2
  rw [ite_eq_right (by simp [P1923.isUp])] at g3
  obtain ⟨s, k, g3⟩ := g3
  rw [(own_bridge hn h).1, (own_bridge hn h').1, P865.cutAt_eq h g1 g3, P865.cutAt_eq h' g1' g3]

theorem own_slice (hc : c.Separable) (D : Draft c P m x) (hn : c.key.schema.first.Nodup) {j r} (h : (requests c)[j]? = some r) (hr : r.isChunk = true) :
    1 ≤ val c (keyOf c P m x) (.outer (chunkRank (requests c) j)) ∧
      0 ≤ val c (keyOf c P m x) (.outer (chunkRank (requests c) j)) + dsc c (keyOf c P m x) (chunkRank (requests c) j) := by
  have hlt : chunkRank (requests c) j < c.key.schema.chunks := (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isChunk _ h hr)).1
  have h1 : val c (keyOf c P m x) (.outer (chunkRank (requests c) j)) = ((pieceOf c x P m j r).outerCount : ℤ) := by
    rw [val_key hn (P1960.outer_mem' h hr) nofun]
    simp [mosaicFirstValue, P865.outer_value h hr]
  have h2 : dsc c (keyOf c P m x) (chunkRank (requests c) j) = ((pieceOf c x P m j r).innerCount : ℤ) - (pieceOf c x P m j r).outerCount := by
    rw [dsc, dite_eq_left hlt]
    refine (P1986.key_discrepancy hc D.1 ⟨_, hlt⟩).trans ?_
    change mosaicInner x P c.key.requests m ⟨_, hlt⟩ - mosaicOuter x P c.key.requests m ⟨_, hlt⟩ = _
    simp only [mosaicInner, mosaicOuter, P865.outer_value h hr, Option.map_some, Option.getD_some]
  have h3 : (pieceOf c x P m j r).outerStart < (pieceOf c x P m j r).outerStop := by
    by_cases hi : P865.isRing r = true
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h3, -⟩ := P865.ring_read hi ((P1986.adm' D).valid j _ h)
      exact h3
    · have : isCut r = true := by cases r <;> simp_all [P865.isRing, isCut, MosaicRequest.isChunk]
      exact (P1752.slice_facts (P1986.real' D) h this).1
  have h4 : (pieceOf c x P m j r).outerCount = (pieceOf c x P m j r).outerStop - (pieceOf c x P m j r).outerStart := rfl
  rw [h2, h1]
  constructor <;> omega

/-- The row of a retained terminal at the own key. -/
theorem own_rest (hc : c.Separable) (hx : c.Realized x P m) {b : Fin c.blocks} (i : Fin (compiledLayout c b).terminals.length) (r : Fin (c.dim b))
    (hr : c.rows[b][r] = .terminal (compiledLayout c b).terminals[i]) :
    ((((keyOf c P m x).1 b).2 i).1 : ℤ) = (compiledProgram c).eval (keyOf c P m x).2.2.1 (keyDiscrepancy c (keyOf c P m x)) b r := by
  have h1 := compiledProgram_exact c hc.1 x P m hx b r
  rw [hr] at h1
  have h2 : keyDiscrepancy c (keyOf c P m x) = (chartCoordinates c.key x P m).e := funext fun j => P1986.key_discrepancy hc hx.1 j
  rw [h2]
  change _ = (compiledProgram c).eval (chartCoordinates c.key x P m).Y _ b r
  obtain ⟨D, h3, h4⟩ := Option.map_eq_some_iff.1 h1
  rw [← h4]
  change (((((finiteMosaicPieces x P c.key.requests m)[(compiledLayout c b).terminals[i]]?).bind (·.terminalDisk)).getD ⟨0, S03.pointDisk⟩).1 : ℤ) = _
  rw [h3]; rfl

/-- A row is an affine form. -/
theorem row_form (b : Fin c.blocks) (r : Fin (c.dim b)) : ∃ (u : Fin c.firsts → ℤ) (v : Fin c.key.schema.chunks → ℤ) (q : ℤ), ∀ Y e,
    (compiledProgram c).eval Y e b r = ∑ s, u s * Y s + ∑ j, v j * e j + q := by
  refine ⟨fun s => ((compiledProgram c).row b r).compile.first (Pi.single s 1), fun s => ((compiledProgram c).row b r).compile.discrepancy (Pi.single s 1),
    ((compiledProgram c).row b r).compile.constant, fun Y e => ?_⟩
  have key : ∀ {n : ℕ} (f : F07.IntVec n →ₗ[ℤ] ℤ) (Y : F07.IntVec n), f Y = ∑ s, f (Pi.single s 1) * Y s := fun f Y => by
    rw [LinearMap.pi_apply_eq_sum_univ f Y]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    funext t
    simp [Pi.single_apply, eq_comm]
  rw [← key, ← key]
  exact (S12.compile_eval _ Y e).symm

end CriticalFK.P2092

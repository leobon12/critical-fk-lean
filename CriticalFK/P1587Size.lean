import CriticalFK.P1587Schedule
import CriticalFK.P1587Local
import CriticalFK.P865Rows
import CriticalFK.P867Outline

/-! P1587: the chart code of a schedule of `Sched`, with the terminal as its only block. The block has one row, the
size of the terminal; it is outer count plus discrepancy of the ring around it, so every integer is a size. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1587
open I01 P865 P872 P873

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem terminal_ports {h i : ℕ} {n : S12.Address} {t : MosaicTime}
    (hi : (mosaicRequests h)[i]? = some (.terminal n t)) (k : ℕ) :
    chartInterface x P h m (i,true,k) = [] := by
  unfold chartInterface
  rw [P865.pieces_get, pieceAt, hi]
  simp only [Option.map_some, ite_true]
  have : (readMosaicPiece x P (mosaicRequests h) m i (.terminal n t)).outputs = [] := by
    unfold MosaicPiece.outputs
    rw [request_eq]
  rw [this]; rfl

/-- The only row. -/
theorem code_rows {h i : ℕ} {n : S12.Address} {t : MosaicTime}
    (hi : (mosaicRequests h)[i]? = some (.terminal n t)) :
    (finiteChartCode x P h m [[i]]).rows = [[.terminal i]] := by
  have h1 : pieceRows h i = [.terminal i] := by
    unfold pieceRows retainedTerminal
    simp [hi, MosaicRequest.isChunk, MosaicRequest.isSweep]
  have h2 : transportRows x P h m [i] = [] := by
    unfold transportRows
    refine List.eq_nil_iff_forall_not_mem.2 fun q hq => ?_
    obtain ⟨s,hs,hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨u,-,hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨r,hr,-⟩ := List.mem_flatMap.1 hq
    have : chartInterface x P h m s = [] := by
      simp only [piecePorts, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> exact terminal_ports hi _
    rw [this] at hr
    simp [transportValues] at hr
  simp [finiteChartCode, h1, h2]

/-- The disk of the terminal and the ring around it, on every admissible realization. -/
theorem ring_data {h i : ℕ} {n a : S12.Address} {i₀ : ℕ} (hS : Sched (mosaicRequests h) i n a i₀)
    (H : finiteMosaicAdmissible x P h m) {r s i₁ : ℕ} {ε : ℚ} (hn : n = P873.child a r)
    (h0 : (mosaicRequests h)[i₀]? = some (.face a ε))
    (h1 : (mosaicRequests h)[s]? = some (.sweep a .start (.beforeJump i₀)))
    (h2 : (mosaicRequests h)[i₁]? = some (.terminal a (.afterJump i₀))) :
    ∃ (D : S08.Filling) (d : FanCaller (ST1.representative x.2.1.1.1)) (e : PeelEvent (ST1.representative x.2.1.1.1))
      (side : F14.Side) (runs : List ℕ),
      (readMosaicPiece x P (mosaicRequests h) m i (.terminal n .start)).terminalDisk = some D ∧
      D.1 = d.disk.filling.1 ∧ mosaicCaller x n = some d ∧ e ∈ mosaicTrace x a ∧ e.step = .face side runs ∧
      runs.sum = d.disk.filling.1 ∧ innerAt x P m (mosaicRequests h) i₀ = runs.sum ∧
      outerAt x P m (mosaicRequests h) i₀ = runs.length := by
  subst hn
  have A : Adm x P (mosaicRequests h) m := adm_of H
  obtain ⟨d,D,hd,hD,hsize⟩ := terminal_size A.toFine hS.terminal .nil
  obtain ⟨l,e,he,hde,-,hsub⟩ := child_darts hd
  have hserved : Served (mosaicRequests h) a [s] [i₀] := ⟨i₁,_,h2,.jump (.sweep .nil h1) h0 rfl rfl⟩
  have hsub' : nameDarts x (P873.child a r) ⊆ At x a l := by rw [nameDarts_eq hd, hde]; exact hsub
  obtain ⟨j,hj,hjl⟩ := birth_step A hS.terminal hserved hsub'
  rw [List.mem_singleton] at hj
  subst hj
  obtain ⟨-,e',-,side,runs,-,he',-,hev,-,hs,-⟩ := ring_read (r := .face a ε) rfl (A.valid j _ h0)
  rw [firstAt_eq h0] at hjl
  rw [hjl] at he'
  obtain rfl := Option.some.inj (he.symm.trans he')
  have h3 : innerAt x P m (mosaicRequests h) j = runs.sum ∧ outerAt x P m (mosaicRequests h) j = runs.length := by
    have hmem : j ∈ rings (mosaicRequests h) a := mem_rings.2 ⟨_,h0,rfl,rfl⟩
    have h4 : (readMosaicPiece x P (mosaicRequests h) m j (.face a ε)).outerCount = runs.length ∧
        (readMosaicPiece x P (mosaicRequests h) m j (.face a ε)).outerStart = 0 := by
      unfold MosaicPiece.outerCount
      have hv := A.valid j _ h0
      cases hm : mosaicJump x a P ε true (m.2[j]?.getD 0) with
      | none => simp [readMosaicPiece, MosaicRequest.address, hm, MosaicPiece.Valid] at hv
      | some je =>
        have hev' := hev
        simp only [readMosaicPiece, MosaicRequest.address, hm] at hev' ⊢
        simp only [List.cons.injEq, and_true] at hev'
        rw [hev', hs]
        simp
    simp only [innerAt, outerAt, pieceAt, h0, Option.map_some, Option.getD_some, h4.1, and_true]
    unfold MosaicPiece.innerCount
    rw [request_eq, hev, h4.1, h4.2]
    simp [hs]
  refine ⟨D,d,e,side,runs,hD,?_,hd,List.mem_of_getElem? he,hs,?_,h3.1,h3.2⟩
  · have h5 : (D.1 : ℤ) = d.disk.filling.1 := by rw [hsize]; simp
    exact_mod_cast h5
  · rw [hde]; exact (child_size he).2 _ _ hs

variable {c : FiniteChartCode}

/-- Outer count and discrepancy of a chunk are coordinates. -/
theorem chunk_coordinates {i₀ : ℕ} {r : MosaicRequest} (h : (P865.reqs c)[i₀]? = some r) (hr : r.isChunk = true) :
    ∃ (u : Fin c.key.schema.first.length) (v : Fin c.key.schema.chunks), ∀ x P m,
      (chartCoordinates c.key x P m).Y u = outerAt x P m (P865.reqs c) i₀ ∧
      (chartCoordinates c.key x P m).e v = innerAt x P m (P865.reqs c) i₀ - outerAt x P m (P865.reqs c) i₀ := by
  have hk : S12.CoordinateKey.outer (chunkRank (P865.reqs c) i₀) ∈ requestCoordinates (P865.reqs c) i₀ r := by
    cases r <;> simp_all [MosaicRequest.isChunk, requestCoordinates]
  have hi := List.idxOf_lt_length_iff.mpr (P881.key_mem h hk (by simp))
  have he : c.key.schema.first[(⟨_,hi⟩ : Fin c.key.schema.first.length)] = _ := List.getElem_idxOf hi
  have hlt : chunkRank (P865.reqs c) i₀ < c.key.schema.chunks :=
    (List.getElem?_eq_some_iff.mp (filter_get MosaicRequest.isChunk _ h hr)).1
  refine ⟨⟨_,hi⟩,⟨_,hlt⟩,fun x P m => ⟨?_,?_⟩⟩
  · simp only [chartCoordinates]
    rw [he]
    simp [mosaicFirstValue, outer_value h hr, outerAt, pieceAt, h]
  · change (mosaicInner x P c.key.requests m ⟨_,hlt⟩ - mosaicOuter x P c.key.requests m ⟨_,hlt⟩ : ℤ) = _
    simp only [mosaicInner, mosaicOuter, outer_value h hr, innerAt, outerAt, pieceAt, h, Option.map_some,
      Option.getD_some]

/-- **The size row compiles**, and one outer count has the coefficient 1 in it. -/
theorem row_compiles {i : ℕ} {n a : S12.Address} {i₀ : ℕ} (hS : Sched (P865.reqs c) i n a i₀) :
    ∃ u v, RowCompiles c (.terminal i) (.add (.discrepancy v) (.first u)) ∧
      ∀ x P m, (chartCoordinates c.key x P m).Y u = outerAt x P m (P865.reqs c) i₀ := by
  obtain ⟨r,s,i₁,ε,hn,h0,h1,h2⟩ := hS.mother
  obtain ⟨u,v,huv⟩ := chunk_coordinates h0 rfl
  refine ⟨u,v,fun x P m hx => ?_,fun x P m => (huv x P m).1⟩
  obtain ⟨D,d,e,side,runs,hD,k1,-,-,-,k2,k3,-⟩ := ring_data hS hx.1 hn h0 h1 h2
  have hD' : (D.1 : ℤ) = innerAt x P m (P865.reqs c) i₀ := by
    rw [k1, ← k2]; exact k3.symm
  have h3 : slotRowValue c.key x P m (.terminal i) = some (D.1 : ℤ) := by
    simp only [slotRowValue, P865.pieces_get, pieceAt,
      show (mosaicRequests c.key.requests)[i]? = _ from hS.terminal, Option.map_some, Option.bind_some, hD]
  rw [h3, hD']
  simp only [S12.SlotExpression.eval, (huv x P m).1, (huv x P m).2]
  congr 1; ring

section Code
variable {i : ℕ} {n a : S12.Address} {i₀ : ℕ} (hS : Sched (P865.reqs c) i n a i₀) (hr : c.rows = [[.terminal i]])
include hS hr

omit hS in
theorem row_eq (b : Fin c.blocks) : c.rows[b] = [.terminal i] := by
  have : c.rows[b] ∈ c.rows := List.getElem_mem _
  generalize c.rows[b] = l at this
  rw [hr] at this
  exact List.mem_singleton.1 this

omit hS in
theorem query_eq (b : Fin c.blocks) (k : Fin (c.dim b)) : c.rows[b][k] = .terminal i := by
  have h1 : c.rows[b][k] ∈ c.rows[b] := List.getElem_mem _
  generalize c.rows[b][k] = q at h1
  rw [row_eq hr b] at h1
  exact List.mem_singleton.1 h1

theorem rows_ok : P867.Rows c ∧ P867.NoTwins c := by
  obtain ⟨u,v,h,-⟩ := row_compiles hS
  refine ⟨⟨fun b k => ?_,fun b k => ?_⟩,fun x P m _ i' j ht => ?_⟩
  · rw [query_eq hr]; exact ⟨_,h⟩
  · rw [query_eq hr]; trivial
  · obtain ⟨hne,d,ε,δ,h1,h2,-⟩ := ht
    exact hne (hS.single i' j d ε δ h1 h2)

theorem compilable (hI : c.Independent) : c.Compilable := by
  obtain ⟨u,v,h,-⟩ := row_compiles hS
  exact ⟨hI,fun b k => by rw [query_eq hr]; exact ⟨_,h⟩⟩

theorem lattice_top (hI : c.Independent) (b : Fin c.blocks) : blockLattice c b = ⊤ := by
  obtain ⟨u,v,h,-⟩ := row_compiles hS
  have hu := compiledRow_unique c (compilable hS hr hI) _ _ h
  refine eq_top_iff.2 fun o _ => ?_
  have hd : ∀ k l : Fin (c.dim b), k = l := fun k l => by
    have h1 := dim_one (row_eq hr b)
    have h2 := k.2; have h3 := l.2
    exact Fin.ext (by omega)
  have h0 : 0 < c.dim b := by rw [dim_one (row_eq hr b)]; exact one_pos
  refine ⟨fun _ => o ⟨0,h0⟩,?_⟩
  funext k
  change (compiledRow c c.rows[b][k]).compile.first _ = _
  rw [query_eq hr, hu, hd k ⟨0,h0⟩]
  simp [S12.SlotExpression.compile]

theorem separable (hg : c.groups = [[i]]) (hI : c.Independent) : c.Separable := by
  have hB : ∀ b b' : Fin c.blocks, b = b' := fun b b' => by
    have h1 : c.blocks = 1 := by change c.rows.length = 1; rw [hr]; rfl
    have h2 := b.2; have h3 := b'.2
    exact Fin.ext (by omega)
  refine ⟨compilable hS hr hI,?_,⟨⟨fun b z => ?_,by simp [hg]⟩,fun b b' _ _ _ => hB b b'⟩,fun b a _ => ?_⟩
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨y,rfl⟩ b _
      exact ⟨y,rfl⟩
    · intro w hw
      by_cases hb : Nonempty (Fin c.blocks)
      · obtain ⟨b⟩ := hb
        obtain ⟨y,hy⟩ := hw b trivial
        refine ⟨y,funext fun b' => ?_⟩
        obtain rfl := hB b b'
        exact hy
      · exact ⟨0,funext fun b => (hb ⟨b⟩).elim⟩
  · refine ⟨0,?_⟩
    have h0 : firstPositions c b = [] := by
      unfold firstPositions
      refine List.filter_eq_nil_iff.2 fun k _ => ?_
      rw [query_eq hr]; simp [SlotRowQuery.isRetainedCoordinate]
    funext k
    exact absurd k.2 (by simp [h0])
  · have := lattice_top hS hr hI b
    change _ ∈ blockLattice c b
    rw [this]; exact Submodule.mem_top

theorem isDisk (hg : c.groups = [[i]]) (hI : c.Independent) (hx : ∃ x P m, c.Realized x P m) (b : Fin c.blocks) :
    IsDisk (addressBlue n) ⟨c,b⟩ := by
  have h1 : c.blocks = 1 := by change c.rows.length = 1; rw [hr]; rfl
  have hb : b.val = 0 := by have := b.2; omega
  refine ⟨?_,⟨i,row_eq hr b⟩,?_,lattice_top hS hr hI b,hx⟩
  · unfold blockKinds
    simp only [hg, hb]
    simp [show (mosaicRequests c.key.requests)[i]? = _ from hS.terminal, requestKind, MosaicRequest.address]
  · change (c.rows[b]).map (localRow ⟨c,b⟩) = _
    rw [row_eq hr b]
    simp [localRow, hg, hb]

omit hr in
theorem reservoir (hg : c.groups = [[i]]) : c.HasReservoir := by
  obtain ⟨r,s,i₁,ε,hn,-,-,h2⟩ := hS.mother
  refine ⟨i₁,_,h2,fun g hg' hi => ?_,Or.inr ?_⟩
  · rw [hg, List.mem_singleton] at hg'
    subst hg'
    rw [List.mem_singleton] at hi
    subst hi
    have h3 := hS.terminal
    rw [show (P865.reqs c)[i₁]? = _ from h2] at h3
    simp at h3
  · unfold retainedTerminal
    rw [show (mosaicRequests c.key.requests)[i₁]? = _ from h2]

end Code

end CriticalFK.P1587
#print axioms CriticalFK.P1587.isDisk
#print axioms CriticalFK.P1587.separable
#print axioms CriticalFK.P1587.rows_ok

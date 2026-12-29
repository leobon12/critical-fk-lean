import CriticalFK.P865Source
import CriticalFK.P881Base
import CriticalFK.P1153Child

/-! P865: integers which are ONE affine expression of the coordinates on all realizations of a code. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P865
open I01 S03 P873 P872

/-- One expression gives the value on every realization. -/
def Aff (c : FiniteChartCode) (v : (x : PalmSample) → ℝ → MosaicMarks → ℤ) : Prop :=
  ∃ e : Expr c, ∀ x P m, c.Realized x P m →
    v x P m = e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e

section
variable {c : FiniteChartCode} {v w : (x : PalmSample) → ℝ → MosaicMarks → ℤ}

theorem Aff.const (z : ℤ) : Aff c fun _ _ _ => z := ⟨.unit z, fun _ _ _ _ => rfl⟩
theorem Aff.add (h : Aff c v) (h' : Aff c w) : Aff c fun x P m => v x P m + w x P m := by
  obtain ⟨e, he⟩ := h; obtain ⟨e', he'⟩ := h'
  exact ⟨.add e e', fun x P m hR => congrArg₂ (· + ·) (he x P m hR) (he' x P m hR)⟩
theorem Aff.neg (h : Aff c v) : Aff c fun x P m => - v x P m := by
  obtain ⟨e, he⟩ := h
  exact ⟨.neg e, fun x P m hR => congrArg (- ·) (he x P m hR)⟩
theorem Aff.congr (h : Aff c v) (h' : ∀ x P m, c.Realized x P m → w x P m = v x P m) : Aff c w := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun x P m hR => (h' x P m hR).trans (he x P m hR)⟩
theorem Aff.sum {ι : Type} (T : Finset ι) {f : ι → (x : PalmSample) → ℝ → MosaicMarks → ℤ}
    (h : ∀ i ∈ T, Aff c (f i)) : Aff c fun x P m => ∑ i ∈ T, f i x P m := by
  induction T using Finset.induction_on with
  | empty => simpa using Aff.const 0
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end

theorem filter_get {α : Type} (f : α → Bool) (l : List α) {i : ℕ} {r : α} (h : l[i]? = some r) (hr : f r = true) :
    (l.filter f)[((l.take i).filter f).length]? = some r := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have : l.filter f = (l.take i).filter f ++ l[i] :: (l.drop (i+1)).filter f := by
    conv_lhs => rw [← List.take_append_drop i l, List.filter_append, List.drop_eq_getElem_cons hi,
      List.filter_cons_of_pos hr]
  rw [this]; simp

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem pieces_request (h : ℕ) : (finiteMosaicPieces x P h m).map (·.request) = mosaicRequests h := by
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, pieces_get, pieceAt]
  cases (mosaicRequests h)[i]? with
  | none => rfl
  | some r => simp [request_eq]

theorem piece_rank (f : MosaicRequest → Bool) (h : ℕ) {i : ℕ} {r} (hi : (mosaicRequests h)[i]? = some r)
    (hr : f r = true) :
    ((finiteMosaicPieces x P h m).filter fun p => f p.request)[(((mosaicRequests h).take i).filter f).length]? =
      some (readMosaicPiece x P (mosaicRequests h) m i r) := by
  have h1 : (finiteMosaicPieces x P h m)[i]? = some (readMosaicPiece x P (mosaicRequests h) m i r) := by
    rw [pieces_get, pieceAt, hi]; rfl
  have h2 := filter_get (fun p : MosaicPiece x => f p.request) _ h1 (by rw [request_eq]; exact hr)
  rw [← h2]
  congr 1
  rw [← pieces_request (x := x) (P := P) (m := m) h, ← List.map_take, List.filter_map, List.length_map]
  rfl

theorem outer_value {h i r} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) :
    pieceWithChunk (finiteMosaicPieces x P h m) (chunkRank (mosaicRequests h) i) =
      some (readMosaicPiece x P (mosaicRequests h) m i r) := piece_rank _ h hi hr
theorem sweep_value {h i r} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isSweep = true) :
    pieceWithSweep (finiteMosaicPieces x P h m) (sweepRank (mosaicRequests h) i) =
      some (readMosaicPiece x P (mosaicRequests h) m i r) := piece_rank _ h hi hr

variable {c : FiniteChartCode}

/-- Direct coordinates. -/
theorem aff_key {i r} (h : (reqs c)[i]? = some r) {k : S12.CoordinateKey}
    (hk : k ∈ requestCoordinates (reqs c) i r) (hn : ∀ b n, k ≠ .freshMark b n) :
    Aff c fun x P m => mosaicFirstValue x P c.key.requests m k := by
  have hi := List.idxOf_lt_length_iff.mpr (P881.key_mem h hk hn)
  have he : c.key.schema.first[(⟨_, hi⟩ : Fin c.key.schema.first.length)] = k := List.getElem_idxOf hi
  refine ⟨.first ⟨_, hi⟩, fun x P m _ => ?_⟩
  simp only [S12.SlotExpression.eval, chartCoordinates]
  rw [he]
  cases k <;> first | rfl | exact absurd rfl (hn _ _)

theorem aff_outer {i r} (h : (reqs c)[i]? = some r) (hr : r.isChunk = true) :
    Aff c fun x P m => outerAt x P m (reqs c) i := by
  refine (aff_key h (k := .outer (chunkRank (reqs c) i)) (by cases r <;> simp_all [MosaicRequest.isChunk, requestCoordinates])
    (by simp)).congr fun x P m _ => ?_
  simp [mosaicFirstValue, outer_value h hr, outerAt, pieceAt, h]

theorem aff_inner {i r} (h : (reqs c)[i]? = some r) (hr : r.isChunk = true) :
    Aff c fun x P m => innerAt x P m (reqs c) i := by
  have hlt : chunkRank (reqs c) i < c.key.schema.chunks := by
    have := (List.getElem?_eq_some_iff.mp (filter_get MosaicRequest.isChunk _ h hr)).1
    exact this
  have hd : Aff c fun x P m => (chartCoordinates c.key x P m).e ⟨_, hlt⟩ :=
    ⟨.discrepancy ⟨_, hlt⟩, fun _ _ _ _ => rfl⟩
  refine (hd.add (aff_outer h hr)).congr fun x P m _ => ?_
  change _ = (mosaicInner x P c.key.requests m ⟨_, hlt⟩ - mosaicOuter x P c.key.requests m ⟨_, hlt⟩) + _
  simp only [mosaicInner, mosaicOuter, outer_value h hr, innerAt, outerAt, pieceAt, h, Option.map_some, Option.getD_some]
  ring

theorem aff_sides {i r} (h : (reqs c)[i]? = some r) (hr : r.isSweep = true) :
    (Aff c fun x P m => (readMosaicPiece x P (reqs c) m i r).sideChange.1) ∧
    (Aff c fun x P m => (readMosaicPiece x P (reqs c) m i r).sideChange.2) := by
  constructor
  · refine (aff_key h (k := .sweepLeft (sweepRank (reqs c) i)) (by cases r <;> simp_all [MosaicRequest.isSweep, requestCoordinates])
      (by simp)).congr fun x P m _ => ?_
    simp [mosaicFirstValue, sweep_value h hr]
  · refine (aff_key h (k := .sweepRight (sweepRank (reqs c) i)) (by cases r <;> simp_all [MosaicRequest.isSweep, requestCoordinates])
      (by simp)).congr fun x P m _ => ?_
    simp [mosaicFirstValue, sweep_value h hr]

theorem aff_sweep {i r} (h : (reqs c)[i]? = some r) (hr : r.isSweep = true) :
    Aff c fun x P m => sweepAt x P m (reqs c) i :=
  ((aff_sides h hr).1.add (aff_sides h hr).2).congr fun x P m _ => by simp [sweepAt, pieceAt, h]

/-- The size of a designated bridge. -/
def cutAt (x : PalmSample) (P : ℝ) (m : MosaicMarks) (h i : ℕ) : ℤ := mosaicFirstValue x P h m (.bridge i)

theorem aff_bridge {i n ε} (h : (reqs c)[i]? = some (.bridge n ε)) :
    Aff c fun x P m => cutAt x P m c.key.requests i :=
  aff_key h (by simp [requestCoordinates]) (by simp)

theorem cutAt_eq {h i r} (hi : (mosaicRequests h)[i]? = some r) {e s j}
    (he : (readMosaicPiece x P (mosaicRequests h) m i r).events = [e]) (hs : e.step = .bridge s j) :
    cutAt x P m h i = j := by
  simp [cutAt, mosaicFirstValue, pieces_get, pieceAt, hi, he, hs]

/-- The size of a detached disk. -/
theorem child_size {n : S12.Address} {l : ℕ} {e : PeelEvent (ST1.representative x.2.1.1.1)}
    (he : (mosaicTrace x n)[l]? = some e) : (∀ s j, e.step = .bridge s j → j = e.child.filling.1) ∧
      ∀ s runs, e.step = .face s runs → runs.sum = e.child.filling.1 := by
  unfold mosaicTrace at he
  cases hc : mosaicCaller x n with
  | none => rw [hc] at he; simp at he
  | some c =>
    rw [hc] at he
    exact P1153.child_length (List.mem_of_getElem? he)

theorem chunk_of_ring {r : MosaicRequest} (h : isRing r = true) : r.isChunk = true := by
  cases r <;> simp_all [isRing, MosaicRequest.isChunk]

/-- **The size of a disk at its birth.** -/
theorem aff_birth (hC : Births c) {i : ℕ} {a : S12.Address} {t : MosaicTime}
    (hi : (reqs c)[i]? = some (MosaicRequest.terminal a t)) :
    Aff c fun x _ _ => ((mosaicCaller x a).map fun d => (d.disk.filling.1 : ℤ)).getD 0 := by
  obtain ⟨s, hs⟩ := hC i a t hi
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact ⟨.unit 0, fun x P m h => (hex ⟨x, P, m, h⟩).elim⟩
  obtain ⟨x0, P0, m0, h0⟩ := hex
  have root : ∀ x P m, c.Realized x P m → ∃ pair, embeddedCut (markedLoop x) = some pair ∧
      ((pair.1.filling.1 : ℤ) = ∑ i ∈ centrals (reqs c), outerAt x P m (reqs c) i) ∧
      ((pair.2.filling.1 : ℤ) = ∑ i ∈ centrals (reqs c), innerAt x P m (reqs c) i) := by
    intro x P m hR
    have A : Adm x P (reqs c) m := adm_of hR.1
    obtain ⟨d, hd, -⟩ := A.darts hi
    obtain ⟨pair, hp⟩ := cut_of hd
    obtain ⟨h1, h2⟩ := central_lengths A hp
    refine ⟨pair, hp, ?_, ?_⟩
    · rw [h1]; exact_mod_cast (P874.central_split x hp).2.1
    · rw [h2]; exact_mod_cast (P874.central_split x hp).2.2.1
  have hcen : ∀ i ∈ centrals (reqs c), ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true := by
    intro i hi
    obtain ⟨t, u, h⟩ := mem_centrals.mp hi
    exact ⟨_, h, rfl⟩
  cases s with
  | blue =>
    obtain rfl : a = [] := hs x0 P0 m0 h0
    refine (Aff.sum (centrals (reqs c)) fun i hi => aff_outer (hcen i hi).choose_spec.1 (hcen i hi).choose_spec.2).congr
      fun x P m hR => ?_
    obtain ⟨pair, hp, h1, -⟩ := root x P m hR
    rw [← h1]; simp [mosaicCaller, hp, freshCaller]
  | red =>
    obtain rfl : a = [0] := hs x0 P0 m0 h0
    refine (Aff.sum (centrals (reqs c)) fun i hi => aff_inner (hcen i hi).choose_spec.1 (hcen i hi).choose_spec.2).congr
      fun x P m hR => ?_
    obtain ⟨pair, hp, -, h1⟩ := root x P m hR
    rw [← h1]; simp [mosaicCaller, hp, freshCaller, descendMosaicCaller]
  | bridge j =>
    obtain ⟨-, n, ε, -, -, -, hj, -⟩ := hs x0 P0 m0 h0
    refine (aff_bridge hj).congr fun x P m hR => ?_
    have A : Adm x P (reqs c) m := adm_of hR.1
    obtain ⟨d, n', ε', p, e, hd, hj', hp, hev, he, hde⟩ := hs x P m hR
    obtain ⟨rfl, rfl⟩ : n' = n ∧ ε' = ε := by simpa using hj'.symm.trans hj
    simp only [pieceAt, hj, Option.map_some, Option.some.injEq] at hp
    subst hp
    obtain ⟨e', s, k, h1, h2, -, -⟩ := bridge_kind (A.valid j _ hj)
    obtain rfl : e' = e := by simpa using h1.symm.trans hev
    rw [cutAt_eq hj hev h2, hd, (child_size he).1 _ _ h2, ← hde]; rfl
  | ring C =>
    have hC' : ∀ i ∈ C, ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true := by
      obtain ⟨-, n, l, -, -, -, -, -, -, -, -, h, -⟩ := hs x0 P0 m0 h0
      intro i hi
      obtain ⟨r, h1, h2, -⟩ := mem_rings.mp (Finset.mem_filter.mp (h hi)).1
      exact ⟨r, h1, chunk_of_ring h2⟩
    refine (Aff.sum C fun i hi => aff_inner (hC' i hi).choose_spec.1 (hC' i hi).choose_spec.2).congr
      fun x P m hR => ?_
    have A : Adm x P (reqs c) m := adm_of hR.1
    obtain ⟨d, n, l, e, side, runs, hd, he, hsr, hde, ⟨i0, h1, h2⟩, h, h3⟩ := hs x P m hR
    subst h2
    rw [Finset.sum_subset h h3, (ring_lengths A h1 he hsr).2, hd, (child_size he).2 _ _ hsr, ← hde]; rfl

end CriticalFK.P865

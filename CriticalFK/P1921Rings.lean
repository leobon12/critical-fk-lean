import CriticalFK.P1921Shape
import CriticalFK.P1598Term

/-! P1921: the slices of a whole chart tile their rings; the last disk of a caller is its terminal. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1921
open I01 P1302 P1598 S03 P873 P872 P865

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- A list which is cut into slices. -/
theorem tile_prod {ι M : Type*} [CommMonoid M] (f : ℕ → M) (J : Finset ι) (r : List ℕ) (lo hi : ι → ℕ) (hab : ∀ i ∈ J, lo i ≤ hi i)
    (hle : ∀ i ∈ J, hi i ≤ r.length) (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    (hcov : ∀ n < r.length, ∃ i ∈ J, lo i ≤ n ∧ n < hi i) :
    ∏ i ∈ J, ((cut r (lo i) (hi i)).map f).prod = (r.map f).prod := by
  have h3 : Finset.range r.length = J.biUnion fun i => Finset.Ico (lo i) (hi i) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ico]
    exact ⟨hcov n, fun ⟨i, h, h'⟩ => h'.2.trans_le (hle i h)⟩
  rw [list_prod f r, h3, Finset.prod_biUnion]
  · exact Finset.prod_congr rfl fun i hi => cut_prod _ (hle i hi) (hab i hi)
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn hn'
    simp only [Finset.mem_Ico] at hn hn'
    have := hsep i hi j hj hij
    omega

theorem two_pow (l : List ℕ) : (l.map fun n => 2 ^ n).prod = 2 ^ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.sum_cons, pow_add]

theorem two_len (l : List ℕ) : (l.map fun _ => 2).prod = 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ, mul_comm]

/-- The slices J tile a ring with word r. -/
structure Tiles (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (J : Finset (Fin c.key.schema.chunks)) (r : List ℕ) : Prop where
  word : ∀ j ∈ J, ringRuns (sl c x P m j) = r
  sep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (sl c x P m i).outerStop ≤ (sl c x P m j).outerStart ∨
      (sl c x P m j).outerStop ≤ (sl c x P m i).outerStart
  cover : ∀ n < r.length, ∃ j ∈ J, (sl c x P m j).outerStart ≤ n ∧ n < (sl c x P m j).outerStop

theorem Tiles.prod {M : Type*} [CommMonoid M] {J : Finset (Fin c.key.schema.chunks)} {r : List ℕ} (T : Tiles c x P m J r)
    (hx : c.Realized x P m) (f : ℕ → M) : ∏ j ∈ J, ((actualChunkRuns x P c.key.requests m j).map f).prod = (r.map f).prod := by
  rw [← tile_prod f J r (fun j => (sl c x P m j).outerStart) (fun j => (sl c x P m j).outerStop)
    (fun j _ => (slice_runs hx.1 j).2.1) (fun j hj => by have := (slice_runs hx.1 j).2.2; rwa [T.word j hj] at this) T.sep T.cover]
  exact Finset.prod_congr rfl fun j hj => by rw [(slice_runs hx.1 j).1, T.word j hj]

/-- Rings whose slices have equal lengths and sums. -/
theorem Tiles.same {y : PalmSample} {J : Finset (Fin c.key.schema.chunks)} {r r' : List ℕ} (T : Tiles c x P m J r) (T' : Tiles c y P m J r')
    (hx : c.Realized x P m) (hy : c.Realized y P m)
    (h : ∀ j ∈ J, (actualChunkRuns x P c.key.requests m j).length = (actualChunkRuns y P c.key.requests m j).length ∧
      (actualChunkRuns x P c.key.requests m j).sum = (actualChunkRuns y P c.key.requests m j).sum) : r.length = r'.length ∧ r.sum = r'.sum := by
  constructor
  · refine Nat.pow_right_injective le_rfl ?_
    change 2 ^ r.length = 2 ^ r'.length
    rw [← two_len, ← two_len, ← T.prod hx, ← T'.prod hy]
    exact Finset.prod_congr rfl fun j hj => by rw [two_len, two_len, (h j hj).1]
  · refine Nat.pow_right_injective le_rfl ?_
    change 2 ^ r.sum = 2 ^ r'.sum
    rw [← two_pow, ← two_pow, ← T.prod hx, ← T'.prod hy]
    exact Finset.prod_congr rfl fun j hj => by rw [two_pow, two_pow, (h j hj).2]

/-- Rings with the same slices. -/
theorem Tiles.word_eq {y : PalmSample} {J : Finset (Fin c.key.schema.chunks)} {r r' : List ℕ} (T : Tiles c x P m J r) (T' : Tiles c y P m J r')
    (hx : c.Realized x P m) (hy : c.Realized y P m)
    (hs : ∀ j ∈ J, (sl c x P m j).outerStart = (sl c y P m j).outerStart ∧ (sl c x P m j).outerStop = (sl c y P m j).outerStop)
    (h : ∀ j ∈ J, actualChunkRuns x P c.key.requests m j = actualChunkRuns y P c.key.requests m j) : r = r' := by
  have hl := (T.same T' hx hy fun j hj => by rw [h j hj]; exact ⟨rfl, rfl⟩).1
  refine List.ext_getElem hl fun n hn hn' => ?_
  obtain ⟨j, hj, h1, h2⟩ := T.cover n hn
  have h3 := h j hj
  rw [(slice_runs hx.1 j).1, (slice_runs hy.1 j).1, T.word j hj, T'.word j hj, ← (hs j hj).1, ← (hs j hj).2] at h3
  have h4 := congrArg (fun l => l.getD (n - (sl c x P m j).outerStart) 0) h3
  simp only [cut_getD h1 h2] at h4
  simpa [List.getD_eq_getElem?_getD, hn, hn'] using h4

namespace St
variable (G : St c P m x)
include G

theorem sl_separate {i j : Fin c.key.schema.chunks} (hij : i ≠ j) : (sl c x P m i).Separate (sl c x P m j) :=
  G.adm.separate _ _ _ _ (c_spec i).1 (c_spec j).1 fun h =>
    hij (Fin.ext ((c_spec i).2.2.1.symm.trans (h ▸ (c_spec j).2.2.1)))

theorem central_tiles : Tiles c x P m (ringCentral c) (centralRuns x) := by
  refine ⟨fun j hj => ?_, fun i hi j hj hij => ?_, fun n hn => ?_⟩
  · obtain ⟨t, u, h⟩ := (Finset.mem_filter.1 hj).2
    exact ring_central ⟨t, u, by rw [sl_request, h]⟩
  · obtain ⟨t, u, h⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨t', u', h'⟩ := (Finset.mem_filter.1 hj).2
    exact centrals_apart ⟨t, u, by rw [sl_request, h]⟩ ⟨t', u', by rw [sl_request, h']⟩ (G.sl_separate hij)
  · rw [central_length] at hn
    obtain ⟨pair, hp⟩ := P1597.cut_exists G.adm
    obtain ⟨k, rfl⟩ := (central_panel hp).2.2.1 n hn
    obtain ⟨i, hi, h⟩ := central_full G.adm hp k
    obtain ⟨t, u, hi⟩ := mem_centrals.mp hi
    rw [span_eq hi] at h
    obtain ⟨j, hj, hj'⟩ := chunk_of_piece (x := x) (P := P) (m := m) hi rfl
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, t, u, hj'⟩, by rw [hj]; exact Finset.mem_Ico.mp h⟩

theorem face_tiles {a : S12.Address} {t : ℕ} {j₀} (h₀ : j₀ ∈ ringAt c x P m a t) :
    ∃ e s runs, (mosaicTrace x a)[t]? = some e ∧ e.step = .face s runs ∧ Tiles c x P m (ringAt c x P m a t) runs := by
  obtain ⟨-, hj, ha, ht⟩ := Finset.mem_filter.1 h₀
  obtain ⟨e, sd, runs, h1, h2, h3, h4, -⟩ := chunk_face G.real.1 (c_spec j₀).1 (c_spec j₀).2.1 hj
  change (mosaicTrace x (cR c j₀).address)[(sl c x P m j₀).first]? = some e at h3
  rw [ha, ht] at h3
  refine ⟨e, sd, runs, h3, h2, fun j hj' => ?_, fun i hi j hj' hij => ?_, fun n hn => ?_⟩
  · obtain ⟨-, hj1, ha1, ht1⟩ := Finset.mem_filter.1 hj'
    obtain ⟨e', s', runs', -, h2', h3', h4', -⟩ := chunk_face G.real.1 (c_spec j).1 (c_spec j).2.1 hj1
    change (mosaicTrace x (cR c j).address)[(sl c x P m j).first]? = some e' at h3'
    rw [ha1, ht1, h3] at h3'
    cases h3'
    rw [h2] at h2'
    cases h2'
    exact h4'
  · obtain ⟨-, hj1, ha1, ht1⟩ := Finset.mem_filter.1 hi
    obtain ⟨-, hj2, ha2, ht2⟩ := Finset.mem_filter.1 hj'
    obtain ⟨-, -, hl1, -⟩ := jump_facts G.real.1 (sl_mem i) (by rw [sl_request]; exact hj1)
    obtain ⟨-, -, hl2, -⟩ := jump_facts G.real.1 (sl_mem j) (by rw [sl_request]; exact hj2)
    exact jumps_apart (by rw [sl_request]; exact hj1) (by rw [sl_request]; exact hj2) (G.sl_separate hij)
      (by rw [sl_request, sl_request, ha1, ha2]) (ht1.trans ht2.symm) hl1 hl2
  · have hi := (c_spec j₀).1
    have hR : isRing (cR c j₀) = true := by
      rcases P1597.ring_of_jump hj with h | ⟨a, ε, h⟩
      · exact h
      · have := (c_spec j₀).2.1; rw [h] at this; cases this
    obtain ⟨i', r', hi', g1, g2, g3, g4, g5⟩ := ring_full G.adm (mem_rings.mpr ⟨_, hi, hR, rfl⟩)
      (by rw [firstAt_eq hi, ha]; change (mosaicTrace x a)[(sl c x P m j₀).first]? = some e; rw [ht]; exact h3) h2 hn
    rw [firstAt_eq hi, firstAt_eq hi'] at g3
    obtain ⟨j, hj1, hj2⟩ := chunk_of_piece (x := x) (P := P) (m := m) hi' (by cases r' <;> simp_all [isRing, MosaicRequest.isChunk])
    refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, by rw [hj1]; exact ⟨g4, g5⟩⟩
    · rw [hj2]; exact (P865.ring_jump g1).1
    · rw [hj2, g2, ha]
    · rw [hj1]; exact g3.trans ht

/-- The survivor of the code is the disk of the terminal. -/
theorem rest_terminal {q : ℕ} {a t} (hq : (rq c)[q]? = some (MosaicRequest.terminal a t)) :
    a ∈ callers c ∧ restOf c x P m a = termDisk c x P m q ∧ P1751.terminalAt c P m x q = some (termDisk c x P m q) := by
  have hmem := pc_mem (x := x) (P := P) (m := m) hq
  have ha : a ∈ callers c := by
    have := address_caller hmem
    rwa [pc_request] at this
  refine ⟨ha, ?_⟩
  obtain ⟨d, hd⟩ := G.caller ha
  have hstop := G.stop_terminal hq
  set L := stopStep c x P m a with hL
  have hLe : L ≤ (mosaicTrace x a).length := G.stop_le ha
  obtain ⟨z, hz⟩ := state_exists hd hLe
  have h1 : (pc c x P m q (.terminal a t)).after = some z := by
    rw [← hz, hstop]; rfl
  have h2 : (pc c x P m q (.terminal a t)).last = L := by rw [hstop]; rfl
  obtain ⟨z', hz', hpos⟩ := G.adm.alive q a t hq
  have : z' = z := Option.some.inj (hz'.symm.trans h1)
  subst this
  have h3' : (pc c x P m q (.terminal a t)).terminalDisk = some (if L = 0 ∧ d.fresh = true then z'.disk else z'.pointedDisk).filling := by
    simp only [MosaicPiece.terminalDisk, MosaicPiece.terminalCell, h1, h2, pc_request, MosaicRequest.address, hd,
      Option.map_some, Option.getD_some]
  have h3 : termDisk c x P m q = (if L = 0 ∧ d.fresh = true then z'.disk else z'.pointedDisk).filling := by
    unfold termDisk
    rw [pc_get hq]
    simp only [Option.bind_some, h3', Option.getD_some]
  have h4 : restOf c x P m a = if L = 0 then d.disk.filling else z'.pointedDisk.filling := by
    unfold restOf
    rw [hd, Option.map_some, Option.getD_some, code_rest hd, min_eq_left hLe, hz]
    rfl
  refine ⟨?_, by unfold P1751.terminalAt; rw [pc_get hq, Option.bind_some, h3', h3]⟩
  rw [h3, h4]
  by_cases h0 : L = 0
  · rw [h0] at hz
    have hdz : z'.disk = d.disk := by
      have : mosaicState x a 0 = some ⟨d.disk, frameAt d.disk.boundary d.sourceIndex
        (d.disk.boundary.idxOf ((d.target x.2.1).getD d.active))⟩ := by simp [mosaicState, hd]
      rw [hz] at this
      rw [Option.some.inj this]
    rw [ite_eq_left h0]
    by_cases hf : d.fresh = true
    · rw [ite_eq_left ⟨h0, hf⟩, hdz]
    · rw [ite_eq_right (fun h => hf h.2)]
      exact (start_pointed hd (by simpa using hf) (hdz ▸ hpos) hz).symm
  · rw [ite_eq_right h0, ite_eq_right (fun h => h0 h.1)]

/-- The rest has the perimeter at the end of the chain. -/
theorem rest_perim {a : S12.Address} (ha : a ∈ callers c) : (restOf c x P m a).1 = perim x a (stopStep c x P m a) := by
  obtain ⟨d, hd⟩ := G.caller ha
  unfold restOf
  rw [hd, Option.map_some, Option.getD_some, rest_size hd, min_eq_left (G.stop_le ha)]

end St
end CriticalFK.P1921

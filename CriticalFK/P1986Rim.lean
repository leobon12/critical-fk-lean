import CriticalFK.P1986Kin

/-! P1986. The lengths of the rims of the callers are combinations without marks, and of the order of the scale. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P1986
open I01 P1402 P1893 P1957
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P965 (IsCut BornAt jumpAt rimLen)
open P865 (isRing outerAt innerAt centrals)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a b : S12.Address}
variable {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales} {A : Set ℕ} {E : Set BirthMark}

/-- Of the exact order of the scale, and positive. -/
def Big (Q : ℕ → ℝ) (y : ℕ → ℤ) : Prop := ∃ l : ℝ, 0 < l ∧ Tendsto (fun j => (y j : ℝ) / Q j) atTop (𝓝 l)

theorem Big.congr {y y' : ℕ → ℤ} (h : Big Q y) (e : ∀ j, y' j = y j) : Big Q y' := by rwa [show y' = y from funext e]

theorem Big.sum {ι : Type} {S : Finset ι} (hS : S.Nonempty) {f : ι → ℕ → ℤ} (h : ∀ i ∈ S, Big Q (f i)) : Big Q fun j => ∑ i ∈ S, f i j := by
  choose! l h1 h2 using h
  refine ⟨∑ i ∈ S, l i, Finset.sum_pos h1 hS, (tendsto_finsetSum S h2).congr fun j => ?_⟩
  push_cast; rw [Finset.sum_div]

theorem base_big (H : Run c Q M X s) (i : Ix c) {y : ℕ → ℤ} (hy : ∀ j, RR c Q M X A i j = y j) (h0 : ∀ j, 0 ≤ y j) : Big Q y := by
  have F := H.free A
  have h1 : Tendsto (fun j => (y j : ℝ) / Q j) atTop (𝓝 (lims c s i)) := (F.lim i).congr fun j => by rw [hy]
  refine ⟨_, lt_of_le_of_ne (ge_of_tendsto' h1 fun j => ?_) fun h => ?_, h1⟩
  · have := H.one j
    have h2 : (0 : ℝ) ≤ y j := by exact_mod_cast h0 j
    positivity
  · refine F.free (Pi.single i 1) (fun h => ?_) ?_
    · have := congrFun h i; simp at this
    · rw [Finset.sum_eq_single i]
      · simp [← h]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · simp

theorem outer_big (H : Run c Q M X s) {i} {r : MosaicRequest} (hi : (requests c)[i]? = some r) (hr : r.isChunk = true) :
    Big Q fun j => outerAt (X j) (Q j) (M j) (requests c) i := by
  obtain ⟨q, hq⟩ := P1960.keyForm_one (P1960.outer_mem' hi hr)
  have e3 : c.key.schema.first[q] = .outer (chunkRank (requests c) i) := hq
  refine base_big (A := ∅) H (.inl q) (fun j => ?_) fun j => ?_
  · simp only [RR, rawOf, e3, corr, mem_empty_iff_false, ite_false, add_zero, chartCoordinates]
    simp [mosaicFirstValue, P865.outer_value hi hr, outerAt, P865.pieceAt, hi]
  · simp only [outerAt, P865.pieceAt, hi, Option.map_some, Option.getD_some]; positivity

theorem inner_big (H : Run c Q M X s) {i} {r : MosaicRequest} (hi : (requests c)[i]? = some r) (hr : r.isChunk = true) :
    Big Q fun j => innerAt (X j) (Q j) (M j) (requests c) i := by
  obtain ⟨l, h1, h2⟩ := outer_big H hi hr
  refine ⟨l, h1, ?_⟩
  have hlt : chunkRank (requests c) i < c.key.schema.chunks :=
    (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isChunk _ hi hr)).1
  have h3 := h2.add (disc_small H (chunkRank (requests c) i))
  rw [add_zero] at h3
  refine h3.congr fun j => ?_
  have e : (chartCoordinates c.key (X j) (Q j) (M j)).e ⟨_, hlt⟩ =
      innerAt (X j) (Q j) (M j) (requests c) i - outerAt (X j) (Q j) (M j) (requests c) i := by
    change mosaicInner (X j) (Q j) c.key.requests (M j) ⟨_, hlt⟩ - mosaicOuter (X j) (Q j) c.key.requests (M j) ⟨_, hlt⟩ = _
    simp only [mosaicInner, mosaicOuter, P865.outer_value hi hr, innerAt, outerAt, P865.pieceAt, hi, Option.map_some, Option.getD_some]
  rw [← add_div, disc, dite_eq_left hlt, e]
  push_cast; ring

theorem bridge_big (H : Run c Q M X s) {i n ε} (hi : (requests c)[i]? = some (.bridge n ε)) :
    Big Q fun j => P865.cutAt (X j) (Q j) (M j) c.key.requests i := by
  obtain ⟨q, hq⟩ := P1960.keyForm_one (P1960.bridge_mem hi)
  have e3 : c.key.schema.first[q] = .bridge i := hq
  refine base_big (A := ∅) H (.inl q) (fun j => ?_) fun j => ?_
  · simp only [RR, rawOf, e3, corr, add_zero, chartCoordinates, P865.cutAt]
  · simp only [P865.cutAt, mosaicFirstValue]; split <;> positivity

/-- The rims of the two roots. -/
theorem root_rims (h : Draft c P m x) : rimLen x [] = ∑ i ∈ centrals (requests c), outerAt x P m (requests c) i ∧
    rimLen x [0] = ∑ i ∈ centrals (requests c), innerAt x P m (requests c) i ∧ (centrals (requests c)).Nonempty ∧ rimLen x [] = palmBlue x ∧ rimLen x [0] = palmRed x := by
  obtain ⟨pair, hp⟩ := P1960.root_cut (real' h)
  obtain ⟨h1, h2⟩ := P865.central_lengths (adm' h) hp
  obtain ⟨-, h3, h4, -⟩ := P874.central_split x hp
  have e1 : mosaicCaller x [] = some (freshCaller x.2.1 pair.1 true) := by simp [mosaicCaller, hp]
  have e2 : mosaicCaller x [0] = some (freshCaller x.2.1 pair.2 true) := by simp [mosaicCaller, hp, descendMosaicCaller]
  have g1 : rimLen x [] = palmBlue x := by rw [P1645.rimLen_eq e1, ← h3]; rfl
  have g2 : rimLen x [0] = palmRed x := by rw [P1645.rimLen_eq e2, ← h4]; rfl
  obtain ⟨j, hj, -⟩ := P865.central_full (adm' h) hp ⟨0, (P865.central_panel hp).1⟩
  exact ⟨g1.trans h1.symm, g2.trans h2.symm, ⟨j, hj⟩, g1, g2⟩

/-- The rim of a child which a bridge or a ring cuts off. -/
theorem born_rim {n : S12.Address} {h i : ℕ} {z e} (hb : BornAt x P h m n b i z e) :
    (∀ σ k, e.step = .bridge σ k → rimLen x b = k) ∧ ∀ σ runs, e.step = .face σ runs → rimLen x b = runs.sum := by
  obtain ⟨⟨hz, he⟩, d, hd, hd'⟩ := hb
  obtain ⟨h1, h2⟩ := P1645.step_lengths hz he
  have h3 : rimLen x b = e.child.filling.1 := by rw [P1645.rimLen_eq hd', P505.detachedCaller_disk]
  exact ⟨fun σ k hs => by rw [h3, h1 σ k hs], fun σ runs hs => by rw [h3, (h2 σ runs hs).1]⟩

/-- **The rims.** -/
theorem rim_cb (H : Run c Q M X s) (hb : b ∈ callers c) :
    (Cb c Q M X (ins c (Q 0) (M 0) (X 0) b) E fun j => rimLen (X j) b) ∧ Big Q fun j => rimLen (X j) b := by
  have hc : ∀ i ∈ centrals (requests c), ∃ t u, (requests c)[i]? = some (.central t u) := fun i hi => P865.mem_centrals.1 hi
  by_cases h1 : b = []
  · subst h1
    have h2 := fun j => root_rims (H.draft j)
    refine ⟨(Comb.sum _ (f := fun i j => outerAt (X j) (Q j) (M j) (requests c) i) fun i hi => ?_).congr (.of_forall fun j => (h2 j).1),
      (Big.sum (h2 0).2.2.1 (f := fun i j => outerAt (X j) (Q j) (M j) (requests c) i) fun i hi => ?_).congr fun j => (h2 j).1⟩
    · obtain ⟨t, u, h3⟩ := hc i hi
      exact cb_outer h3 rfl (by rw [ins_nil]; exact notMem_empty _)
    · obtain ⟨t, u, h3⟩ := hc i hi
      exact outer_big H h3 rfl
  by_cases h2 : b = [0]
  · subst h2
    have h2 := fun j => root_rims (H.draft j)
    refine ⟨(Comb.sum _ (f := fun i j => innerAt (X j) (Q j) (M j) (requests c) i) fun i hi => ?_).congr (.of_forall fun j => (h2 j).2.1),
      (Big.sum (h2 0).2.2.1 (f := fun i j => innerAt (X j) (Q j) (M j) (requests c) i) fun i hi => ?_).congr fun j => (h2 j).2.1⟩
    · obtain ⟨t, u, h3⟩ := hc i hi
      exact cb_inner h3 rfl (by rw [ins_red]; exact ⟨i, hi, rfl⟩)
    · obtain ⟨t, u, h3⟩ := hc i hi
      exact inner_big H h3 rfl
  obtain ⟨i, r, B⟩ := by_ex (H.draft 0) hb h1 h2
  have hs := fun j => by_born (H.draft j) hb h1 h2 (H.by_all hb h1 h2 B j)
  choose z e h3 h4 h5 using hs
  cases hu : P1923.isUp r with
  | false =>
    obtain ⟨n, ε, rfl⟩ := not_up B.jump hu
    have h6 : ∀ j, rimLen (X j) b = P865.cutAt (X j) (Q j) (M j) c.key.requests i := fun j => by
      have h7 := h5 j
      simp only [hu, Bool.false_eq_true, ite_false] at h7
      obtain ⟨σ, k, h7⟩ := h7
      rw [(born_rim (h3 j)).1 σ k h7, P865.cutAt_eq B.get (h4 j) h7]
    exact ⟨(cb_first (P1960.bridge_mem B.get) (by simp) (by simp)).congr (.of_forall h6), (bridge_big H B.get).congr h6⟩
  | true =>
    have hr := ring_up B.jump hu
    have h6 : ∀ j, rimLen (X j) b = ∑ i' ∈ ringSet c (Q 0) (M 0) (X 0) b.dropLast i, innerAt (X j) (Q j) (M j) (requests c) i' := fun j => by
      have h7 := h5 j
      simp only [hu, ite_true] at h7
      obtain ⟨σ, runs, h7⟩ := h7
      have h8 := (h3 j).1
      rw [← B.addr] at h8 ⊢
      rw [(born_rim (h3 j)).2 σ runs h7, H.ringSet_eq B.get B.jump 0 j, (ring_two (H.draft j) B.get B.jump hr h8 h7).2]
    refine ⟨(Comb.sum _ (f := fun i j => innerAt (X j) (Q j) (M j) (requests c) i) fun i' hi' => ?_).congr (.of_forall h6),
      (Big.sum ⟨i, B.addr ▸ self_ring B.get hr⟩ (f := fun i j => innerAt (X j) (Q j) (M j) (requests c) i) fun i' hi' => ?_).congr h6⟩
    · obtain ⟨r', g1, g2, -⟩ := ringSet_mem hi'
      exact cb_inner g1 (P865.chunk_of_ring g2) (ringSet_ins (H.draft 0) hb h1 h2 B hr hi')
    · obtain ⟨r', g1, g2, -⟩ := ringSet_mem hi'
      exact inner_big H g1 (P865.chunk_of_ring g2)

end CriticalFK.P1986

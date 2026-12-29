import CriticalFK.P2079Term
import CriticalFK.P878Rows
import CriticalFK.P1994Cells

/-! P2079, part 4: the entries of the sweeps of a block. The sweeps of the layout are the sweeps of the group (`row_sweep`, `sweep_row`); their windows are disjoint (`windows_apart`); from some size on
the member number n of the sorted list is the child of rank n of all sweeps together (`sweep_rank`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2079
open S08 I01 P1153 P1374 P1160 P1823 P1866
open P2036 (nd)
open P873 (child)
open P1996 (HasRank Spot Located kindAt IsSpan refinedCell limitOf cutTime)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks}

theorem child_both {a a' : S12.Address} {m m' : ℕ} (h : child a m = child a' m') : a = a' ∧ m = m' := by
  have key : ∀ {a a' : S12.Address} {m m' : ℕ}, child a m = child a' m' → a = a' := by
    intro a a' m m' h
    unfold P873.child at h
    split_ifs at h with h1 h2 h2
    · rw [h1, h2]
    · have g1 := congrArg List.length h
      have g2 := List.length_pos_iff.2 h2
      simp only [List.length_append, List.length_singleton] at g1; omega
    · have g1 := congrArg List.length h
      have g2 := List.length_pos_iff.2 h1
      simp only [List.length_append, List.length_singleton] at g1; omega
    · exact (List.append_inj' h rfl).1
  obtain rfl := key h
  exact ⟨rfl, P1696.child_inj h⟩

theorem kind_sweep {k i : ℕ} {n t u} (h1 : (c.groups.getD b.val [])[k]? = some i) (h2 : (mosaicRequests c.key.requests)[i]? = some (.sweep n t u)) : kindAt c b k = some 1 := by
  unfold kindAt pieceRequest; rw [h1]; simp only [Option.bind_some, h2, Option.map_some]; rfl

/-- **The steps of a sweep** belong to its spot. -/
theorem sweep_data (R : Ready x c z) {l : ℕ → Spot} (L : Located x c b z l) {k i : ℕ} {n t u} (h1 : (c.groups.getD b.val [])[k]? = some i)
    (h2 : (mosaicRequests c.key.requests)[i]? = some (.sweep n t u)) :
    ∃ f h, Stop x.primary z.1 (l k).1 (nd (surfaceInput x z.1) (l k).1) 1 f (l k).2.1 ∧ Stop x.primary z.1 (l k).1 (nd (surfaceInput x z.1) (l k).1) 0 h (l k).2.2 ∧ ∀ᶠ j in atTop,
      f j < h j ∧ requestStep (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 n t = f j ∧
      requestStep (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 n u = h j ∧
      mosaicCaller (x.primary.finite j z.1) n = finiteCaller (x.primary.finite j z.1) (l k).1 ∧ h j ≤ (requestTrace (x.primary.finite j z.1) (l k).1).length := by
  have g := R.fit.sam.fine.base
  have hG := R.fit.sam.fine.good
  have F := P2066.facts_of R.fit
  have hk := kind_sweep h1 h2
  have hl : P1311.Legal x.primary z.1 z.2 c.key.requests := R.real.mono fun j hj => hj.1.2.1
  have hS := R.real.mono fun j hj => hj.1.2.2.1
  have hV := hl.at h2
  obtain ⟨a, v, f, h, s, τ, ha, hf, hst, hlife, -, -, q1, q2, q3⟩ := sweep_ends g hG R.quiet hl hS h2
  obtain rfl : nd (surfaceInput x z.1) a = v := Sum.inr.inj ((F.tree.node a).symm.trans ha)
  have hne : (τ : ℝ) ≠ (life (nd (surfaceInput x z.1) a)).toReal := by
    obtain ⟨f', s', w1, w2, -, w3⟩ := cut_end g hG ha hf hl.positive R.quiet (hV.mono fun j hj => hj.2.2.2.2.1)
    have : (τ : ℝ) = s' := tendsto_nhds_unique (q2.1.congr' (by
      filter_upwards [q3, w3] with j r1 r2
      rw [← r1.2.2, r2])) (w1.tendsto g ha)
    rwa [this]
  have hτ : (τ : ℝ≥0∞) < P598.lifeOf (nd (surfaceInput x z.1) a) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_iff_lt_toReal τ.2 (g.life a _ ha)).2 (hlife.lt_of_ne hne)
  have hw : FollowsWindow x.primary z.1 (fun j => refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,0,1))) a s τ := by
    refine ⟨_, f, h, s, τ, ha, rfl, rfl, hst, hlife, q1, q2, ?_⟩
    filter_upwards [q3, hf, hV] with j ⟨w1, w2, w3⟩ w4 w5
    have e := P1866.part_eq w4 w2 w3 (by rw [← w2, ← w3]; exact w5.2.2.2.2.2.2) 0 1
    show ((blockPiece c b _ _ _ k).map fun p => p.part 0 (min 1 1)).getD ∅ = _
    rw [P1996.piece_at h1 h2, min_self]
    refine e.trans ?_
    simp only [max_self, min_self, Rat.cast_zero, zero_mul, Nat.floor_zero, add_zero, Rat.cast_one, one_mul, Nat.floor_natCast]
    rw [Nat.add_sub_cancel' w1.le]
  obtain ⟨u1, u2⟩ := L.sweep k hk
  have hst' : (l k).2.1 < (l k).2.2 := by obtain ⟨_, _, h, _⟩ := u1; exact h
  have e0 : cutTime (l k).2.1 (l k).2.2 0 = (l k).2.1 := by simp [cutTime]
  have e1 : cutTime (l k).2.1 (l k).2.2 (min 1 1) = (l k).2.2 := by simp [cutTime, add_tsub_cancel_of_le hst'.le]
  have u2 := u2 0 1 (by norm_num)
  rw [e0, e1] at u2
  have u3 : l k = (a, s, τ) := R.uniq.span (l k) (a, s, τ) u1 ⟨_, F.node_at a, hst, hτ⟩
    (((P2078.limits_of R.fit _ _ _ _).1 u2).symm.trans ((P2078.limits_of R.fit _ _ _ _).1 hw))
  rw [u3]
  refine ⟨f, h, q1, q2, ?_⟩
  obtain ⟨a', v', W⟩ := P1291.swept_of R.good hl h2
  filter_upwards [q3, hf, W.name, W.le] with j ⟨w1, w2, w3⟩ w4 w5 w6
  refine ⟨w1, w2, w3, w4, ?_⟩
  rw [← w3, ← P1374.trace_same w4, P1374.trace_same w5]
  exact w6

/-- A sweep of the layout is a sweep of the group. -/
theorem row_sweep (hx : ∃ y P m, c.Realized y P m) {s : ℕ} (h : s ∈ (compiledLayout c b).sweeps) :
    ∃ (k i : ℕ) (n : S12.Address) (t u : MosaicTime), (c.groups.getD b.val [])[k]? = some i ∧ (mosaicRequests c.key.requests)[i]? = some (.sweep n t u) ∧ s = sweepRank (mosaicRequests c.key.requests) i := by
  obtain ⟨y, P, m, hx⟩ := hx
  obtain ⟨i, hi, r, h1, h2, h3⟩ := P1994.sweep_group hx (P1118.layout_sweep h)
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hi
  cases r <;> first | exact ⟨k, i, _, _, _, hk, h1, h3⟩ | cases h2

/-- A sweep of the group is a sweep of the layout. -/
theorem sweep_row (hx : ∃ y P m, c.Realized y P m) {k i : ℕ} {n t u} (h1 : (c.groups.getD b.val [])[k]? = some i) (h2 : (mosaicRequests c.key.requests)[i]? = some (.sweep n t u)) :
    sweepRank (mosaicRequests c.key.requests) i ∈ (compiledLayout c b).sweeps := by
  obtain ⟨y, P, m, hx⟩ := hx
  have h : SlotRowQuery.left (sweepRank (mosaicRequests c.key.requests) i) ∈ c.rows[b] := by
    rw [P878.group_rows hx b, List.mem_dedup]
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨i, by rw [← List.getD_eq_getElem?_getD]; exact List.mem_of_getElem? h1, ?_⟩)
    unfold pieceRows
    rw [h2]
    simp [MosaicRequest.isSweep, MosaicRequest.isChunk]
  simp only [compiledLayout, List.mem_dedup, List.mem_filterMap]
  exact ⟨_, h, rfl⟩

/-- An operation with a disk of positive perimeter belongs to one sweep of a realized chart. -/
theorem one_sweep {y : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized y P m) {i i' : ℕ} {n t u n' t' u'} (h : (mosaicRequests c.key.requests)[i]? = some (.sweep n t u))
    (h' : (mosaicRequests c.key.requests)[i']? = some (.sweep n' t' u')) {e} (he : e ∈ (readMosaicPiece y P (mosaicRequests c.key.requests) m i (.sweep n t u)).events)
    (he' : e ∈ (readMosaicPiece y P (mosaicRequests c.key.requests) m i' (.sweep n' t' u')).events) (hp : 0 < e.child.filling.1) : i = i' := by
  have h1 := List.pairwise_iff_getElem.1 hx.1.2.2.2.2.2.2.2.2.1.1
  have key : ∀ {i i' : ℕ} {n t u n' t' u'}, (mosaicRequests c.key.requests)[i]? = some (.sweep n t u) → (mosaicRequests c.key.requests)[i']? = some (.sweep n' t' u') →
      e ∈ (readMosaicPiece y P (mosaicRequests c.key.requests) m i (.sweep n t u)).events → e ∈ (readMosaicPiece y P (mosaicRequests c.key.requests) m i' (.sweep n' t' u')).events → ¬ i < i' := by
    intro i i' n t u n' t' u' h h' he he' hlt
    obtain ⟨l1, g1⟩ := List.getElem?_eq_some_iff.1 (P1159.piece_at (x := y) (P := P) (m := m) h)
    obtain ⟨l2, g2⟩ := List.getElem?_eq_some_iff.1 (P1159.piece_at (x := y) (P := P) (m := m) h')
    have h3 := h1 i i' l1 l2 hlt
    rw [g1, g2] at h3
    refine P874.key_ne_of_disjoint hp (h3.mono (fun d hd => ?_) fun d hd => ?_) rfl
    · exact ⟨e, he, hd⟩
    · exact ⟨e, he', hd⟩
  have := key h h' he he'
  have := key h' h he' he
  omega

/-- The disks of the sweeps of a block, not yet sorted. -/
def sweepList (a : BlockAtom c b) : List BlockDisk := (List.finRange (compiledLayout c b).sweeps.length).flatMap fun i => List.ofFn fun k : Fin (a.1.1.1.1 i) =>
  ((a.1.1.1.2 i k).2.2, (true, i.val, k.val))

theorem mem_disks {a : BlockAtom c b} {d : BlockDisk} : d ∈ sweepList a ↔ ∃ (i : Fin (compiledLayout c b).sweeps.length) (k : Fin (a.1.1.1.1 i)), d = ((a.1.1.1.2 i k).2.2, (true, i.val, k.val)) := by
  simp only [sweepList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_ofFn, eq_comm]

theorem disks_nodup (a : BlockAtom c b) : (sweepList a).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i _ => List.nodup_ofFn.2 fun k k' h => ?_, (List.nodup_finRange _).imp fun {i i'} hne => ?_⟩
  · exact Fin.ext (congrArg (fun d : BlockDisk => d.2.2.2) h)
  · intro d h1 h2
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 h1
    obtain ⟨k', h⟩ := List.mem_ofFn.1 h2
    exact hne (Fin.ext (congrArg (fun d : BlockDisk => d.2.2.1) h).symm)

/-- The entry which belongs to a disk of the list. -/
theorem block_sweep {y : PalmSample} {P : ℝ} {m : MosaicMarks} {i r k s : ℕ} {D : S13.TaggedDisk}
    (h : ((sweepList (actualBlockAtom c b y P m)).mergeSort fun x y => decide (x.1.1 ≥ y.1.1))[i]? = some (D, (true, r, k)))
    (hr : (compiledLayout c b).sweeps[r]? = some s) {p} (hp : pieceWithSweep (finiteMosaicPieces y P c.key.requests m) s = some p) :
    blockEntry c b y P m ((compiledLayout c b).terminals.length + i) = sweepEntry y p k := by
  have h1 : (blockDisks (actualBlockAtom c b y P m))[(compiledLayout c b).terminals.length + i]? = some (D, (true, r, k)) := by
    unfold blockDisks
    rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn, Nat.add_sub_cancel_left]
    exact h
  have h2 : blockDiskAt (actualBlockAtom c b y P m) ((compiledLayout c b).terminals.length + i) = (D, (true, r, k)) := by unfold blockDiskAt; rw [h1]; rfl
  unfold blockEntry
  rw [ite_eq_right (not_le.2 (List.getElem?_eq_some_iff.1 h1).1), h2]
  simp only [ite_true, hr, Option.bind_eq_bind, Option.bind_some, hp]

end CriticalFK.P2079

import CriticalFK.P2079Finite

/-! P2079, part 6: `Table` collects the sweeps of the layout with their spots and steps; their windows share no child (`windows_apart`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2079
open S08 I01 P1153 P1374 P1160 P1823 P1866
open P2036 (nd)
open P873 (child)
open P1996 (HasRank Spot Located kindAt IsSpan refinedCell limitOf cutTime kidsIn)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks}

/-- Two places of the group with the same sweep have the same spot. -/
theorem same_spot (R : Ready x c z) {l : ℕ → Spot} (L : Located x c b z l) {k k' i : ℕ} {n t u} (h : (c.groups.getD b.val [])[k]? = some i) (h' : (c.groups.getD b.val [])[k']? = some i)
    (h2 : (mosaicRequests c.key.requests)[i]? = some (.sweep n t u)) : l k = l k' := by
  obtain ⟨u1, u2⟩ := L.sweep k (kind_sweep h h2)
  obtain ⟨u1', u2'⟩ := L.sweep k' (kind_sweep h' h2)
  have hst : (l k).2.1 < (l k).2.2 := by obtain ⟨_, _, h, _⟩ := u1; exact h
  have hst' : (l k').2.1 < (l k').2.2 := by obtain ⟨_, _, h, _⟩ := u1'; exact h
  have e0 : ∀ s t : ℝ≥0, cutTime s t 0 = s := fun s t => by simp [cutTime]
  have e1 : ∀ s t : ℝ≥0, s < t → cutTime s t (min 1 1) = t := fun s t h => by simp [cutTime, add_tsub_cancel_of_le h.le]
  have u2 := u2 0 1 (by norm_num)
  have u2' := u2' 0 1 (by norm_num)
  rw [e0, e1 _ _ hst] at u2
  rw [e0, e1 _ _ hst'] at u2'
  have e : (fun j => refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,0,1))) =
      fun j => refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k',0,1)) := by
    funext j
    show ((blockPiece c b _ _ _ k).map fun p => p.part 0 (min 1 1)).getD ∅ = ((blockPiece c b _ _ _ k').map fun p => p.part 0 (min 1 1)).getD ∅
    rw [P1996.piece_at h h2, P1996.piece_at h' h2]
  rw [e] at u2
  exact R.uniq.span _ _ u1 u1' (((P2078.limits_of R.fit _ _ _ _).1 u2).symm.trans ((P2078.limits_of R.fit _ _ _ _).1 u2'))

/-- The sweeps of the layout with their requests, spots and steps. -/
structure Table (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) (q : Fin (compiledLayout c b).sweeps.length → Spot)
    (i : Fin (compiledLayout c b).sweeps.length → ℕ) (n : Fin (compiledLayout c b).sweeps.length → S12.Address) (t u : Fin (compiledLayout c b).sweeps.length → MosaicTime)
    (f h : Fin (compiledLayout c b).sweeps.length → ℕ → ℕ) : Prop where
  req : ∀ r, (mosaicRequests c.key.requests)[i r]? = some (.sweep (n r) (t r) (u r))
  pos : ∀ r, (compiledLayout c b).sweeps[r] = sweepRank (mosaicRequests c.key.requests) (i r)
  inj : Function.Injective i
  first : ∀ r, Stop x.primary z.1 (q r).1 (nd (surfaceInput x z.1) (q r).1) 1 (f r) (q r).2.1
  last : ∀ r, Stop x.primary z.1 (q r).1 (nd (surfaceInput x z.1) (q r).1) 0 (h r) (q r).2.2
  ev : ∀ᶠ j in atTop, ∀ r, f r j < h r j ∧ requestStep (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 (n r) (t r) = f r j ∧
      requestStep (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 (n r) (u r) = h r j ∧
      mosaicCaller (x.primary.finite j z.1) (n r) = finiteCaller (x.primary.finite j z.1) (q r).1 ∧ h r j ≤ (requestTrace (x.primary.finite j z.1) (q r).1).length

theorem table_exists (R : Ready x c z) {l : ℕ → Spot} (L : Located x c b z l) : ∃ q i n t u f h, Table x c b z q i n t u f h ∧
    (∀ r, IsSpan (surfaceInput x z.1) (q r)) ∧ ⋃ k ∈ {k | kindAt c b k = some 1}, kidsIn (surfaceInput x z.1) (l k) = ⋃ r, kidsIn (surfaceInput x z.1) (q r) := by
  have hx : ∃ y P m, c.Realized y P m := by
    obtain ⟨j, hj⟩ := R.real.exists
    exact ⟨_, _, _, hj⟩
  choose k i n t u h1 h2 h3 using fun r : Fin (compiledLayout c b).sweeps.length => row_sweep (b := b) hx (List.getElem_mem r.isLt)
  choose f h h4 h5 h6 using fun r => sweep_data R L (h1 r) (h2 r)
  refine ⟨fun r => l (k r), i, n, t, u, f, h, ⟨h2, h3, fun r r' e => ?_, h4, h5, eventually_all.2 h6⟩, fun r => (L.sweep _ (kind_sweep (h1 r) (h2 r))).1, ?_⟩
  · have hd : (compiledLayout c b).sweeps.Nodup := by simp only [compiledLayout]; exact List.nodup_dedup _
    exact Fin.ext ((hd.getElem_inj_iff).1 ((h3 r).trans ((congrArg _ e).trans (h3 r').symm)))
  · refine Set.Subset.antisymm (iUnion₂_subset fun k' hk' => ?_) (iUnion_subset fun r => ?_)
    · obtain ⟨i', r', g1, g2, g3⟩ := P1996.request_of hk'
      obtain ⟨n', t', u', rfl⟩ : ∃ n' t' u', r' = .sweep n' t' u' := by
        cases r' <;> first | exact ⟨_, _, _, rfl⟩ | simp [requestKind] at g3
      obtain ⟨r, hr, e⟩ := List.getElem_of_mem (sweep_row hx g1 g2)
      have e' : i ⟨r, hr⟩ = i' := P878.rank_injective MosaicRequest.isSweep (h2 ⟨r, hr⟩) g2 rfl rfl ((h3 ⟨r, hr⟩).symm.trans e)
      have := same_spot R L g1 (by rw [← e']; exact h1 ⟨r, hr⟩) g2
      rw [this]
      exact subset_iUnion (fun r => kidsIn (surfaceInput x z.1) (l (k r))) ⟨r, hr⟩
    · exact subset_iUnion₂ (s := fun k' (_ : k' ∈ {k | kindAt c b k = some 1}) => kidsIn (surfaceInput x z.1) (l k')) (k r) (kind_sweep (h1 r) (h2 r))

variable {q : Fin (compiledLayout c b).sweeps.length → Spot} {i : Fin (compiledLayout c b).sweeps.length → ℕ} {n : Fin (compiledLayout c b).sweeps.length → S12.Address}
  {t u : Fin (compiledLayout c b).sweeps.length → MosaicTime} {f h : Fin (compiledLayout c b).sweeps.length → ℕ → ℕ} {K : S12.Address → ℕ → ℕ → ℕ} {σ : S12.Address → ℕ → ℝ≥0}

/-- **The windows of two sweeps share no child.** -/
theorem windows_apart (R : Ready x c z) (T : Steps x z.1 K σ) (Q : Table x c b z q i n t u f h) {r r' : Fin (compiledLayout c b).sweeps.length} {m : ℕ} (ha : (q r).1 = (q r').1)
    (h1 : (q r).2.1 < σ (q r).1 m) (h2 : σ (q r).1 m < (q r).2.2) (h3 : (q r').2.1 < σ (q r').1 m) (h4 : σ (q r').1 m < (q r').2.2) : r = r' := by
  obtain ⟨B, hB, hs⟩ := seen_ev R.fit R.good T (q r).1 (half_pos (T.pos (q r).1 m))
  obtain ⟨j, ⟨C, H⟩, hj, ev, w1, w2, w3, w4⟩ := (hs.and (R.real.and (Q.ev.and ((right_ev R.fit T (Q.first r) m).and ((left_ev R.fit T (Q.last r) m).and
    ((right_ev R.fit T (Q.first r') m).and (left_ev R.fit T (Q.last r') m))))))).exists
  obtain ⟨e, e1, -, e2, -⟩ := H.kid m (hB m (half_lt_self (T.pos _ _)))
  have e1 : (requestTrace (x.primary.finite j z.1) (q r).1)[K (q r).1 m j]? = some e := by
    simp only [requestTrace, H.call]; exact e1
  have e1' : (requestTrace (x.primary.finite j z.1) (q r').1)[K (q r').1 m j]? = some e := by rw [← ha]; exact e1
  obtain ⟨-, a1, a2, a3, -⟩ := ev r
  obtain ⟨-, b1, b2, b3, -⟩ := ev r'
  exact Q.inj (one_sweep hj (Q.req r) (Q.req r') (List.mem_of_getElem? (mem_window (i := i r) (by rw [a1]; exact w1.2 h1) (by rw [a2]; exact w2.2 h2) a3 e1))
    (List.mem_of_getElem? (mem_window (i := i r') (by rw [b1]; exact w3.2 h3) (by rw [b2]; exact w4.2 h4) b3 e1')) e2)

end CriticalFK.P2079

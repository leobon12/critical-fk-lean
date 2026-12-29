import CriticalFK.P1997Terminal
import CriticalFK.P1772Sweep
import CriticalFK.P2025Easy

/-! P1997: the entries of sweeps are the children of the sweeps, in the order of their perimeters (`SweptAt`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1997
open I01 S08 P1153 P1159 P594 P560 P966 P1693 P1772

section window
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {m : MosaicMarks} {C : ChartCut c}

/-- `P1772.sweep_window` with the caller and the times of the two ends. -/
theorem window_at (g : P1819.Track c P x t m) (h : Run c P x (fun _ => m) t C) {i n y z}
    (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep n y z)) :
    ∃ a v, ∃ s u : ℝ≥0, t a = .inr v ∧ s < u ∧ (u : ℝ≥0∞) ≤ life v ∧
      C.1.2.1 (sweepRank (mosaicRequests c.key.requests) i) = ((u - s : ℝ≥0) : ℝ) ∧
      C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i) = cutPath (path v) s u ∧
      (∀ᶠ j in atTop, mosaicCaller (x j) n = finiteCaller (x j) a) ∧
      Tendsto (fun j => (requestStep (x j) (P j) (mosaicRequests c.key.requests) m n y : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (s : ℝ)) ∧
      Tendsto (fun j => (requestStep (x j) (P j) (mosaicRequests c.key.requests) m n z : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (u : ℝ)) := by
  set H : ∀ j, Placement (x j) := fun j => (h.place j).some
  have F := g.fit H
  have hc : Adm (seqData P x t H) () m c.key.requests := .of_forall fun j => (h.real j).1
  obtain ⟨a, v, s, u, hv, hf, hs, ht⟩ := P1819.sweep_cuts F hc hr
  have g0 := F.base
  have hv : t a = .inr v := hv
  set f := fun j => requestStep (x j) (P j) (mosaicRequests c.key.requests) m n y with hfd
  set k := fun j => requestStep (x j) (P j) (mosaicRequests c.key.requests) m n z with hkd
  have hV : ∀ᶠ j in atTop, f j < k j ∧
      ((((mosaicTrace (x j) n).drop (f j)).take (k j - f j)).length = k j - f j) := hc.mono fun j hj => by
    have := hj.2.1 _ (P1311.piece_mem hr)
    exact ⟨this.2.2.2.2.2.1, this.2.2.2.2.2.2⟩
  have c1 : Tendsto (fun j => (finiteScales c (x j) (P j) m).2.1 (sweepRank (mosaicRequests c.key.requests) i)) atTop
      (𝓝 (C.1.2.1 (sweepRank (mosaicRequests c.key.requests) i))) := tendsto_pi_nhds.1 h.cut.fst_nhds.snd_nhds.fst_nhds _
  have c2 := word_tendsto h (sweepRank (mosaicRequests c.key.requests) i)
  have hT := P1153.T_atTop (p := seqData P x t H) g0.scale
  -- the duration
  have e1 : C.1.2.1 (sweepRank (mosaicRequests c.key.requests) i) = (u : ℝ) - s := by
    refine tendsto_nhds_unique c1 (((ht.tendsto g0 hv).sub (hs.tendsto g0 hv)).congr' ?_)
    filter_upwards [hV] with j ⟨h4, _⟩
    rw [elapsed_eq (m := fun _ => m) hr j, Nat.cast_sub h4.le, sub_div]
    rfl
  have hsu : s < u := by
    obtain ⟨δ, hδ, hl⟩ := h.long
    have h1 : δ ≤ (u : ℝ) - s := by
      rw [← e1]
      exact ge_of_tendsto c1 (hl.mono fun j hj => hj.1 _ (sweepRank_lt hr rfl))
    rw [← NNReal.coe_lt_coe]; linarith
  have hlen : Tendsto (fun j => ((requestTrace (x j) a).length : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (life v).toReal) :=
    (node_parts (p := seqData P x t H) (ω := ()) g0.scale hv (g0.node a) (g0.life a v hv)).2.1
  have hle : (u : ℝ) ≤ (life v).toReal := by
    refine le_of_tendsto_of_tendsto (ht.tendsto g0 hv) hlen ?_
    filter_upwards [hf, hT.eventually_gt_atTop 0] with j h1 h2
    have h1 : mosaicCaller (x j) n = finiteCaller (x j) a := h1
    have h3 : k j ≤ (requestTrace (x j) a).length := by
      rw [← P1374.trace_same h1]
      exact state_le (valid_at h.real hr j).2.2.1
    exact div_le_div_of_nonneg_right (by exact_mod_cast h3) h2.le
  refine ⟨a, v, s, u, hv, hsu, ?_, ?_, ?_, hf, hs.tendsto g0 hv, ht.tendsto g0 hv⟩
  · rw [← ENNReal.ofReal_toReal (g0.life a v hv), ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hle
  · rw [e1, NNReal.coe_sub hsu.le]
  -- the path
  · refine tendsto_nhds_unique c2 (window_limit g0 hv hs ht (hV.mono fun j hj => hj.1.le) ?_)
    filter_upwards [hV, hf, g0.scale.eventually_gt_atTop 1] with j ⟨h4, h5⟩ h6 hP d hd r
    have hd : finiteCaller (x j) a = some d := hd
    have h6 : mosaicCaller (x j) n = finiteCaller (x j) a := h6
    have e1 : mosaicTrace (x j) n = callerTrace (x j).2.1 d := by
      rw [P1374.trace_same h6]; unfold requestTrace; rw [hd]; rfl
    have h7 : k j ≤ (callerTrace (x j).2.1 d).length := by
      rw [List.length_take, List.length_drop, e1] at h5
      omega
    have hw : actualSweep (x j) (P j) c.key.requests m (sweepRank (mosaicRequests c.key.requests) i) =
        (((mosaicTrace (x j) n).drop (f j)).take (k j - f j)).map eventDecoration := by
      rw [word_some (sweep_piece hr rfl)]; rfl
    change stepWordPath (P j) ((actualSweep (x j) (P j) c.key.requests m (sweepRank (mosaicRequests c.key.requests) i)).map Prod.fst) r = _
    refine Eq.trans ?_ (word_cut _ d hP h4.le h7 r)
    rw [hw, e1, List.map_map]
    rfl

end window

section
open P2036 (nd)
open P598 (nodeAt kid BornAt)
open P1996 (Spot kidsIn HasRank kindAt)

/-- A sweep of the group of a block belongs to its layout. -/
theorem row_of_group {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m) {b : Fin c.blocks} {i : ℕ} (hi : i ∈ c.groups.getD b.val [])
    {q : MosaicRequest} (hq : (mosaicRequests c.key.requests)[i]? = some q) (hs : q.isSweep = true) : sweepRank (mosaicRequests c.key.requests) i ∈ (compiledLayout c b).sweeps := by
  refine P2025.layout_of_left ?_
  have hs' := P552.realized_rows c x P m hx
  have hb : b.val < c.groups.length := by
    have hb := b.isLt
    change b.val < c.rows.length at hb
    simpa only [hs', List.length_map] using hb
  have he : c.rows[b] = ((c.groups[b.val]).flatMap (pieceRows c.key.requests) ++
        transportRows x P c.key.requests m (c.groups[b.val])).dedup := by
    simpa only [Fin.getElem_fin, List.getElem?_eq_getElem b.isLt, List.getElem?_map,
      List.getElem?_eq_getElem hb, Option.map_some, Option.some.injEq] using
      congrArg (fun rows => rows[b.val]?) hs'
  rw [he]
  refine List.mem_dedup.2 (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, by rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb] at hi, ?_⟩))
  unfold pieceRows
  rw [hq]
  simp [hs]

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks} {C : ChartCut c} {N : ℕ} {b : Fin c.blocks} {l : ℕ → Spot}

/-- The addresses which a sweep owns are the children cut off in it. -/
theorem own_kids (R : Ready x c z C N) (H : Placed x c b z l) {k i : ℕ} {n s s'} (e1 : (c.groups.getD b.val [])[k]? = some i)
    (e2 : (mosaicRequests c.key.requests)[i]? = some (.sweep n s s')) :
    Own (surfaceInput x z.1).1 (C.1.2.2 (sweepRank (mosaicRequests c.key.requests) i)) = kidsIn (surfaceInput x z.1) (l k) := by
  obtain ⟨-, h1, h2, -⟩ := H.sweep k i n s s' e1 e2
  obtain ⟨a, v, σ, τ, hv, hst, hle, -, hC, hf, t1, t2⟩ := window_at R.track R.run e2
  obtain ⟨u1, u2⟩ := h1.shift N
  obtain ⟨-, u3⟩ := h2.shift N
  have S := R.sane
  have ha : a = (l k).1 := same R.run (((hf.and u1).mono fun j hj => hj.1.symm.trans hj.2).frequently)
  have hσ : σ = (l k).2.1 := NNReal.eq (tendsto_nhds_unique t1 u2)
  have hτ : τ = (l k).2.2 := NNReal.eq (tendsto_nhds_unique t2 u3)
  have hv' : v = nd (surfaceInput x z.1) a := Sum.inr.inj (hv.symm.trans (S.facts.tree.node a))
  rw [hC, hv']
  ext d
  constructor
  · rintro ⟨⟨a', k', rfl⟩, θ, h⟩
    have h0 : G (cutPath (path (nd (surfaceInput x z.1) a)) σ τ) θ ≠ 0 := abs_pos.1 (by rw [h]; exact S.perim_pos a' k')
    obtain ⟨g1, g2, g3⟩ := cut_G h0
    rw [g3] at h h0
    obtain ⟨q, hq⟩ := S.facts.tree.jump a _ h0
    obtain ⟨κ, hκ⟩ := S.facts.born_of h0 hq
    have e := S.kid_inj (hq.trans h)
    refine ⟨q, κ, σ + θ, ?_, ha ▸ hκ, hσ ▸ g1, hτ ▸ g2⟩
    rw [← ha, P2066.kid_child, e]
  · rintro ⟨q, κ, θ, rfl, h, g1, g2⟩
    rw [← ha] at h ⊢
    rw [← hσ] at g1
    rw [← hτ] at g2
    obtain ⟨h3, h4⟩ := S.facts.jump_of h
    rw [P2066.kid_child]
    exact ⟨⟨a, q, rfl⟩, θ - σ, by rw [cut_G' g1 g2]; exact h4.symm⟩

/-- The children of the sweeps of a block. -/
theorem own_all (R : Ready x c z C N) (H : Placed x c b z l) :
    (⋃ k ∈ {k | kindAt c b k = some 1}, kidsIn (surfaceInput x z.1) (l k)) = {d | ∃ s ∈ (compiledLayout c b).sweeps, d ∈ Own (surfaceInput x z.1).1 (C.1.2.2 s)} := by
  ext d
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨k, hk, hd⟩
    obtain ⟨i, r, e1, e2, e3⟩ := P1996.request_of hk
    cases r with
    | sweep n s s' =>
      rw [← own_kids R H e1 e2] at hd
      exact ⟨_, row_of_group (R.run.real 0) (List.mem_of_getElem? e1) e2 rfl, hd⟩
    | _ => simp [I01.requestKind] at e3
  · rintro ⟨s, hs, hd⟩
    obtain ⟨i, hi, r, hr, hr', rfl⟩ := P1994.sweep_group (R.run.real 0) (P1118.layout_sweep hs)
    cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at hr'
    rename_i n s s'
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hi
    refine ⟨k, ?_, ?_⟩
    · unfold P1996.kindAt P1823.pieceRequest; rw [hk]; simp only [Option.bind_some, hr, Option.map_some, I01.requestKind]
    · rw [← own_kids R H hk hr]; exact hd

/-- The entry at a place of the sorted list has this rank. -/
theorem rank_get (R : Ready x c z C N) {κ : ℚ} (hκ : 0 < κ) {r : ℕ} {d : S12.Address} (hr : (ranks (surfaceInput x z.1).1 C.1.2.2 (compiledLayout c b).sweeps κ)[r]? = some d) :
    HasRank (surfaceInput x z.1) {d | ∃ s ∈ (compiledLayout c b).sweeps, d ∈ Own (surfaceInput x z.1).1 (C.1.2.2 s)} d r := by
  have S := R.sane
  set t := (surfaceInput x z.1).1 with ht
  set L := ranks t C.1.2.2 (compiledLayout c b).sweeps κ with hL
  have hmem : ∀ a, a ∈ L ↔ ∃ s ∈ (compiledLayout c b).sweeps, a ∈ Own t (C.1.2.2 s) ∧ (κ : ℝ) < perimOf (t a) := by
    intro a
    rw [hL, ranks, (List.mergeSort_perm _ _).mem_iff, List.mem_flatMap]
    refine exists_congr fun s => and_congr_right fun hs => ?_
    obtain ⟨⟨F, h3, h4⟩, -⟩ := large_ev R.run hκ (run_ranks R.run b s hs)
    rw [h4, Finset.mem_toList, h3]
  have hsort : L.Pairwise fun a b => perimOf (t a) ≥ perimOf (t b) := by
    have h1 := List.pairwise_mergeSort (le := fun a b => decide (perimOf (t a) ≥ perimOf (t b)))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; linarith)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) ((compiledLayout c b).sweeps.flatMap fun s => large t κ (C.1.2.2 s))
    exact h1.imp fun h => by simpa using h
  have hnd : L.Nodup := ranks_nodup R.run b hκ
  have hkid : ∀ a ∈ L, ∃ a' k, a = P873.child a' k := fun a ha => by
    obtain ⟨s, -, h1, -⟩ := (hmem a).1 ha; exact h1.1
  have hstrict : L.Pairwise fun a b => perimOf (t b) < perimOf (t a) := by
    refine (hsort.and hnd).imp_of_mem fun {a b} ha hb h => lt_of_le_of_ne h.1 fun he => h.2 ?_
    obtain ⟨a', k, rfl⟩ := hkid a ha
    obtain ⟨b', k', rfl⟩ := hkid b hb
    exact S.kid_inj he.symm
  obtain ⟨hlen, hd⟩ := List.getElem?_eq_some_iff.1 hr
  have hdL : d ∈ L := List.mem_of_getElem? hr
  obtain ⟨s, h1, h2, h3⟩ := (hmem d).1 hdL
  refine ⟨⟨s, h1, h2⟩, _, S.facts.node_at d, ?_⟩
  have get := List.pairwise_iff_getElem.1 hstrict
  have e : {π : ℝ | ∃ d' ∈ {d | ∃ s ∈ (compiledLayout c b).sweeps, d ∈ Own t (C.1.2.2 s)}, ∃ q, nodeAt (surfaceInput x z.1) d' = some q ∧ P598.perimOf q = π ∧
      P598.perimOf (nd (surfaceInput x z.1) d) < π} = (fun i : Fin r => perimOf (t (L[i.val]'(i.2.trans hlen)))) '' univ := by
    ext π
    simp only [mem_ofPred_eq, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨d', ⟨s', g1, g2⟩, q, g3, rfl, g4⟩
      rw [S.node_eq g3, S.facts.perim, S.facts.perim] at g4
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((hmem d').2 ⟨s', g1, g2, h3.trans g4⟩)
      have hir : i < r := by
        by_contra hc
        rcases (not_lt.1 hc).eq_or_lt with h | h
        · subst h; rw [hd] at g4; exact lt_irrefl _ g4
        · have := get r i hlen hi h
          rw [hd] at this
          exact absurd g4 (not_lt.2 this.le)
      exact ⟨⟨i, hir⟩, by rw [S.node_eq g3, S.facts.perim]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨s', g1, g2, -⟩ := (hmem _).1 (List.getElem_mem (i.2.trans hlen))
      refine ⟨_, ⟨s', g1, g2⟩, _, S.facts.node_at _, S.facts.perim _, ?_⟩
      rw [S.facts.perim]
      have := get i.val r (i.2.trans hlen) hlen i.2
      rwa [hd] at this
  have hinj : Function.Injective fun i : Fin r => perimOf (t (L[i.val]'(i.2.trans hlen))) := by
    intro i i' h
    rcases lt_trichotomy i.val i'.val with h' | h' | h'
    · exact absurd h (get _ _ (i.2.trans hlen) (i'.2.trans hlen) h').ne'
    · exact Fin.ext h'
    · exact absurd h (get _ _ (i'.2.trans hlen) (i.2.trans hlen) h').ne
  rw [e, hinj.injOn.encard_image, Set.encard_univ]
  simp

/-- **Entries of sweeps.** -/
theorem swept_ready (R : Ready x c z C N) (H : Placed x c b z l) {i : ℕ} (hi : (compiledLayout c b).terminals.length ≤ i) :
    Swept (surfaceInput x z.1) (⋃ k ∈ {k | kindAt c b k = some 1}, kidsIn (surfaceInput x z.1) (l k)) (i - (compiledLayout c b).terminals.length) (C.2.1 (some b) i) (C.2.2 (some b) i) := by
  have S := R.sane
  rw [own_all R H]
  by_cases hne : (compiledLayout c b).sweeps = []
  · obtain ⟨h1, h2⟩ := entry_none R.run (b := some b) (i := i) (.of_forall fun j => by rw [(block_entry (R.run.real j) b hi).1, hne]; simp)
      (.of_forall fun j => (block_entry (R.run.real j) b hi).2)
    refine .inr ⟨fun d hd => ?_, h1, fun e => by rw [h2]; rfl⟩
    obtain ⟨⟨s, hs, -⟩, -⟩ := hd
    rw [hne] at hs; cases hs
  · obtain ⟨κ, d, hκ, hd⟩ := ranks_long R.run (run_ranks R.run b) hne (i - (compiledLayout c b).terminals.length)
    have hS : Stands (surfaceInput x z.1).1 C b i d := ⟨hi, κ, hκ, hd⟩
    obtain ⟨h1, h2⟩ := entry_at R.run (hS.at_ R.run) (.of_forall fun j => (block_entry (R.run.real j) b hi).2)
    refine .inl ⟨d, _, rank_get R hκ hd, S.facts.node_at d, ?_, fun e => ?_⟩
    · rw [h1]
      unfold modeAt P598.modeOf
      rw [source_eq d S.facts, S.facts.tree.node d]
      by_cases h : P560.sourceOf (Sum.inr (nd (surfaceInput x z.1) d) : Unit ⊕ S12.PrimaryNode) = 0
      · rw [ite_eq_left h, ite_eq_right (not_not.2 h)]; rfl
      · rw [ite_eq_right h, ite_eq_left h]; rfl
    · rw [h2]; exact congrArg named (congrFun (P1587.tree_below d (surfaceInput x z.1).1) e)
end

theorem SweptAt_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : SweptAt := by
  intro κ Ω _ x T F L hb c hc
  filter_upwards [ready_ae h1 h3 hb hc] with z ⟨N, R⟩ b l H i hi using swept_ready R H hi

/-- **Names of twins** (`P1998.Gap10`). -/
theorem Gap10_of (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h02 : CriticalFK.S02.T1_1) (h08 : CriticalFK.S08.P5_9) :
    CriticalFK.P1998.Gap10 := names_from hi hT hF h02 h08 (TidyAe_of hT hF) (StoppedAt_of hT hF) (SweptAt_of hT hF)

end CriticalFK.P1997
#check (CriticalFK.P1997.Gap10_of : CriticalFK.I01.FieldInputMeasurable → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.S02.T1_1 → CriticalFK.S08.P5_9 → CriticalFK.P1998.Gap10)
#print axioms CriticalFK.P1997.Gap10_of

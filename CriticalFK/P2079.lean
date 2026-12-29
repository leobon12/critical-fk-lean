import CriticalFK.P2079Rank
import CriticalFK.P2080
import CriticalFK.P2078Steps
import CriticalFK.P1948Cert
import CriticalFK.P590Hyp
import CriticalFK.P1469

/-! P2079: **`P1996.Gap2`**, the entries of a block (`Gap2_of`). The entry of a terminal shows the remaining disk and its later children by rank; the entry number T + n shows the child of rank n of all sweeps. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2079
open S08 I01 P1153 P1374 P1160 P1823 P1866
open P2036 (nd)
open P873 (child)
open P1996 (HasRank Spot Located kindAt IsSpan refinedCell limitOf kidsIn kidsAfter ranked terminalAt EntriesAt)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks}
  {K : S12.Address → ℕ → ℕ → ℕ} {σ : S12.Address → ℕ → ℝ≥0}

theorem option_self {α : Type*} (o : Option α) : (o.bind fun a => some a) = o := by cases o <;> rfl

theorem upper_eq {A B : ℕ → Set ST1.Sphere} (h : ∀ᶠ j in atTop, A j = B j) : spatialUpperLimit A = spatialUpperLimit B :=
  (P2078.upper_mono (h.mono fun _ h => h.le)).antisymm (P2078.upper_mono (h.mono fun _ h => h.ge))

/-- An entry (or a child of an entry) which is from some size on the caller at d shows the limit cells at and below d. -/
theorem entry_limit (S : P1860.Fit x z.1) {i : ℕ} {q : List ℕ} {d : S12.Address}
    (h : ∀ᶠ j in atTop, ((blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 i).bind fun D => descendCaller (x.primary.finite j z.1).2.1 D q) = finiteCaller (x.primary.finite j z.1) d) (e : List ℕ) :
    limitOf MosaicPiece.part x c b z (.inl (i,q ++ e)) = P598.core .marks (surfaceInput x z.1) (P598.below' d e) := by
  rw [P2078.core_chart, ← P2078.cell_limit S]
  have e1 : (fun j => finitePrimaryCell x.primary z.1 j (P598.below' d e)) =
      fun j => x.primary.placement z.1 j '' (((finiteCaller (x.primary.finite j z.1) (P598.below' d e)).map (·.disk.cell)).getD ∅) := by
    funext j
    unfold finitePrimaryCell
    cases finiteCaller (x.primary.finite j z.1) (P598.below' d e) with
    | none => simp
    | some C => rfl
  rw [e1]
  refine Eq.trans ?_ (P591.gaugePlacement_image .marks x z.1 _)
  refine upper_eq ?_
  filter_upwards [h, call_ev S.sam.fine.base ((P2066.facts_of S).tree.node d)] with j h1 ⟨C, hC⟩
  refine congrArg _ ?_
  show (((blockEntry c b _ _ _ i).bind fun D => descendCaller _ D (q ++ e)).map (·.disk.cell)).getD ∅ = _
  have e2 : ((blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 i).bind fun D => descendCaller (x.primary.finite j z.1).2.1 D (q ++ e)) =
      finiteCaller (x.primary.finite j z.1) (P598.below' d e) := by
    rw [P1948.caller_below hC e]
    have := congrArg (fun o => o.bind fun D => descendCaller (x.primary.finite j z.1).2.1 D e) (h1.trans hC)
    simp only [Option.bind_assoc, Option.bind_some] at this
    rw [← this]
    simp only [P910.descend_append]
  rw [e2]

/-- The group place of a terminal of the layout. -/
theorem terminal_place (hx : ∃ y P m, c.Realized y P m) {i k : ℕ} (h : terminalAt c b i = some k) :
    ∃ r n t, (compiledLayout c b).terminals[i]? = some r ∧ (c.groups.getD b.val [])[k]? = some r ∧ (mosaicRequests c.key.requests)[r]? = some (.terminal n t) := by
  obtain ⟨y, P, m, hx⟩ := hx
  obtain ⟨r, h1, h2⟩ := Option.map_eq_some_iff.1 h
  have h3 := P1118.layout_terminal (List.mem_of_getElem? h1)
  have h4 := (P1118.terminal_group hx h3).2
  have h5 := P1996.grouped_of hx b r h3
  have h6 : ∃ n t, (mosaicRequests c.key.requests)[r]? = some (.terminal n t) := by
    unfold retainedTerminal at h4
    split at h4
    · exact ⟨_, _, by assumption⟩
    · cases h4
  obtain ⟨n, t, h6⟩ := h6
  exact ⟨r, n, t, h1, by rw [← h2]; exact List.getElem?_idxOf h5, h6⟩

/-- Finitely many children of one caller are above a level. -/
theorem level_finite (S : P1860.Fit x z.1) (g : P1311.Good x.primary z.1) (T : Steps x z.1 K σ) (a : S12.Address) {δ : ℝ} (hδ : 0 < δ) : {d | ∃ m, d = child a m ∧ δ ≤ per x z.1 d}.Finite := by
  obtain ⟨B, hB, -⟩ := seen_ev S g T a (half_pos hδ)
  refine ((Set.finite_Iic B).image (child a)).subset ?_
  rintro d ⟨m, rfl, h⟩
  exact ⟨m, hB m (by linarith), rfl⟩

theorem window_infinite (S : P1860.Fit x z.1) (T : Steps x z.1 K σ) (a : S12.Address) {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ≥0∞) ≤ P598.lifeOf (nd (surfaceInput x z.1) a)) :
    {d | ∃ m, d = child a m ∧ s < σ a m ∧ σ a m < t}.Infinite := by
  have hv := (P2066.facts_of S).tree.node a
  have hfin := S.sam.fine.base.life a _ hv
  refine ((births_infinite S T a hst ?_).image (f := child a) fun m _ m' _ e => P1696.child_inj e).mono ?_
  · rw [← ENNReal.coe_toReal]; exact ENNReal.toReal_mono hfin ht
  · rintro d ⟨m, h, rfl⟩
    exact ⟨m, rfl, h⟩

theorem entries_terminal (R : Ready x c z) {l : ℕ → Spot} (L : Located x c b z l) {i k : ℕ} (h : terminalAt c b i = some k) :
    kindAt c b k = some 6 ∧ limitOf MosaicPiece.part x c b z (.inl (i,[])) = P598.rest .marks (surfaceInput x z.1) (l k).1 (l k).2.1 ∧
    ∀ n e, limitOf MosaicPiece.part x c b z (.inl (i,n :: e)) = ranked (surfaceInput x z.1) (kidsAfter (surfaceInput x z.1) (l k)) n e := by
  have S := R.fit
  obtain ⟨r, n₀, t₀, h1, h2, h3⟩ := terminal_place (by obtain ⟨j, hj⟩ := R.real.exists; exact ⟨_, _, _, hj⟩) h
  have hk : kindAt c b k = some 6 := by
    unfold kindAt pieceRequest; rw [h2]; simp only [Option.bind_some, h3, Option.map_some]; rfl
  obtain ⟨f, hf, ev⟩ := terminal_entry R L h2 h3 h1
  have hv := (P2066.facts_of S).tree.node (l k).1
  have hlife : ((l k).2.1 : ℝ≥0∞) < P598.lifeOf (nd (surfaceInput x z.1) (l k).1) := by
    obtain ⟨p, q1, q2⟩ := (L.terminal k hk).1
    cases (node_some S _).symm.trans q1
    exact q2
  have hfin : P598.lifeOf (nd (surfaceInput x z.1) (l k).1) ≠ ⊤ := S.sam.fine.base.life _ _ hv
  refine ⟨hk, (P2078.limits_of S _ (l k).1 (l k).2.1 0).2 ⟨_, f, (l k).2.1, hv, rfl, ?_, hf, ?_⟩, fun n e => ?_⟩
  · rw [← ENNReal.coe_toReal]; exact (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hfin).2 hlife
  · filter_upwards [ev] with j ⟨D, C, y, q1, q2, q3, q4, q5⟩
    refine ⟨y, q3, ?_⟩
    show (((blockEntry c b _ _ _ i).bind fun D => descendCaller _ D []).map (·.disk.cell)).getD ∅ = _
    rw [q1]; exact q4
  · obtain ⟨K, σ, T⟩ := steps_exist S
    have hD := after_eq S T (l k)
    obtain ⟨d, hd, hr⟩ := exists_rank S (D := kidsAfter (surfaceInput x z.1) (l k)) (fun A hA B _ e => by
        rw [hD] at hA
        obtain ⟨m, rfl, -⟩ := hA
        exact child_alone S e)
      (by
        have h4 : (l k).2.1 < (P598.lifeOf (nd (surfaceInput x z.1) (l k).1)).toNNReal := ENNReal.coe_lt_coe.1 (by rwa [ENNReal.coe_toNNReal hfin])
        refine (window_infinite S T (l k).1 h4 (ENNReal.coe_toNNReal hfin).le).mono ?_
        rintro d ⟨m, h5, h6, -⟩
        rw [hD]; exact ⟨m, h5, h6⟩)
      (fun A hA => by
        rw [hD] at hA ⊢
        obtain ⟨m, rfl, -⟩ := hA
        refine (level_finite S R.good T (l k).1 (T.pos (l k).1 m)).subset ?_
        rintro B ⟨⟨m', h5, -⟩, h6⟩
        exact ⟨m', h5, h6⟩) n
    rw [hr e]
    refine entry_limit S (q := [n]) (d := d) ?_ e
    rw [hD] at hd
    filter_upwards [ev, route_rank S R.good T hf hd] with j ⟨D, C, y, q1, q2, q3, q4, q5⟩ q6
    rw [q1, ← q6 C q2, ← q5]
    show ((callerChildren _ D)[n]?).bind (fun d => some d) = _
    exact option_self _

theorem entries_swept (R : Ready x c z) {l : ℕ → Spot} (L : Located x c b z l) (n : ℕ) (e : List ℕ) :
    limitOf MosaicPiece.part x c b z (.inl ((compiledLayout c b).terminals.length + n,e)) = ranked (surfaceInput x z.1) (⋃ k ∈ {k | kindAt c b k = some 1}, kidsIn (surfaceInput x z.1) (l k)) n e := by
  have S := R.fit
  obtain ⟨K, σ, T⟩ := steps_exist S
  obtain ⟨q, i, n₀, t, u, f, h, Q, hs, hD⟩ := table_exists R L
  rw [hD]
  rcases Nat.eq_zero_or_pos (compiledLayout c b).sweeps.length with h0 | h0
  · have hem : IsEmpty (Fin (compiledLayout c b).sweeps.length) := by rw [h0]; infer_instance
    have h1 : ranked (surfaceInput x z.1) (⋃ r, kidsIn (surfaceInput x z.1) (q r)) n e = ∅ := by
      rw [iUnion_of_empty]
      ext w
      simp only [ranked, mem_iUnion, mem_ofPred_eq, exists_prop, mem_empty_iff_false, iff_false]
      rintro ⟨d, hd, -⟩
      exact hd.1
    have h2 : ∀ j, blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 ((compiledLayout c b).terminals.length + n) = none := fun j => by
      have h3 : sweepList (actualBlockAtom c b (x.primary.finite j z.1) (x.primary.scale j) z.2) = [] :=
        List.eq_nil_iff_forall_not_mem.2 fun d hd => by obtain ⟨r, -⟩ := mem_disks.1 hd; exact hem.false r
      have h4 : (blockDisks (actualBlockAtom c b (x.primary.finite j z.1) (x.primary.scale j) z.2)).length = (compiledLayout c b).terminals.length := by
        show (List.ofFn _ ++ (sweepList _).mergeSort _).length = _
        rw [h3]; simp
      unfold blockEntry
      rw [ite_eq_left (by rw [h4]; omega)]
    rw [h1]
    have h3 : (fun j => gaugePlacement .marks x z.1 j '' refinedCell MosaicPiece.part c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inl ((compiledLayout c b).terminals.length + n,e))) = fun _ => ∅ := by
      funext j
      show _ '' ((((blockEntry c b _ _ _ _).bind fun D => descendCaller _ D e).map (·.disk.cell)).getD ∅) = ∅
      rw [h2 j]; exact image_empty _
    unfold limitOf
    rw [h3]
    simp only [spatialUpperLimit, iUnion_empty, closure_empty]
    exact iInter_const _
  · have hsub : ∀ A, A ∈ (⋃ r, kidsIn (surfaceInput x z.1) (q r)) ↔ ∃ r m, A = child (q r).1 m ∧ (q r).2.1 < σ (q r).1 m ∧ σ (q r).1 m < (q r).2.2 := fun A => by
      simp only [mem_iUnion, in_eq S T, mem_ofPred_eq]
    obtain ⟨d, hd, hr⟩ := exists_rank S (D := ⋃ r, kidsIn (surfaceInput x z.1) (q r)) (fun A hA B _ e => by
        obtain ⟨r, m, rfl, -⟩ := (hsub A).1 hA
        exact child_alone S e)
      (by
        obtain ⟨p, q1, q2, q3⟩ := hs ⟨0, h0⟩
        cases (node_some S _).symm.trans q1
        refine (window_infinite S T _ q2 q3.le).mono ?_
        rintro d ⟨m, h5⟩
        exact (hsub d).2 ⟨_, m, h5⟩)
      (fun A hA => by
        obtain ⟨r₀, m₀, rfl, -⟩ := (hsub A).1 hA
        refine (Set.finite_iUnion fun r => level_finite S R.good T (q r).1 (T.pos (q r₀).1 m₀)).subset ?_
        rintro B ⟨h5, h6⟩
        obtain ⟨r, m, h7, -⟩ := (hsub B).1 h5
        exact mem_iUnion.2 ⟨r, m, h7, h6⟩) n
    rw [hr e]
    refine entry_limit S (q := []) (d := d) ?_ e
    filter_upwards [sweep_rank R T Q hd] with j hj
    rw [hj]
    exact option_self _

theorem entries (R : Ready x c z) {l : ℕ → Spot} (L : Located x c b z l) : EntriesAt x c b z l where
  root _ _ h := ⟨(entries_terminal R L h).1, (entries_terminal R L h).2.1⟩
  below _ _ h := (entries_terminal R L h).2.2
  swept i hi e := by
    have := entries_swept R L (i - (compiledLayout c b).terminals.length) e
    rwa [Nat.add_sub_cancel' hi] at this

/-- Almost every sample of a chart is ready. -/
theorem ready_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) {κ : SurfaceKind} (hx : IsSurface κ x) (c : FiniteChartCode) :
    ∀ᵐ z ∂allChartMeasure x.primary c, Ready x c z := by
  have hp := P599.marked_of_surface κ x hx
  have := P599.Cut.markLaw_sfinite
  have up : ∀ {q : Ω → Prop}, (∀ᵐ ω ∂x.primary.law, q ω) → ∀ᵐ z ∂allChartMeasure x.primary c, q z.1 := fun h => ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)
  have hn := (P590.hyp_of h1 h3 (P1469.extraction_of hp).1 (P1469.extraction_of hp).2).nice
  filter_upwards [up (P2078.fit h1 h3 hx), up (P2080.Gap3_of h1 h3 hC h9 κ Ω x hx), ae_restrict_of_ae hn, ae_restrict_of_ae (clean_ae h1 h3 (P1844.Gap3_of h1 h3) hp), P1867.real_ae h1 h3 hp c] with z a1 a2 a3 a4 a5
  exact ⟨a1, a3.2.good, a3.2.bit, a4.2, a5, a2⟩

/-- **`P1996.Gap2`.** -/
theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1996.Gap2 := by
  intro κ Ω _ x hx c
  filter_upwards [ready_ae h1 h3 hC h9 hx c] with z R b l L using entries R L

end CriticalFK.P2079
#print axioms CriticalFK.P2079.Gap2_of

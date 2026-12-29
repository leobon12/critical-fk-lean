import CriticalFK.P2198Nest
import CriticalFK.P2024Plan

/-! P2198: **`P2024.Gap7`**, who owns an entry (`Gap7_of`). An entry which is no terminal is from some size on one child of one sweep, and its mark is the number of this sweep (`tag_ev`);
so it is owned by this sweep and lies in its place only (`own_of_sub`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2198
open S08 S48 I01 P1153 P1374 P1160 P1823 P1866 P2079
open P2036 (nd)
open P873 (child)
open P2024 (SweepAt SweepShare)
open P1624 (sweepOwn)
open P1996 (HasRank Spot Located kindAt IsSpan refinedCell limitOf kidsIn span cutTime)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks}

/-- The table of `P2079.table_exists`, with the spots of all places of a sweep. -/
theorem table_spots (R : Ready x c z) {l : ℕ → Spot} (L : Located x c b z l) : ∃ q i n t u f h, Table x c b z q i n t u f h ∧
    (∀ r, IsSpan (surfaceInput x z.1) (q r)) ∧ ∀ (r : Fin (compiledLayout c b).sweeps.length) p, SweepAt c b r.val p → kindAt c b p = some 1 ∧ l p = q r := by
  have hx : ∃ y P m, c.Realized y P m := by
    obtain ⟨j, hj⟩ := R.real.exists
    exact ⟨_, _, _, hj⟩
  choose k i n t u h1 h2 h3 using fun r : Fin (compiledLayout c b).sweeps.length => row_sweep (b := b) hx (List.getElem_mem r.isLt)
  choose f h h4 h5 h6 using fun r => sweep_data R L (h1 r) (h2 r)
  refine ⟨fun r => l (k r), i, n, t, u, f, h, ⟨h2, h3, fun r r' e => ?_, h4, h5, eventually_all.2 h6⟩, fun r => (L.sweep _ (kind_sweep (h1 r) (h2 r))).1, ?_⟩
  · have hd : (compiledLayout c b).sweeps.Nodup := by simp only [compiledLayout]; exact List.nodup_dedup _
    exact Fin.ext ((hd.getElem_inj_iff).1 ((h3 r).trans ((congrArg _ e).trans (h3 r').symm)))
  · rintro r p ⟨i', n', t', u', g1, g2, g3⟩
    have e : (compiledLayout c b).sweeps[r.val] = sweepRank (mosaicRequests c.key.requests) i' := (List.getElem?_eq_some_iff.1 g3).2
    have e' : i r = i' := P878.rank_injective MosaicRequest.isSweep (h2 r) g2 rfl rfl ((h3 r).symm.trans e)
    exact ⟨kind_sweep g1 g2, same_spot R L g1 (by rw [← e']; exact h1 r) g2⟩

/-- The place of a sweep. -/
theorem sweep_place (R : Ready x c z) {l : ℕ → Spot} (L : Located x c b z l) {p : ℕ} (h : kindAt c b p = some 1) :
    limitOf MosaicPiece.part x c b z (.inr (p,0,1)) = span (surfaceInput x z.1) (l p).1 (l p).2.1 (l p).2.2 := by
  obtain ⟨u1, u2⟩ := L.sweep p h
  have hst : (l p).2.1 < (l p).2.2 := by obtain ⟨_, _, h, _⟩ := u1; exact h
  have e0 : cutTime (l p).2.1 (l p).2.2 0 = (l p).2.1 := by simp [cutTime]
  have e1 : cutTime (l p).2.1 (l p).2.2 (min 1 1) = (l p).2.2 := by simp [cutTime, add_tsub_cancel_of_le hst.le]
  have u2 := u2 0 1 (by norm_num)
  rw [e0, e1] at u2
  exact (P2078.limits_of R.fit _ _ _ _).1 u2

variable {q : Fin (compiledLayout c b).sweeps.length → Spot} {i : Fin (compiledLayout c b).sweeps.length → ℕ} {n : Fin (compiledLayout c b).sweeps.length → S12.Address}
  {t u : Fin (compiledLayout c b).sweeps.length → MosaicTime} {f h : Fin (compiledLayout c b).sweeps.length → ℕ → ℕ} {K : S12.Address → ℕ → ℕ → ℕ} {σ : S12.Address → ℕ → ℝ≥0}

/-- The mark of an entry of a sweep at one size. -/
theorem tag_at {y : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized y P m) (Q : Table x c b z q i n t u f h) {N : ℕ} {r : Fin (compiledLayout c b).sweeps.length} {C e}
    (h1 : blockEntry c b y P m ((compiledLayout c b).terminals.length + N) = some (detachedCaller y.2.1 C e)) (h2 : 0 < e.child.filling.1)
    (h3 : e ∈ (readMosaicPiece y P (mosaicRequests c.key.requests) m (i r) (.sweep (n r) (t r) (u r))).events) :
    (blockDiskAt (actualBlockAtom c b y P m) ((compiledLayout c b).terminals.length + N)).2.1 = true ∧
      (blockDiskAt (actualBlockAtom c b y P m) ((compiledLayout c b).terminals.length + N)).2.2.1 = r.val := by
  have hlen : (compiledLayout c b).terminals.length + N < (blockDisks (actualBlockAtom c b y P m)).length := by
    by_contra hn
    unfold blockEntry at h1
    rw [ite_eq_left (not_lt.1 hn)] at h1
    cases h1
  obtain ⟨X, hX⟩ : ∃ X, (blockDisks (actualBlockAtom c b y P m))[(compiledLayout c b).terminals.length + N]? = some X := ⟨_, List.getElem?_eq_getElem hlen⟩
  have hX' : ((sweepList (actualBlockAtom c b y P m)).mergeSort fun x y => decide (x.1.1 ≥ y.1.1))[N]? = some X := by
    rw [← hX]
    unfold blockDisks
    rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn, Nat.add_sub_cancel_left]
    rfl
  obtain ⟨r', k, rfl⟩ := mem_disks.1 (List.mem_mergeSort.1 (List.mem_of_getElem? hX'))
  have e1 : blockDiskAt (actualBlockAtom c b y P m) ((compiledLayout c b).terminals.length + N) = (((actualBlockAtom c b y P m).1.1.1.2 r' k).2.2, (true, r'.val, k.val)) := by unfold blockDiskAt; rw [hX]; rfl
  rw [e1]
  refine ⟨rfl, ?_⟩
  have h4 := block_sweep hX' (List.getElem?_eq_getElem r'.isLt) ((congrArg _ (Q.pos r')).trans (P1159.sweep_piece (Q.req r') rfl))
  have h5 := h4.symm.trans h1
  unfold sweepEntry at h5
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h5
  obtain ⟨C', -, e', g1, g2⟩ := h5
  have g3 : e'.child = e.child := by
    have := congrArg FanCaller.disk (Option.some.inj g2)
    rwa [P505.detachedCaller_disk, P505.detachedCaller_disk] at this
  exact congrArg Fin.val (Q.inj (nested_sweep hx (Q.req r') (Q.req r) (List.mem_of_getElem? g1) h3 (by rw [g3]) h2))

/-- **An entry which is no terminal**: a child m of one sweep r, which owns it; its place is the cell of the child. -/
theorem entry_owner (R : Ready x c z) (T : Steps x z.1 K σ) (Q : Table x c b z q i n t u f h) (hs : ∀ r, IsSpan (surfaceInput x z.1) (q r))
    (r₁ : Fin (compiledLayout c b).sweeps.length) (N : ℕ) : ∃ r m, In q σ r m ∧
      limitOf MosaicPiece.part x c b z (.inl ((compiledLayout c b).terminals.length + N,[])) = P598.core .marks (surfaceInput x z.1) (child (q r).1 m) ∧
      ∀ k, (compiledLayout c b).terminals.length + N ∈ sweepOwn x c b z k ↔ r.val = k := by
  have S := R.fit
  have hsub : ∀ A, A ∈ (⋃ r, kidsIn (surfaceInput x z.1) (q r)) ↔ ∃ r m, A = child (q r).1 m ∧ (q r).2.1 < σ (q r).1 m ∧ σ (q r).1 m < (q r).2.2 := fun A => by
    simp only [mem_iUnion, in_eq S T, mem_ofPred_eq]
  obtain ⟨d, hd, -⟩ := exists_rank S (D := ⋃ r, kidsIn (surfaceInput x z.1) (q r)) (fun A hA B _ e => by
      obtain ⟨r, m, rfl, -⟩ := (hsub A).1 hA
      exact child_alone S e)
    (by
      obtain ⟨p, q1, q2, q3⟩ := hs r₁
      cases (node_some S _).symm.trans q1
      refine (window_infinite S T _ q2 q3.le).mono ?_
      rintro d ⟨m, h5⟩
      exact (hsub d).2 ⟨_, m, h5⟩)
    (fun A hA => by
      obtain ⟨r₀, m₀, rfl, -⟩ := (hsub A).1 hA
      refine (Set.finite_iUnion fun r => level_finite S R.good T (q r).1 (T.pos (q r₀).1 m₀)).subset ?_
      rintro B ⟨h5, h6⟩
      obtain ⟨r, m, h7, -⟩ := (hsub B).1 h5
      exact mem_iUnion.2 ⟨r, m, h7, h6⟩) N
  have ev := sweep_rank R T Q hd
  obtain ⟨r, m, rfl, hm⟩ := (hsub d).1 hd.1
  refine ⟨r, m, hm, ?_, fun k => ?_⟩
  · refine (entry_limit S (q := []) (d := child (q r).1 m) ?_ []).trans (by rw [P1587.below_nil])
    filter_upwards [ev] with j hj
    rw [hj]
    exact option_self _
  · have tag : ∀ᶠ j in atTop, (blockDiskAt (actualBlockAtom c b (x.primary.finite j z.1) (x.primary.scale j) z.2) ((compiledLayout c b).terminals.length + N)).2.1 = true ∧
        (blockDiskAt (actualBlockAtom c b (x.primary.finite j z.1) (x.primary.scale j) z.2) ((compiledLayout c b).terminals.length + N)).2.2.1 = r.val := by
      filter_upwards [ev, event_ev R T Q hm, R.real] with j h1 ⟨C, e, h2, h3, h4⟩ hx
      exact tag_at hx Q (h1.trans h2) h3 h4
    constructor
    · intro hk
      obtain ⟨j, h1, h2⟩ := (tag.and hk).exists
      exact h1.2.symm.trans h2.2
    · rintro rfl
      exact tag

/-- A terminal is owned by no sweep. -/
theorem terminal_free {i k : ℕ} (h : i < (compiledLayout c b).terminals.length) : i ∉ sweepOwn x c b z k := by
  intro hk
  obtain ⟨j, h1, -⟩ := Eventually.exists hk
  have h2 : blockDiskAt (actualBlockAtom c b (x.primary.finite j z.1) (x.primary.scale j) z.2) i = ((actualBlockAtom c b (x.primary.finite j z.1) (x.primary.scale j) z.2).2 ⟨i, h⟩, (false, i, 0)) := by
    unfold blockDiskAt blockDisks
    rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact h), List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact h), List.getElem_ofFn, Option.getD_some]
  rw [h2] at h1
  cases h1

/-- A child of a sweep lies in the place of the sweep. -/
theorem in_place (R : Ready x c z) (T : Steps x z.1 K σ) {r : Fin (compiledLayout c b).sweeps.length} {m : ℕ} (hm : In q σ r m) :
    P598.core .marks (surfaceInput x z.1) (child (q r).1 m) ⊆ span (surfaceInput x z.1) (q r).1 (q r).2.1 (q r).2.2 := by
  obtain ⟨k, hk⟩ := (T.born R.fit).2 (rfl : σ (q r).1 m = _)
  rw [← P2066.kid_child]
  exact (subset_biUnion_of_mem (u := fun i => P598.core .marks (surfaceInput x z.1) (P598.kid (q r).1 i)) (show m ∈ {i | ∃ k τ, P598.BornAt (surfaceInput x z.1) (q r).1 i k τ ∧ (q r).2.1 < τ ∧ τ < (q r).2.2} from
    ⟨k, _, hk, hm⟩)).trans subset_closure

/-- **One good sample.** -/
theorem share_of (R : Ready x c z) (O : P2111.Ok x z.1) {l : ℕ → Spot} (L : Located x c b z l) (N : BlockLimits Ω) : SweepShare x N c b z := by
  obtain ⟨K, σ, T⟩ := steps_exist R.fit
  obtain ⟨q, i, n, t, u, f, h, Q, hs, hq⟩ := table_spots R L
  have num : ∀ {k p}, SweepAt c b k p → ∃ r : Fin (compiledLayout c b).sweeps.length, r.val = k ∧
      limitOf MosaicPiece.part x c b z (.inr (p,0,1)) = span (surfaceInput x z.1) (q r).1 (q r).2.1 (q r).2.2 := by
    intro k p hp
    obtain ⟨i', n', t', u', -, -, g3⟩ := id hp
    have hk := (List.getElem?_eq_some_iff.1 g3).1
    obtain ⟨h1, h2⟩ := hq ⟨k, hk⟩ p hp
    exact ⟨⟨k, hk⟩, rfl, by rw [sweep_place R L h1, h2]⟩
  constructor
  · intro k p hp i
    obtain ⟨r, rfl, hr⟩ := num hp
    rw [hr]
    rcases lt_or_ge i (compiledLayout c b).terminals.length with hi | hi
    · exact ⟨fun h => absurd h (terminal_free hi), fun h => absurd h.1 (not_le.2 hi)⟩
    · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hi
      obtain ⟨r', m, hm, h1, h2⟩ := entry_owner R T Q hs r N
      rw [h1, h2]
      constructor
      · intro e
        obtain rfl := Fin.ext e
        exact ⟨hi, in_place R T hm⟩
      · exact fun h => congrArg Fin.val (own_of_sub R O T Q hm h.2)
  · intro k p k' p' hp hp' he
    obtain ⟨r, rfl, hr⟩ := num hp
    obtain ⟨r', rfl, hr'⟩ := num hp'
    rw [hr, hr'] at he
    obtain ⟨v, q1, q2, q3⟩ := hs r
    cases (node_some R.fit _).symm.trans q1
    obtain ⟨-, m, -, hm⟩ := (window_infinite R.fit T _ q2 q3.le).nonempty
    exact congrArg Fin.val (own_of_sub R O T Q hm ((in_place R T hm).trans he.subset))

/-- **`P2024.Gap7`.** -/
theorem Gap7_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P2024.Gap7 := by
  intro κ Ω _ x U F N hx c _ _
  have := P599.Cut.markLaw_sfinite
  filter_upwards [ready_ae h1 h3 hC h9 hx.1 c, P1996.Locates_of h1 h3 κ Ω x hx.1 c,
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (P2111.ok_ae h1 h3 hC h9 hx.1))] with z R hl O b
  obtain ⟨l, L⟩ := hl b
  exact share_of R O L N

end CriticalFK.P2198
#print axioms CriticalFK.P2198.Gap7_of

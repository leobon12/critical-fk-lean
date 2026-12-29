import CriticalFK.P2031Known
import CriticalFK.P1899Plan

/-! P2031: **`P1899.Gap6`**, refined places of a common chart. `rings`: ring pieces; `match_all`: all refined pieces of a block. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2031
open S15 I01 P701 P557 P598 P1996 P1899
open P1602 hiding Full SliceAlike SharedSlices PooledShells
open P2137 (spotOf Own)
open P1867 (cutAt)
open P2067 (ringPath Toured)
open P2082 (loop)

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}

/-- **Ring pieces.** -/
theorem rings {t : ℝ} (ht : 0 < t) {z a : ℂ} (ha : a ≠ 0) {c : FiniteChartCode} {b : Fin c.blocks} {u : Ω × MosaicMarks} {u' : Ω' × MosaicMarks} {D D' : K13.Data} {V V' : S12.Address → K13.Visit}
    (G : P2082.Good (surfaceInput x u.1,D) V) (G' : P2082.Good (surfaceInput y u'.1,D') V') {k : ℕ} {r : MosaicRequest} (hr : P1823.pieceRequest c b k = some r) {d d' : S12.Address}
    (R : RingAt x c b u k r d) (R' : RingAt y c b u' k r d') (hd : Linkd t z a (surfaceInput x u.1) (surfaceInput y u'.1) d)
    (hne : ¬ WholeRing c b k → ¬((spotOf u.2 r).1 = 0 ∧ (spotOf u.2 r).2 = 1))
    (hw : wholePiece y c b u' k = affineSphere z a ⁻¹' wholePiece x c b u k) {U : Window} {τ : ℝ}
    (hF : restrictField U D'.1.1.2.1 = restrictField U (shift (MoT.S03F1.comp ⊤ (P1897.af z a) D.1.1.2.1) (2 * Real.log ‖a‖ + τ))) (hU : wholePiece y c b u' k ⊆ pt '' points U) (s w : ℚ) :
    limitOf P1856.part y c b u' (.inr (k,s,w)) = affineSphere z a ⁻¹' limitOf P1856.part x c b u (.inr (k,s,w)) := by
  have hp := P2082.own_positive G R.own
  have hp' := P2082.own_positive G' R'.own
  obtain ⟨m0, m1, m2, m3⟩ := rim_same ha G G' hp hd.cells.1 hd.cells.2
  have q := R.part D V G.tour
  have q' := R'.part D' V' G'.tour
  have cut (A B : ℝ) : cutAt A B 0 = A ∧ cutAt A B (min 1 1) = B := by constructor <;> simp [cutAt]
  have wx : wholePiece x c b u k = ringPath (surfaceInput x u.1) D V d '' Icc (spotOf u.2 r).1 (spotOf u.2 r).2 := by
    rw [← P2082.limit_one, q 0 1, (cut _ _).1, (cut _ _).2, ite_eq_left ⟨R.lt, R.lt.trans_le R.top⟩, min_eq_left R.top]
  have wy : wholePiece y c b u' k = ringPath (surfaceInput y u'.1) D' V' d' '' Icc (spotOf u'.2 r).1 (spotOf u'.2 r).2 := by
    rw [← P2082.limit_one, q' 0 1, (cut _ _).1, (cut _ _).2, ite_eq_left ⟨R'.lt, R'.lt.trans_le R'.top⟩, min_eq_left R'.top]
  have hS := hw
  rw [wx, wy] at hS
  -- one rim, so one address
  have v0 : ringPath (surfaceInput y u'.1) D' V' d' (spotOf u'.2 r).1 ∈ ringPath (surfaceInput y u'.1) D' V' d' '' Icc (spotOf u'.2 r).1 (spotOf u'.2 r).2 := mem_image_of_mem _ ⟨le_rfl, R'.lt.le⟩
  obtain ⟨T, -, eT⟩ := hS.subset v0
  have v1 : ringPath (surfaceInput y u'.1) D' V' d' (spotOf u'.2 r).1 ∈ loop (surfaceInput y u'.1,D') (V' d) := by
    rw [m2, mem_preimage, P1991.move_coe, ← eT]
    exact P2082.ring_mem G hp T
  obtain rfl : d' = d := P2082.unique G' hp' m0 (touch_rim G' hp' m0 ⟨_, P2082.ring_mem G' hp' _, v1⟩) (R'.root.trans R.root.symm)
  rw [q s w, q' s w]
  by_cases hW : WholeRing c b k
  · have e1 := P2082.whole_spot hr hW u.2
    have e2 := P2082.whole_spot hr hW u'.2
    rw [e2] at wy
    have hL : loop (surfaceInput y u'.1,D') (V' d') ⊆ pt '' points U := by
      rw [← P2082.ring_all G' hp']; exact wy ▸ hU
    have path := ring_same ht ha G G' hd hp hF hL
    rw [e1, e2]
    split_ifs
    · rw [← P1991.move_coe ha, ← Homeomorph.image_symm, image_image]
      exact image_congr fun c _ => (P1991.move z a ha).eq_symm_apply.2 (path c)
    · exact preimage_empty.symm
  · have n1 := P1855.visit_met G.tour.tour d'
    have n1' := P1855.visit_met G'.tour.tour d'
    have px : ringPath (surfaceInput x u.1) D V d' = P2081.path (surfaceInput x u.1,D) (V d').caller (V d').touch (P2067.turned (surfaceInput x u.1) d') := rfl
    have py : ringPath (surfaceInput y u'.1) D' V' d' = P2081.path (surfaceInput y u'.1,D') (V' d').caller (V' d').touch (P2067.turned (surfaceInput x u.1) d') := by
      rw [← turned_same G G' m1]; rfl
    have hR : closure (P1855.region (surfaceInput y u'.1,D') (V' d').caller) = affineSphere z a ⁻¹' closure (P1855.region (surfaceInput x u.1,D) (V d').caller) := by
      rw [← (P1551.whole G.tour.tour d' hp).2.1, ← (P1551.whole G'.tour.tour d' hp').2.1, m3, ← Homeomorph.preimage_closure, P1991.move_coe]
    rw [px, py] at hS ⊢
    refine P2081.rim_parts G.rim G'.rim ha n1 n1' hR hF (P2082.fresh G hp).2.2 (P2082.fresh G' hp').2.2 _ R.low R.lt R.top (hne hW) R'.low R'.lt R'.top hS ?_ s w
    rw [← py, ← wy]; exact hU

/-- **All refined pieces of a block.** -/
theorem match_all {t : ℝ} (ht : 0 < t) {z a : ℂ} (ha : a ≠ 0) {c : FiniteChartCode} {b : Fin c.blocks} {u : Ω × MosaicMarks} {u' : Ω' × MosaicMarks} (O : P2111.Ok x u.1) (O' : P2111.Ok y u'.1)
    {l l' : ℕ → Spot} (X : Shown x c b u l) (Y : Shown y c b u' l') (hw : ∀ k, wholePiece y c b u' k = affineSphere z a ⁻¹' wholePiece x c b u k)
    (hF : ∀ k, kindAt c b k = some 1 → FirstAt t z a (surfaceInput x u.1) (surfaceInput y u'.1) (l k).1)
    (hS : ∀ d, (∃ k, core .marks (surfaceInput x u.1) d ⊆ wholePiece x c b u k) → P2032.Same t z a (surfaceInput x u.1) (surfaceInput y u'.1) d)
    (hR : ∀ k, (∃ r, P1823.pieceRequest c b k = some r ∧ P1823.isRing r = true) → ∀ s w : ℚ,
      limitOf P1856.part y c b u' (.inr (k,s,w)) = affineSphere z a ⁻¹' limitOf P1856.part x c b u (.inr (k,s,w))) (p : RefineCode) :
    limitOf P1856.part y c b u' p = affineSphere z a ⁻¹' limitOf P1856.part x c b u p := by
  have r0 : 0 < t⁻¹ := inv_pos.2 ht
  have cut0 (s r : ℝ≥0) : cutTime s r 0 = s := by simp [cutTime]
  have cut1 {s r : ℝ≥0} (h : s < r) : cutTime s r (min 1 1) = r := by simp [cutTime, add_tsub_cancel_of_le h.le]
  have whole {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {u : Ω × MosaicMarks} {l : ℕ → Spot} (X : Shown x c b u l) (k) (hk : kindAt c b k = some 1) :
      wholePiece x c b u k = P1996.span (surfaceInput x u.1) (l k).1 (l k).2.1 (l k).2.2 := by
    obtain ⟨⟨_, _, h1, _⟩, h2⟩ := X.read.sweep k hk
    rw [← limit_whole, h2 0 1 (by norm_num), cut0, cut1 h1]
  have whole6 {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {u : Ω × MosaicMarks} {l : ℕ → Spot} (X : Shown x c b u l) (k) (hk : kindAt c b k = some 6) :
      wholePiece x c b u k = rest .marks (surfaceInput x u.1) (l k).1 (l k).2.1 := by
    rw [← limit_whole]; exact (X.read.terminal k hk).2.2
  have down (k) (hk : kindAt c b k = some 1) : l' k = down t (l k) :=
    sweep_first O O' ht ha (hF k hk) (X.read.sweep k hk).1 (Y.read.sweep k hk).1 (by rw [← whole X k hk, ← whole Y k hk, hw k])
  have sweeps (k) (hk : kindAt c b k = some 1) : Twins (affineSphere z a) t⁻¹ (surfaceInput x u.1) (kidsIn (surfaceInput x u.1) (l k)) (surfaceInput y u'.1) (kidsIn (surfaceInput y u'.1) (l' k)) := by
    refine twins_same ht ?_ (fun d h => hS d ⟨k, ?_⟩) fun d h => P1997.kids_in d h
    · rw [down k hk, ← down_in (z := z) (a := a) (v := surfaceInput x u.1) ht]
      ext d
      refine exists_congr fun i => exists_congr fun κ => exists_congr fun τ => and_congr_right fun _ => and_congr_left fun _ => ?_
      exact (born_first ht (hF k hk) i κ τ).trans (born_seen ht _ _ _ _).symm
    · obtain ⟨i, κ, τ, rfl, g1, g2, g3⟩ := h
      rw [whole X k hk]; exact kid_span g1 g2 g3
  have ends (k) (hk : kindAt c b k = some 6) : Twins (affineSphere z a) t⁻¹ (surfaceInput x u.1) (kidsAfter (surfaceInput x u.1) (l k)) (surfaceInput y u'.1) (kidsAfter (surfaceInput y u'.1) (l' k)) := by
    have inn : ∀ i ∈ P2080.born x u.1 (l k).1 (fun τ => (l k).2.1 < τ), P2032.Same t z a (surfaceInput x u.1) (surfaceInput y u'.1) (P598.kid (l k).1 i) := fun i hi => hS _ ⟨k, by
      rw [whole6 X k hk]
      exact (subset_biUnion_of_mem (u := fun i => core .marks (surfaceInput x u.1) (P598.kid (l k).1 i)) hi).trans subset_closure⟩
    obtain ⟨e1, e2⟩ := P2032.kids_same O' ha (P2032.rest_many O (X.read.terminal k hk).1) (P2032.rest_many O' (Y.read.terminal k hk).1) inn (by
      have := hw k
      rw [whole6 X k hk, whole6 Y k hk] at this; exact this)
    refine twins_same ht ?_ ?_ ?_
    · ext d
      constructor
      · rintro ⟨i, κ, τ, rfl, g1, g2⟩
        obtain ⟨κ', τ', g3, g4⟩ := e2.symm.subset ⟨κ, τ, g1, g2⟩
        exact ⟨i, κ', τ', by rw [e1], g3, g4⟩
      · rintro ⟨i, κ, τ, rfl, g1, g2⟩
        obtain ⟨κ', τ', g3, g4⟩ := e2.subset ⟨κ, τ, g1, g2⟩
        exact ⟨i, κ', τ', by rw [e1], g3, g4⟩
    · rintro d ⟨i, κ, τ, rfl, g1, g2⟩; exact inn i ⟨κ, τ, g1, g2⟩
    · rintro d ⟨i, κ, τ, rfl, g1, g2⟩; exact P598.kid_node g1
  rcases p with ⟨i, d⟩ | ⟨k, s, w⟩
  · show limitOf MosaicPiece.part y c b u' (.inl (i,d)) = _ ⁻¹' limitOf MosaicPiece.part x c b u (.inl (i,d))
    cases hi : terminalAt c b i with
    | some k =>
      obtain ⟨hk, h1⟩ := X.read.entries.root i k hi
      obtain ⟨-, h2⟩ := Y.read.entries.root i k hi
      cases d with
      | nil => rw [h1, h2, ← whole6 X k hk, ← whole6 Y k hk, hw k]
      | cons n d => rw [X.read.entries.below i k hi, Y.read.entries.below i k hi]; exact (ends k hk).ranked r0 n d
    | none =>
      have h1 : (compiledLayout c b).terminals.length ≤ i := List.getElem?_eq_none_iff.1 (Option.map_eq_none_iff.1 hi)
      rw [X.read.entries.swept i h1, Y.read.entries.swept i h1]
      exact (Twins.iUnion fun k hk => sweeps k hk).ranked r0 _ d
  · by_cases hk : kindAt c b k = some 1
    · obtain ⟨r, r1, r2⟩ := mem_kind hk
      have same {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {u : Ω × MosaicMarks} : limitOf P1856.part x c b u (.inr (k,s,w)) = limitOf MosaicPiece.part x c b u (.inr (k,s,w)) :=
        limit_congr fun p hp => ring_part p (by rw [r1] at hp; cases hp; rw [r2]; decide) _ _
      rw [same, same]
      by_cases huw : max s 0 < min w 1
      · rw [(X.read.sweep k hk).2 s w huw, (Y.read.sweep k hk).2 s w huw, down k hk, show (P1996.down t (l k)).1 = (l k).1 from rfl, span_first ht ha (hF k hk), cut_down ht, cut_down ht]
      · have none {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (u : Ω × MosaicMarks) : limitOf MosaicPiece.part x c b u (.inr (k,s,w)) = ∅ := by
          refine P1823.upperLimit_empty (.of_forall fun j => image_eq_empty.2 ?_)
          show ((blockPiece ..).map _).getD ∅ = ∅
          have := block_get (c := c) (b := b) (x.primary.finite j u.1) (x.primary.scale j) u.2 k
          cases hp : blockPiece c b (x.primary.finite j u.1) (x.primary.scale j) u.2 k with
          | none => rfl
          | some p =>
            rw [hp, r1] at this
            cases hr : p.request with
            | sweep n s s' => exact P1866.part_empty hr (by rwa [min_assoc, min_self])
            | _ => rw [Option.map_some, hr] at this; cases this; cases r2
        rw [none x u, none y u', preimage_empty]
    · by_cases hr : ∃ r, P1823.pieceRequest c b k = some r ∧ P1823.isRing r = true
      · exact hR k hr s w
      · have h1 : ∀ n ∈ ({1, 3, 4, 5} : Set ℕ), kindAt c b k ≠ some n := by
          intro n hn h
          obtain ⟨r, r1, r2⟩ := mem_kind h
          exact hr ⟨r, r1, ring_kind (r2 ▸ hn) (r2 ▸ fun h' => hk (h' ▸ h))⟩
        have key {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (u : Ω × MosaicMarks) : limitOf P1856.part x c b u (.inr (k,s,w)) = wholePiece x c b u k := by
          rw [← limit_whole]
          refine limit_congr fun p hp => ?_
          have h2 (n) (hn : n ∈ ({1, 3, 4, 5} : Set ℕ)) : requestKind p.request ≠ n := fun h => h1 n hn (by unfold kindAt; rw [hp, ← h]; rfl)
          have h3 : requestKind p.request ∉ ({1, 3, 4, 5} : Set ℕ) := fun h => h2 _ h rfl
          rw [ring_part p (h2 3 (by simp)), part_whole p h3, part_whole p h3]
        rw [key x u, key y u', hw k]

/-- The text of `P701.pieceSet`. -/
theorem set_limit (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) (r : ℕ) : P701.pieceSet x c b z r = limitOf P1856.part x c b z (refineCode r) := by
  unfold P701.pieceSet limitOf
  rcases refineCode r with ⟨i, d⟩ | ⟨k, u, w⟩ <;> rfl

/-- **`P1899.Gap6`.** -/
theorem gap6_of (H : P1860.CutInputs) (hT : S02.T1_1) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1) (hs : S43.U6_1a_signs) (h1 : S48.TreeExists) (h3 : S48.FanTheorem) :
    P1899.Gap6 := by
  have hi : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  intro Ω Ω' _ _ _ _ x y T T' F F' L N hx hy sxy ex _ c i _ _ _ m Λ hΛ hl
  have ey : K13.HasExploration (inputLaw y) := by
    have e : I01.inputLaw y = I01.inputLaw x := sxy
    rw [e]; exact ex
  filter_upwards [hl, hΛ.fst_ae (known_ae hi h1 h3 hT h9 hx), hΛ.snd_ae (known_ae hi h1 h3 hT h9 hy), hΛ.fst_ae (sample_pt hi hx.1 (P2082.good_ae H hT hC h9 h6 hs h1 h3 hx.1 ex)),
    hΛ.snd_ae (sample_pt hi hy.1 (P2082.good_ae H hT hC h9 h6 hs h1 h3 hy.1 ey))] with q a1 ⟨O, _, a2⟩ ⟨O', _, a3⟩ ⟨D, V, G⟩ ⟨D', V', G'⟩ e hc hB r
  obtain ⟨one, a2⟩ := a2 e.1 hc.1.1.1 (mem_iUnion.2 hc.1.1.2.1)
  obtain ⟨-, a3⟩ := a3 e.1 hc.2.1.1.1 (mem_iUnion.2 hc.2.1.1.2.1)
  obtain ⟨l, X⟩ := a2 e.2
  obtain ⟨l', Y⟩ := a3 e.2
  have ht : 0 < ratio i := by positivity
  have ha : size c ≠ 0 := Complex.ofReal_ne_zero.2 (P557.radius_pos c).ne'
  have hin := inside_of hc.1.2.2
  have hin' := inside_of hc.2.1.2.2
  have first (d : S12.Address) (hd : ∃ r ∈ mosaicRequests e.1.key.requests, P873.Follows x.primary (ptChart q.1).1 r.address d) :
      FirstAt (ratio i) (shellShift c) (size c) (surfaceInput x (ptChart q.1).1) (surfaceInput y (ptChart q.2).1) d := by
    obtain ⟨r, r1, r2⟩ := hd
    obtain ⟨b, b1, b2⟩ := hB r r1
    obtain rfl := one _ _ _ r2 b2
    exact first_at a1.first (fun d => ⟨_, (P2066.facts_of O.fit).node_at d⟩) (fun d => ⟨_, (P2066.facts_of O'.fit).node_at d⟩) b1
  rw [set_limit, set_limit]
  refine ⟨match_all ht ha O O' X Y (hc.2.2 e.2) (fun k hk => first _ (X.caller k hk)) (fun d ⟨k, hd⟩ => P2032.same_of a1.inner (hd.trans (hin.1 k))) ?_ (refineCode r), Subset.trans ?_ (image_mono subset_closure)⟩
  · rintro k ⟨r, r1, r2⟩ s w
    obtain ⟨d, R⟩ := X.ring k r r1 r2
    obtain ⟨d', R'⟩ := Y.ring k r r1 r2
    obtain ⟨j, -, hj⟩ := P1867.request_of r1
    obtain ⟨g, g1, g2⟩ := R.parent
    have Hg := first g ⟨r, List.mem_of_getElem? hj, g1⟩
    refine rings ht ha G G' r1 R R' ?_ (X.proper k r r1 r2) (hc.2.2 e.2 k) (U := P1899.disk 4) (τ := i * Real.log 2) ?_ ((hin'.1 k).trans (image_mono fun w hw => ?_)) s w
    · rcases g2 with ⟨rfl, rfl⟩ | ⟨n, rfl⟩
      · exact .inl ⟨rfl, Hg⟩
      · exact .inr ⟨g, n, rfl, Hg⟩
    · rw [show D.1.1.2.1 = _ from G.tour.shown.real, show D'.1.1.2.1 = _ from G'.tour.shown.real]
      exact a1.real
    · show dist w (10 : ℂ) < 4
      rw [dist_eq_norm]; linarith [show ‖w - 10‖ < 23/8 from hw.2]
  · rcases refineCode r with ⟨i, d⟩ | ⟨k, u, w⟩
    · exact hin'.2 i d
    · exact (limit_sub k u w).trans (hin'.1 k)

/-- **The task**: refined places of a common chart. All hypotheses are named statements. -/
theorem Gap6_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P1899.Gap6 :=
  gap6_of ⟨h53, h53', h57, mixed, dense, clock⟩ hT hC h9 h6 hs h1 h3

end CriticalFK.P2031
#print axioms CriticalFK.P2031.Gap6_of
#check (CriticalFK.P2031.Gap6_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S48.TreeExists →
  CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P1899.Gap6)

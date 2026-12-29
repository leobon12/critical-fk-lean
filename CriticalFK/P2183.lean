import CriticalFK.P2183Read
import CriticalFK.P2183Input
import CriticalFK.P2153Plan

/-! P2183: **`P2153.Gap8`** (places). `cells_same`: at two good samples whose blocks ask for partner families, all refined pieces show the same sets. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2183
open I01 P598 P1548
open P1996 (limitOf kindAt EntriesAt kidsAfter kidsIn ranked terminalAt)
open P2148 (tt Fine)
open P2067 (Toured)

theorem pick {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ R l m) {k : ℕ} {a : α} (h1 : l[k]? = some a) : ∃ b, m[k]? = some b ∧ R a b := by
  obtain ⟨l1,rfl⟩ := List.getElem?_eq_some_iff.1 h1
  have l2 : k < m.length := h.length_eq ▸ l1
  exact ⟨m[k],List.getElem?_eq_getElem l2,(List.forall₂_iff_get.1 h).2 k l1 l2⟩

section two
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {W : Set ℂ} {ω ω' : Ω} {r r' : Full} {V V' : S12.Address → K13.Visit} {u u' : MosaicMarks}
  {c c' : FiniteChartCode} {b : Fin c.blocks} {b' : Fin c'.blocks} {J J' : List ℕ} {π π' : List Part}

/-- Kind of a request which asks for a part. -/
def partKind : Part → ℕ
  | .sweep _ _ _ => 1
  | .bridge _ _ => 2
  | .slice _ _ _ _ => 4
  | .central _ _ => 5
  | .rest _ _ => 6

theorem reads_kind {v : SurfaceInput} {h i : ℕ} {P : Part} (hP : Reads v (mosaicRequests h) u i P) : ((mosaicRequests h)[i]?).map requestKind = some (partKind P) := by
  cases P with
  | sweep => obtain ⟨_,_,_,h,-⟩ := hP; rw [h]; rfl
  | rest => obtain ⟨_,_,h,-⟩ := hP; rw [h]; rfl
  | bridge => obtain ⟨_,_,h,-⟩ := hP; rw [h]; rfl
  | slice => obtain ⟨_,_,_,_,h,-⟩ := hP; rw [h]; rfl
  | central => obtain ⟨_,_,h,-⟩ := hP; rw [h]; rfl

theorem same_partKind {P P' : Part} (h : SamePart W r r' P P') : partKind P = partKind P' := by
  cases P <;> cases P' <;> first | rfl | exact h.elim

/-- The kind of the piece at a position is the one of its part. -/
theorem kind_read (hT : Tidy c J) (hQ : ReadsAll r.1.1 c.key.requests u J π) (k : ℕ) : kindAt c b k = (π[k]?).map partKind := by
  unfold kindAt
  cases hk : J[k]? with
  | none =>
    have h1 : π[k]? = none := List.getElem?_eq_none_iff.2 (hQ.length_eq ▸ List.getElem?_eq_none_iff.1 hk)
    unfold P1823.pieceRequest; rw [group_read hT, hk, h1]; rfl
  | some i =>
    obtain ⟨P,h1,h2⟩ := pick hQ hk
    rw [request_at hT hk, h1]; exact reads_kind h2

theorem kinds_same (hS : List.Forall₂ (SamePart W r r') π π') (k : ℕ) : (π[k]?).map partKind = (π'[k]?).map partKind := by
  cases hk : π[k]? with
  | none => rw [List.getElem?_eq_none_iff.2 (hS.length_eq ▸ List.getElem?_eq_none_iff.1 hk)]
  | some P =>
    obtain ⟨P',h1,h2⟩ := pick hS hk
    rw [h1]; exact congrArg some (same_partKind h2)

theorem ends_same (hQ : ReadsAll r.1.1 c.key.requests u J π) (hQ' : ReadsAll r'.1.1 c'.key.requests u' J' π') (hS : List.Forall₂ (SamePart W r r') π π') :
    ends c.key.requests J = ends c'.key.requests J' := by
  have hl : J.length = J'.length := hQ.length_eq.trans (hS.length_eq.trans hQ'.length_eq.symm)
  unfold ends
  rw [← hl]
  refine List.filter_congr fun p hp => ?_
  have hp := List.mem_range.1 hp
  obtain ⟨P,h1,h2⟩ := pick hQ (P2153.num_get hp)
  obtain ⟨P',h3,h4⟩ := pick hS h1
  obtain ⟨Q,h5,h6⟩ := pick hQ' (P2153.num_get (hl ▸ hp))
  cases h3.symm.trans h5
  obtain ⟨q,q',a1,a2,a3⟩ := P2153.kind_of h2 h6 h4
  exact (P2153.flags_of a1 a2 a3).2.2

theorem cut_mul (e f : Cut) (s : ℚ) : P1867.cutAt e.pos f.pos s = e.pos + ((max s 0 : ℚ) : ℝ) * (f.pos - e.pos) := by
  unfold P1867.cutAt; push_cast; rfl

/-- Partner arcs have the same parts. -/
theorem arcPart_same {d d' : S12.Address} {e f e' f' : Cut} (h : SameArc r r' d d' e f e' f') (h1 : 0 ≤ e.pos ∧ e.pos < f.pos ∧ f.pos ≤ 1) (h2 : 0 ≤ e'.pos ∧ e'.pos < f'.pos ∧ f'.pos ≤ 1) (s t : ℚ) :
    arcPart r d e f s t = arcPart r' d' e' f' s t := by
  have key : ∀ {e f : Cut}, 0 ≤ e.pos ∧ e.pos < f.pos ∧ f.pos ≤ 1 → ((P1867.cutAt e.pos f.pos s < P1867.cutAt e.pos f.pos (min t 1) ∧ P1867.cutAt e.pos f.pos s < 1) ↔ max s 0 < max (min t 1) 0) ∧
      min (P1867.cutAt e.pos f.pos (min t 1)) 1 = P1867.cutAt e.pos f.pos (min t 1) := fun {e f} h => by
    have hd : 0 < f.pos - e.pos := sub_pos.2 h.2.1
    have g : ((max (min t 1) 0 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast max_le (min_le_right t 1) zero_le_one
    have g1 : P1867.cutAt e.pos f.pos (min t 1) ≤ 1 := by rw [cut_mul]; nlinarith [h.2.2]
    refine ⟨⟨fun k => ?_,fun k => ?_⟩,min_eq_left g1⟩
    · have := k.1
      rw [cut_mul, cut_mul, add_lt_add_iff_left, mul_lt_mul_iff_left₀ hd] at this
      exact_mod_cast this
    · have : P1867.cutAt e.pos f.pos s < P1867.cutAt e.pos f.pos (min t 1) := by
        rw [cut_mul, cut_mul, add_lt_add_iff_left, mul_lt_mul_iff_left₀ hd]; exact_mod_cast k
      exact ⟨this,this.trans_le g1⟩
  unfold arcPart
  rw [(key h1).2, (key h2).2]
  by_cases hs : max s 0 < max (min t 1) 0
  · rw [ite_eq_left ((key h1).1.2 hs), ite_eq_left ((key h2).1.2 hs)]
    simp only [cut_mul]
    refine h.2.2 _ _ ?_ ?_ ?_
    · exact_mod_cast le_max_right s 0
    · exact_mod_cast hs.le
    · exact_mod_cast max_le (min_le_right t 1) zero_le_one
  · rw [ite_eq_right (hs ∘ (key h1).1.1), ite_eq_right (hs ∘ (key h2).1.1)]

/-- No piece, no part; and a passage has no part between fractions in the wrong order. -/
theorem part_none (hT : Tidy c J) {k : ℕ} (hk : J[k]? = none) (s t : ℚ) : limitOf MosaicPiece.part y c b (ω,u) (.inr (k,s,t)) = ∅ := by
  refine P1823.upperLimit_empty (.of_forall fun j => image_eq_empty.2 ?_)
  show ((blockPiece ..).map _).getD ∅ = ∅
  unfold blockPiece; rw [group_read hT, hk]; rfl

theorem part_wrong (hT : Tidy c J) {k i : ℕ} (hk : J[k]? = some i) {A : S12.Address} {t₁ t₂ : MosaicTime} (hq : (mosaicRequests c.key.requests)[i]? = some (.sweep A t₁ t₂)) {s t : ℚ} (h : ¬ max s 0 < min t 1) :
    limitOf MosaicPiece.part y c b (ω,u) (.inr (k,s,t)) = ∅ := by
  refine P1823.upperLimit_empty (.of_forall fun j => image_eq_empty.2 ?_)
  show P1996.refinedCell MosaicPiece.part c b _ _ _ _ = ∅
  rw [cell_at hT hk hq]
  exact P1866.part_empty (P562.readMosaicPiece_request ..) (by rwa [min_assoc, min_self])

theorem part_full (hT : Tidy c J) {k i : ℕ} (hk : J[k]? = some i) {q : MosaicRequest} (hq : (mosaicRequests c.key.requests)[i]? = some q) (h : requestKind q ∉ ({1,3,4,5} : Set ℕ)) (s t : ℚ) :
    limitOf MosaicPiece.part y c b (ω,u) (.inr (k,s,t)) = P1995.pieceAt y c.key.requests (ω,u) i := by
  rw [← whole_at (b := b) hT hk]
  unfold limitOf
  congr 1; funext j; congr 1
  have h' : ∀ {x : PalmSample} {P : ℝ}, requestKind (readMosaicPiece x P (mosaicRequests c.key.requests) u i q).request ∉ ({1,3,4,5} : Set ℕ) := by
    intro x P; rw [P562.readMosaicPiece_request]; exact h
  exact (cell_at (b := b) hT hk hq s t j).trans ((P1996.part_whole _ h' _ _).trans ((P1996.part_whole _ h' _ _).symm.trans (cell_at (b := b) hT hk hq 0 1 j).symm))

/-- **All refined pieces show the same sets.** -/
theorem cells_same (S : Site y ω r V u) (S' : Site y ω' r' V' u') (hT : Tidy c J) (hT' : Tidy c' J') (hR : ∀ᶠ j in atTop, c.Realized (y.primary.finite j ω) (y.primary.scale j) u)
    (hR' : ∀ᶠ j in atTop, c'.Realized (y.primary.finite j ω') (y.primary.scale j) u') (hQ : ReadsAll r.1.1 c.key.requests u J π) (hQ' : ReadsAll r'.1.1 c'.key.requests u' J' π')
    (hp : ∀ P ∈ π, Proper r.1.1 P) (hp' : ∀ P ∈ π', Proper r'.1.1 P) (hin : ∀ P ∈ π, body r P ⊆ pt '' W) (hS : List.Forall₂ (SamePart W r r') π π') (q : RefineCode) :
    limitOf MosaicPiece.part y c b (ω,u) q = limitOf MosaicPiece.part y c' b' (ω',u') q := by
  obtain ⟨l,E,A1,A2⟩ := spots (b := b) S hT hR hQ hp
  obtain ⟨l',E',A1',A2'⟩ := spots (b := b') S' hT' hR' hQ' hp'
  -- passages and ends
  have sweeps : ∀ {k a e f}, π[k]? = some (.sweep a e f) → ∃ a' e' f' s t s', π'[k]? = some (.sweep a' e' f') ∧ l k = (a,s,t) ∧ l' k = (a',s',s' + (t - s)) ∧ s < t ∧
      SamePassage .marks W r.1.1 a s t r'.1.1 a' s' ∧ P1996.span r.1.1 a s t ⊆ pt '' W := fun {k a e f} hk => by
    obtain ⟨P',h1,h2⟩ := pick hS hk
    cases P' <;> try exact h2.elim
    obtain ⟨-,-,s,t,s',a1,a2,hlt,a3,a4,hP⟩ := h2
    exact ⟨_,_,_,s,t,s',h1,A1 k _ hk s t a1 a2,A1' k _ h1 _ _ a3 a4,hlt,hP,(P2148.sweep_bulk S.fine.tree a1 a2).symm.subset.trans (hin _ (List.mem_of_getElem? hk))⟩
  have rests : ∀ {k a e}, π[k]? = some (.rest a e) → ∃ a' e' s s', π'[k]? = some (.rest a' e') ∧ (l k).1 = a ∧ (l k).2.1 = s ∧ (l' k).1 = a' ∧ (l' k).2.1 = s' ∧ SameEnd .marks r.1.1 a s r'.1.1 a' s' := fun {k a e} hk => by
    obtain ⟨P',h1,h2⟩ := pick hS hk
    cases P' <;> try exact h2.elim
    obtain ⟨-,s,s',a1,a2,hP⟩ := h2
    exact ⟨_,_,s,s',h1,(A1 k _ hk s a1).1,(A1 k _ hk s a1).2,(A1' k _ h1 s' a2).1,(A1' k _ h1 s' a2).2,hP⟩
  have kd : ∀ k, kindAt c b k = kindAt c' b' k := fun k => by rw [kind_read hT hQ, kind_read hT' hQ', kinds_same hS]
  obtain ⟨j₀,R0⟩ := hR.exists
  obtain ⟨j₁,R1⟩ := hR'.exists
  have es := ends_same hQ hQ' hS
  rcases q with ⟨i,d⟩ | ⟨k,s,t⟩
  · cases hi : terminalAt c b i with
    | some k =>
      have hi' : terminalAt c' b' i = some k := by rw [terminalAt_read hT' R1, ← es, ← terminalAt_read (b := b) hT R0]; exact hi
      obtain ⟨hk,h1⟩ := E.root i k hi
      obtain ⟨-,h2⟩ := E'.root i k hi'
      rw [kind_read hT hQ] at hk
      obtain ⟨P,g1,g2⟩ := Option.map_eq_some_iff.1 hk
      cases P <;> simp only [partKind, Nat.reduceEqDiff, OfNat.one_ne_ofNat] at g2
      obtain ⟨a',e',s,s',-,q1,q2,q3,q4,hE⟩ := rests g1
      cases d with
      | nil => rw [h1, h2, S.input, S'.input, q1, q2, q3, q4]; exact end_rest hE
      | cons n d =>
        rw [E.below i k hi, E'.below i k hi', S.input, S'.input]
        have e1 : l k = (_,s,(l k).2.2) := Prod.ext q1 (Prod.ext q2 rfl)
        have e2 : l' k = (_,s',(l' k).2.2) := Prod.ext q3 (Prod.ext q4 rfl)
        rw [e1, e2]
        exact ((end_same hE _ _).ranked one_pos n d).symm
    | none =>
      have h0 := hi
      rw [terminalAt_read hT R0, List.getElem?_eq_none_iff] at h0
      have h1 : (compiledLayout c b).terminals.length = (ends c.key.requests J).length := by rw [terminals_read hT R0, List.length_map]
      have h2 : (compiledLayout c' b').terminals.length = (ends c.key.requests J).length := by rw [terminals_read hT' R1, List.length_map, es]
      rw [E.swept i (h1.le.trans h0), E'.swept i (h2.le.trans h0), h1, h2, S.input, S'.input]
      have hk : {k | kindAt c' b' k = some 1} = {k | kindAt c b k = some 1} := by ext k; exact iff_of_eq (by rw [mem_ofPred_eq, mem_ofPred_eq, kd k])
      rw [hk]
      refine ((P1996.Twins.iUnion fun k hk => ?_).ranked one_pos _ d).symm
      have hk : kindAt c b k = some 1 := hk
      rw [kind_read hT hQ] at hk
      obtain ⟨P,g1,g2⟩ := Option.map_eq_some_iff.1 hk
      cases P <;> simp only [partKind, OfNat.ofNat_ne_one] at g2
      obtain ⟨a',e',f',s,t,s',-,q1,q2,hlt,hP,hW⟩ := sweeps g1
      rw [q1, q2]
      exact (passage_same hP hlt hW).2
  · cases hk : J[k]? with
    | none =>
      have hk' : J'[k]? = none := List.getElem?_eq_none_iff.2 ((hQ.length_eq.trans (hS.length_eq.trans hQ'.length_eq.symm)) ▸ List.getElem?_eq_none_iff.1 hk)
      rw [part_none hT hk, part_none hT' hk']
    | some i =>
      obtain ⟨P,g1,g2⟩ := pick hQ hk
      obtain ⟨P',g3,g4⟩ := pick hS g1
      obtain ⟨i',hk',g5⟩ : ∃ i', J'[k]? = some i' ∧ Reads r'.1.1 (mosaicRequests c'.key.requests) u' i' P' := pick hQ'.flip g3
      have m1 := hp _ (List.mem_of_getElem? g1)
      have m2 := hp' _ (List.mem_of_getElem? g3)
      cases P <;> cases P' <;> try exact g4.elim
      · -- passages
        obtain ⟨B,t₁,t₂,b1,-⟩ := id g2
        obtain ⟨B',t₁',t₂',b1',-⟩ := id g5
        by_cases hst : max s 0 < min t 1
        · obtain ⟨a',e',f',s₁,t₁,s₁',-,q1,q2,hlt,hP,hW⟩ := sweeps g1
          rw [A2 k _ _ _ g1 s t hst, A2' k _ _ _ g3 s t hst, q1, q2]
          exact passage_cut hP hlt hW s t
        · rw [part_wrong hT hk b1 hst, part_wrong hT' hk' b1' hst]
      · -- what is left
        obtain ⟨B,t₁,b1,-⟩ := id g2
        obtain ⟨B',t₁',b1',-⟩ := id g5
        rw [part_full hT hk b1 (by simp [requestKind]), part_full hT' hk' b1' (by simp [requestKind]), P2151.place S.place m1 g2 (by simp), P2151.place S'.place m2 g5 (by simp)]
        obtain ⟨-,s₁,s₁',a1,a2,hP⟩ := g4
        exact (P2148.rest_bulk S.fine.tree a1).trans ((end_rest hP).trans (P2148.rest_bulk S'.fine.tree a2).symm)
      · -- negative jumps
        obtain ⟨B,t₁,b1,-⟩ := id g2
        obtain ⟨B',t₁',b1',-⟩ := id g5
        rw [part_full hT hk b1 (by simp [requestKind]), part_full hT' hk' b1' (by simp [requestKind]), bridge_piece S m1 g2, bridge_piece S' m2 g5]
        exact g4.2
      · -- slices
        obtain ⟨z1,z2⟩ := ring_piece (b := b) S hT hR hk g2 (.inl ⟨_,_,rfl,rfl⟩) s t
        obtain ⟨z3,z4⟩ := ring_piece (b := b') S' hT' hR' hk' g5 (.inl ⟨_,_,rfl,rfl⟩) s t
        rw [z1, z3]
        exact arcPart_same g4.2.2.2 z2 z4 s t
      · -- the central ring
        obtain ⟨z1,z2⟩ := ring_piece (b := b) S hT hR hk g2 (.inr ⟨rfl,rfl⟩) s t
        obtain ⟨z3,z4⟩ := ring_piece (b := b') S' hT' hR' hk' g5 (.inr ⟨rfl,rfl⟩) s t
        rw [z1, z3]
        exact arcPart_same g4 z2 z4 s t

theorem places_same (h : ∀ q, limitOf MosaicPiece.part y c b (ω,u) q = limitOf MosaicPiece.part y c' b' (ω',u') q) : blockPlaces .marks y c b (ω,u) = blockPlaces .marks y c' b' (ω',u') := by
  have key : ∀ {ω : Ω} {u : MosaicMarks} {c : FiniteChartCode} {b : Fin c.blocks} (q : RefineCode), limitOf MosaicPiece.part y c b (ω,u) q =
      spatialUpperLimit fun j => gaugePlacement .marks y ω j '' refinedCell c b (y.primary.finite j ω) (y.primary.scale j) u q := fun q => by cases q <;> rfl
  funext n m
  unfold blockPlaces
  simp only [← key, h]

end two

/-- Almost every sample is good for almost all marks. -/
def Fit {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (ω : Ω) (u : MosaicMarks) : Prop :=
  P1860.Fit y ω ∧ P1867.Seen y.primary ω ∧ (∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)) ∧ P1311.Good y.primary ω ∧ (∀ j, (y.primary.finite j ω).2.2.2 = false) ∧
    ((y.primary.limit ω).tree,u) ∈ P1866.clean ∧ P1867.Fair u

theorem fit_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {κ : SurfaceKind} (hy : IsSurface κ y) :
    ∀ᵐ ω ∂y.primary.law, ∀ᵐ u ∂mosaicMarkLaw, Fit y ω u := by
  have sf := P599.marks_sfinite
  have hp := P599.marked_of_surface κ y hy
  have hn := (P590.hyp_of h1 h3 (P1469.extraction_of hp).1 (P1469.extraction_of hp).2).nice
  filter_upwards [P1860.fit_ae h1 h3 hy, P2110.busy_ae h1 h3 (P1621.kind_of_surface hy), Measure.ae_ae_of_ae_prod hn, Measure.ae_ae_of_ae_prod (P1866.clean_ae h1 h3 (P1844.Gap3_of h1 h3) hp),
    Measure.ae_ae_of_ae_prod (P1867.good_ae h1 h3 hp)] with ω a1 a2 a3 a4 a5
  filter_upwards [a3, a4, a5] with u b1 b2 b3
  exact ⟨a1.1,a1.2,a2,b1.2.good,b1.2.bit,b2,b3.2.2⟩

/-- **The task**: places. All hypotheses are named statements. -/
theorem Gap8_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P2153.Gap8 := by
  intro Ω _ _ y hy q hq K U W hK hKW hWU
  refine ⟨{ω | ∀ᵐ u ∂mosaicMarkLaw, Fit y ω u}, {r | ∃ V, Fine (tt r) V}, fit_ae h1 h3 hy, P2148.fine_joint ⟨h53, h53', h57, mixed, dense, clock⟩ hT hC h9 h6 hs h1 h3 hy hq, ?_⟩
  rintro ω hω r ⟨V, hV⟩ ω' hω' r' ⟨V', hV'⟩ e e' -
  refine ⟨{u | ¬ Fit y ω u}, {u | ¬ Fit y ω' u}, ae_iff.1 hω, ae_iff.1 hω', fun u hu u' hu' => ?_⟩
  intro c c' J J' π π' H hin H' hπ
  obtain ⟨bound, hb⟩ := H.1.1.2.1
  obtain ⟨bound', hb'⟩ := H'.1.1.2.1
  have site : ∀ {ω : Ω} {r : Full} {V} {u : MosaicMarks}, surfaceInput y ω = r.1.1 → Fine (tt r) V → Fit y ω u → Site y ω r V u := fun e hV h => ⟨e,h.1,h.2.1,h.2.2.1,hV,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  exact places_same (cells_same (W := points W) (site e hV (not_not.1 hu)) (site e' hV' (not_not.1 hu')) H.2.1 H'.2.1 (hb.mono fun j hj => hj.2) (hb'.mono fun j hj => hj.2) H.2.2.1 H'.2.2.1
    H.2.2.2.1.proper H'.2.2.2.1.proper hin hπ)

end CriticalFK.P2183
#print axioms CriticalFK.P2183.Gap8_of
#check (CriticalFK.P2183.Gap8_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S48.TreeExists →
  CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P2153.Gap8)

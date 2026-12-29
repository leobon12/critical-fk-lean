import CriticalFK.P865Sums
import CriticalFK.P872Ring

/-! P865: the slices of the central ring are a partition of it, on every admissible realization
which has a caller; hence the perimeters of the two roots. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P865
open I01 S03 P873 P872

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

/-- Letters of the central ring. -/
theorem central_panel {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    0 < (centralPanel x).length ∧ (centralPanel x).length = palmBlue x + palmRed x ∧
    (∀ o < palmBlue x, ∃ i, (centralPanel x).baseIndex i = o) ∧
    ∀ i, ∃ u, (centralPanel x).flag i = some u ∧
      (.inl u : TutteSide (ST1.representative x.2.1.1.1)) ∉ range pair.1.dart ∪ range pair.2.dart := by
  unfold embeddedCut at hp
  dsimp only at hp
  cases hq : selectedCut (markedLoop x)
      (bluePerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop)
      (redPerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop) with
  | none => rw [hq] at hp; simp only [bind, Option.bind] at hp; contradiction
  | some c =>
    rw [hq] at hp
    simp only [bind, Option.bind] at hp
    split at hp
    case isFalse => contradiction
    case isTrue h =>
    cases Option.some.inj hp
    have H := h.choose_spec
    have hpanel : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x,
        (fun i => ((List.ofFn c.1.val).take (i.val+1)).count true - 1),
        (fun i => crossedFlag (h.choose.symm (.inr (i,c.1.val i)))),
        (fun i => (ringBase c.1 c.2.1 c.2.2 i).map (fun a => sideNumber (h.choose.symm a))),
        c.1.val⟩ := by
      unfold centralPanel palmBlue palmRed
      dsimp only
      rw [hq]
      exact dif_pos h
    have key : ∀ r : RingPanel (ST1.representative x.2.1.1.1), r = centralPanel x →
        0 < r.length ∧ r.length = palmBlue x + palmRed x ∧
        (∀ o < palmBlue x, ∃ i, r.baseIndex i = o) ∧
        ∀ i, ∃ u, r.flag i = some u ∧ ∀ a, h.choose (.inl u) ≠ .inl a := by
      intro r hr
      rw [hpanel] at hr
      subst hr
      refine ⟨?_, rfl, fun o ho => ?_, fun i => ?_⟩
      · obtain ⟨i, -⟩ := H.2.2.2; exact i.pos
      · obtain ⟨i, hi, h1⟩ := count_attained (List.ofFn c.1.val) o (by rw [count_word]; exact ho)
        refine ⟨⟨i, hi.trans_eq List.length_ofFn⟩, ?_⟩
        dsimp only
        rw [h1]; rfl
      · obtain ⟨u, hu⟩ := (H.2.2.1 (h.choose.symm (.inr (i, c.1.val i)))).2 (by
          rw [Equiv.apply_symm_apply]; trivial)
        refine ⟨u, by dsimp only; rw [hu]; rfl, fun a ha => ?_⟩
        rw [← hu, Equiv.apply_symm_apply] at ha
        cases ha
    obtain ⟨h1, h2, h3, h4⟩ := key _ rfl
    refine ⟨h1, h2, h3, fun i => ?_⟩
    obtain ⟨u, hu, hn⟩ := h4 i
    refine ⟨u, hu, ?_⟩
    rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · exact hn (.inl a) ((h.choose.apply_symm_apply _).symm.trans (congrArg _ ha)).symm
    · exact hn (.inr a) ((h.choose.apply_symm_apply _).symm.trans (congrArg _ ha)).symm

theorem mem_centrals {i : ℕ} : i ∈ centrals q ↔ ∃ t u, q[i]? = some (.central t u) := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨-, r, hr, t, u, rfl⟩ := Finset.mem_filter.mp h
    exact ⟨t, u, hr⟩
  · rintro ⟨t, u, h⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp h).1, _, h, t, u, rfl⟩

theorem same_letter {i i' : Fin (centralPanel x).length} {u u'} (h : (centralPanel x).flag i = some u)
    (h' : (centralPanel x).flag i' = some u') (ht : triangleOf (ST1.representative x.2.1.1.1) u =
      triangleOf (ST1.representative x.2.1.1.1) u') : (centralPanel x).baseIndex i = (centralPanel x).baseIndex i' := by
  have h1 : centreOf x u ∈ (centralPanel x).slice ((centralPanel x).baseIndex i) ((centralPanel x).baseIndex i + 1) :=
    mem_iUnion₂.mpr ⟨u, ⟨i, le_rfl, Nat.lt_succ_self _, u, h, rfl⟩, ⟨P874.centre, rfl⟩⟩
  have h2 : centreOf x u ∈ (centralPanel x).slice ((centralPanel x).baseIndex i') ((centralPanel x).baseIndex i' + 1) :=
    mem_iUnion₂.mpr ⟨u, ⟨i', le_rfl, Nat.lt_succ_self _, u', h', ht⟩, ⟨P874.centre, rfl⟩⟩
  obtain ⟨o, a, b, c, d⟩ := central_letter h1 h2
  omega

/-- Every letter lies in a slice. -/
theorem central_full (A : Adm x P q m) {pair} (hp : embeddedCut (markedLoop x) = some pair)
    (i : Fin (centralPanel x).length) : ∃ j ∈ centrals q, (centralPanel x).baseIndex i ∈ span x P m q j := by
  obtain ⟨u, hu, hn⟩ := (central_panel hp).2.2.2 i
  obtain ⟨j, r, hj, hcell⟩ := A.cover (centreOf x u)
  have hv := A.valid j r hj
  by_cases hr : IsCentral r
  · obtain ⟨t, v, rfl⟩ := hr
    refine ⟨j, mem_centrals.mpr ⟨t, v, hj⟩, ?_⟩
    rw [span_eq hj]
    obtain ⟨t1, ⟨i', a1, a2, u', hu', htu⟩, w, hw⟩ := mem_iUnion₂.mp (show centreOf x u ∈
      (centralPanel x).slice _ _ from hcell)
    obtain rfl := (P874.centre_flag hw.symm).2
    rw [same_letter hu hu' htu]
    exact Finset.mem_Ico.mpr ⟨a1, a2⟩
  · exfalso
    obtain ⟨c, hc⟩ := caller_of hv hr
    refine hn (in_roots hp hc ?_)
    rcases centre_cases hv hr hcell with ⟨-, l', -, -, h⟩ | ⟨-, h⟩ | ⟨-, e1, -, h, -⟩
    · exact st_sub hc _ (at_sub _ h)
    · exact st_sub hc _ h
    · exact st_sub hc _ (at_sub _ h)

theorem central_disj (A : Adm x P q m) {i j} (hi : i ∈ centrals q) (hj : j ∈ centrals q) (hij : i ≠ j) :
    Disjoint (span x P m q i) (span x P m q j) := by
  obtain ⟨t, u, hi⟩ := mem_centrals.mp hi
  obtain ⟨t', u', hj⟩ := mem_centrals.mp hj
  rw [span_eq hi, span_eq hj]
  refine Finset.disjoint_left.mpr fun o ho ho' => ?_
  have a := Finset.mem_Ico.mp ho
  have b := Finset.mem_Ico.mp ho'
  have : (readMosaicPiece x P q m i (.central t u)).outerStop ≤ (readMosaicPiece x P q m j (.central t' u')).outerStart ∨
    (readMosaicPiece x P q m j (.central t' u')).outerStop ≤ (readMosaicPiece x P q m i (.central t u)).outerStart :=
    A.separate i _ j _ hi hj hij
  omega

theorem central_bound (A : Adm x P q m) {j} (hj : j ∈ centrals q) {o} (ho : o ∈ span x P m q j) : o < palmBlue x := by
  obtain ⟨t, u, hj⟩ := mem_centrals.mp hj
  rw [span_eq hj] at ho
  exact (Finset.mem_Ico.mp ho).2.trans_le (A.valid j _ hj).2.2.2.2.2.2.2.2.2.2

/-- **The two lengths of the central ring** from its slices. -/
theorem central_lengths (A : Adm x P q m) {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    ∑ i ∈ centrals q, outerAt x P m q i = palmBlue x ∧ ∑ i ∈ centrals q, innerAt x P m q i = palmRed x := by
  obtain ⟨-, hlen, hbase, -⟩ := central_panel hp
  have h1 : ∑ i ∈ centrals q, outerAt x P m q i = palmBlue x := by
    simp only [outerAt_span]
    rw [← Finset.sum_biUnion fun i hi j hj hij => central_disj A hi hj hij]
    rw [show (centrals q).biUnion (span x P m q) = Finset.range (palmBlue x) from ?_]
    · simp
    · refine Finset.ext fun o => ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨j, hj, ho⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_range.mpr (central_bound A hj ho)
      · obtain ⟨i, rfl⟩ := hbase o (Finset.mem_range.mp h)
        obtain ⟨j, hj, ho⟩ := central_full A hp i
        exact Finset.mem_biUnion.mpr ⟨j, hj, ho⟩
  let F : ℕ → Finset (Fin (centralPanel x).length) := fun j =>
    Finset.univ.filter fun i => (centralPanel x).baseIndex i ∈ span x P m q j
  have h2 : ∑ j ∈ centrals q, ((F j).card : ℤ) = (centralPanel x).length := by
    rw [← Nat.cast_sum, ← Finset.card_biUnion]
    · rw [show (centrals q).biUnion F = Finset.univ from ?_]
      · simp
      · refine Finset.eq_univ_of_forall fun i => ?_
        obtain ⟨j, hj, ho⟩ := central_full A hp i
        exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩⟩
    · intro i hi j hj hij
      exact Finset.disjoint_left.mpr fun a ha hb => Finset.disjoint_left.mp (central_disj A hi hj hij)
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have h3 : ∀ j ∈ centrals q, innerAt x P m q j = (F j).card - outerAt x P m q j := by
    intro j hj
    have hle : (span x P m q j).card ≤ (F j).card := by
      have : span x P m q j ⊆ (F j).image (centralPanel x).baseIndex := by
        intro o ho
        obtain ⟨i, rfl⟩ := hbase o (central_bound A hj ho)
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩)
      exact (Finset.card_le_card this).trans Finset.card_image_le
    obtain ⟨t, u, hj'⟩ := mem_centrals.mp hj
    have hF : ((List.finRange (centralPanel x).length).filter fun i =>
        (readMosaicPiece x P q m j (.central t u)).outerStart ≤ (centralPanel x).baseIndex i ∧
        (centralPanel x).baseIndex i < (readMosaicPiece x P q m j (.central t u)).outerStop).length = (F j).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1
      ext i
      simp [F, span_eq hj']
    have ho : outerAt x P m q j = (span x P m q j).card := by rw [outerAt_span]; simp
    have hi : innerAt x P m q j = (((F j).card - (span x P m q j).card : ℕ) : ℤ) := by
      simp only [innerAt, pieceAt, hj', Option.map_some, Option.getD_some, MosaicPiece.innerCount, request_eq]
      rw [hF, span_eq hj', Nat.card_Ico]; rfl
    rw [hi, ho, Nat.cast_sub hle]
  refine ⟨h1, ?_⟩
  rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib, h1, h2, hlen]
  push_cast; ring

end CriticalFK.P865

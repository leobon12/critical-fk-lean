import CriticalFK.P2079
import CriticalFK.P2024Place

/-! P2198, part 1: a child of one sweep which lies in the place of another sweep. `nested`: if a child of sweep r' is a child of sweep r or a descendant of one, then r = r' (the darts of two sweeps are disjoint,
`PiecesDisjoint`). `own_of_sub`: a child of sweep r whose limit cell lies in the place of sweep r' gives r = r'. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2198
open S08 S48 I01 P1153 P1374 P1160 P1823 P1866 P2079
open P2036 (nd)
open P873 (child)
open P2024 (SweepAt)
open P1996 (Spot Located kindAt IsSpan refinedCell limitOf kidsIn span)
open P1587 (rawCore)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks}

/-- Two operations, the disk of the second one inside the disk of the first one, belong to one sweep. -/
theorem nested_sweep {y : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized y P m) {i i' : ℕ} {n t u n' t' u'} (h : (mosaicRequests c.key.requests)[i]? = some (.sweep n t u))
    (h' : (mosaicRequests c.key.requests)[i']? = some (.sweep n' t' u')) {e e'} (he : e ∈ (readMosaicPiece y P (mosaicRequests c.key.requests) m i (.sweep n t u)).events)
    (he' : e' ∈ (readMosaicPiece y P (mosaicRequests c.key.requests) m i' (.sweep n' t' u')).events) (hs : range e'.child.dart ⊆ range e.child.dart) (hp : 0 < e'.child.filling.1) : i = i' := by
  have h1 := List.pairwise_iff_getElem.1 hx.1.2.2.2.2.2.2.2.2.1.1
  obtain ⟨l1, g1⟩ := List.getElem?_eq_some_iff.1 (P1159.piece_at (x := y) (P := P) (m := m) h)
  obtain ⟨l2, g2⟩ := List.getElem?_eq_some_iff.1 (P1159.piece_at (x := y) (P := P) (m := m) h')
  rcases lt_trichotomy i i' with hlt | hlt | hlt
  · have h3 := h1 i i' l1 l2 hlt
    rw [g1, g2] at h3
    have h4 : Disjoint (range e'.child.dart) (range e'.child.dart) := by
      refine h3.mono (fun d hd => ?_) fun d hd => ?_
      · exact ⟨e, he, hs hd⟩
      · exact ⟨e', he', hd⟩
    exact (P874.key_ne_of_disjoint hp h4 rfl).elim
  · exact hlt
  · have h3 := h1 i' i l2 l1 hlt
    rw [g1, g2] at h3
    have h4 : Disjoint (range e'.child.dart) (range e'.child.dart) := by
      refine h3.mono (fun d hd => ?_) fun d hd => ?_
      · exact ⟨e', he', hd⟩
      · exact ⟨e, he, hs hd⟩
    exact (P874.key_ne_of_disjoint hp h4 rfl).elim

/-- The disk of a descendant is smaller. -/
theorem range_below {y : PalmSample} {s : Bool} {l e : List ℕ} {C C'} (h : finiteCaller y (sideAddress s l) = some C) (h' : finiteCaller y (sideAddress s (l ++ e)) = some C') :
    range C'.disk.dart ⊆ range C.disk.dart := by
  obtain ⟨p, hp, h1⟩ := P1702.side_caller h
  obtain ⟨p', hp', h2⟩ := P1702.side_caller h'
  cases hp.symm.trans hp'
  rw [P910.descend_append, h1] at h2
  exact P913.descend_subset _ h2

variable {q : Fin (compiledLayout c b).sweeps.length → Spot} {i : Fin (compiledLayout c b).sweeps.length → ℕ} {n : Fin (compiledLayout c b).sweeps.length → S12.Address}
  {t u : Fin (compiledLayout c b).sweeps.length → MosaicTime} {f h : Fin (compiledLayout c b).sweeps.length → ℕ → ℕ} {K : S12.Address → ℕ → ℕ → ℕ} {σ : S12.Address → ℕ → ℝ≥0}

/-- Child m of the caller of sweep r is born in its window. -/
def In (q : Fin (compiledLayout c b).sweeps.length → Spot) (σ : S12.Address → ℕ → ℝ≥0) (r : Fin (compiledLayout c b).sweeps.length) (m : ℕ) : Prop :=
  (q r).2.1 < σ (q r).1 m ∧ σ (q r).1 m < (q r).2.2

/-- From some size on a child of a sweep is one of its operations. -/
theorem event_ev (R : Ready x c z) (T : Steps x z.1 K σ) (Q : Table x c b z q i n t u f h) {r : Fin (compiledLayout c b).sweeps.length} {m : ℕ} (hm : In q σ r m) :
    ∀ᶠ j in atTop, ∃ C e, finiteCaller (x.primary.finite j z.1) (child (q r).1 m) = some (detachedCaller (x.primary.finite j z.1).2.1 C e) ∧ 0 < e.child.filling.1 ∧
      e ∈ (readMosaicPiece (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 (i r) (.sweep (n r) (t r) (u r))).events := by
  obtain ⟨B, hB, hs⟩ := seen_ev R.fit R.good T (q r).1 (half_pos (T.pos (q r).1 m))
  filter_upwards [hs, Q.ev, right_ev R.fit T (Q.first r) m, left_ev R.fit T (Q.last r) m] with j ⟨C, H⟩ ev w1 w2
  obtain ⟨e, e1, e3, e2, -⟩ := H.kid m (hB m (half_lt_self (T.pos _ _)))
  have e1 : (requestTrace (x.primary.finite j z.1) (q r).1)[K (q r).1 m j]? = some e := by
    simp only [requestTrace, H.call]; exact e1
  obtain ⟨-, a1, a2, a3, -⟩ := ev r
  exact ⟨C, e, e3, e2, List.mem_of_getElem? (mem_window (i := i r) (by rw [a1]; exact w1.2 hm.1) (by rw [a2]; exact w2.2 hm.2) a3 e1)⟩

/-- **Nested children belong to one sweep.** -/
theorem nested (R : Ready x c z) (T : Steps x z.1 K σ) (Q : Table x c b z q i n t u f h) {r r' : Fin (compiledLayout c b).sweeps.length} {m m' : ℕ} (hm : In q σ r m) (hm' : In q σ r' m')
    {s : Bool} {l e : List ℕ} (h1 : child (q r).1 m = sideAddress s l) (h2 : child (q r').1 m' = sideAddress s (l ++ e)) : r = r' := by
  obtain ⟨j, hj, ⟨C, a, g1, -, g3⟩, C', a', g4, g5, g6⟩ := (R.real.and ((event_ev R T Q hm).and (event_ev R T Q hm'))).exists
  refine Q.inj (nested_sweep hj (Q.req r) (Q.req r') g3 g6 ?_ g5)
  rw [h1] at g1
  rw [h2] at g4
  have := range_below g1 g4
  rwa [P505.detachedCaller_disk, P505.detachedCaller_disk] at this

/-- **A child of sweep r whose cell lies in the place of sweep r'.** -/
theorem own_of_sub (R : Ready x c z) (O : P2111.Ok x z.1) (T : Steps x z.1 K σ) (Q : Table x c b z q i n t u f h) {r r' : Fin (compiledLayout c b).sweeps.length} {m : ℕ} (hm : In q σ r m)
    (hs : P598.core .marks (surfaceInput x z.1) (child (q r).1 m) ⊆ span (surfaceInput x z.1) (q r').1 (q r').2.1 (q r').2.2) : r = r' := by
  obtain ⟨s, l, hl⟩ : ∃ s l, (q r).1 = sideAddress s l := ⟨_, _, (P661.sideAddress_sideOf _).symm⟩
  obtain ⟨s', l', hl'⟩ : ∃ s l, (q r').1 = sideAddress s l := ⟨_, _, (P661.sideAddress_sideOf _).symm⟩
  have h1 : rawCore (surfaceInput x z.1) (sideAddress s (l ++ [m])) ⊆
      closure (⋃ i ∈ {i | ∃ k τ, P598.BornAt (surfaceInput x z.1) (q r').1 i k τ ∧ (q r').2.1 < τ ∧ τ < (q r').2.2}, rawCore (surfaceInput x z.1) (sideAddress s' (l' ++ [i]))) := by
    refine (image_subset_image_iff (P2078.Φ x z.1).injective).1 ?_
    rw [(P2078.Φ x z.1).image_closure, image_iUnion₂]
    have h2 := hs
    rw [P2078.core_chart, hl, P1479.child_address] at h2
    refine h2.trans (closure_mono (iUnion₂_mono fun i _ => ?_))
    rw [P2078.core_chart, P2066.kid_child, hl', P1479.child_address]
  obtain ⟨rfl, e, m', ⟨k, τ, hb, hτ⟩, h3⟩ := P2080.cover O h1
  obtain rfl := (T.born R.fit).1 ⟨k, hb⟩
  have g : child (q r).1 m = sideAddress s' (l ++ [m]) := by rw [hl, P1479.child_address]
  have g' : child (q r').1 m' = sideAddress s' (l' ++ [m']) := by rw [hl', P1479.child_address]
  have h4 : l ++ [m] <+: l ++ [m] ++ e := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix h3 h4 with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact (nested R T Q hτ hm g' (by rw [g, hw])).symm
  · exact nested R T Q hm hτ g (by rw [g', hw])

end CriticalFK.P2198

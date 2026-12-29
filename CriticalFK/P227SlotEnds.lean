import CriticalFK.P227SlotRead

/-! P227: the ends of the chosen target interval of a marker are the ends of its gap. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

variable {M : Set Sph} {d : DepthReader} {w : ComparisonSample} {s n : ℕ}

theorem interval_mass {ν : Measure ℂ} (h : P228.CircleGood ν) {x : ℂ} (hx : x ∈ S04.boundaryCircle) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : ν {z | a < S04.turn x z ∧ S04.turn x z < b} ≠ 0 := by
  let K : Set ℂ := S04.circleFrom x '' (Icc 0 a ∪ Icc b 1)
  have hK : IsClosed K :=
    ((isCompact_Icc.union isCompact_Icc).image (P91.continuous_circleFrom _)).isClosed
  let c := (a + b) / 2
  have hc : S04.circleFrom x c ∈ Kᶜ ∩ S04.boundaryCircle := by
    refine ⟨?_, P91.circleFrom_mem hx _⟩
    rintro ⟨u, hu, he⟩
    have hcI : c ∈ Ico (0 : ℝ) 1 := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
    rcases hu with hu | hu
    · have := P91.circleFrom_inj hx ⟨hu.1, by linarith [hu.2]⟩ hcI he
      simp only [c] at this; linarith [hu.2]
    · rcases hu.2.lt_or_eq with h1 | h1
      · have := P91.circleFrom_inj hx ⟨by linarith [hu.1], h1⟩ hcI he
        simp only [c] at this; linarith [hu.1]
      · rw [h1, P91.circleFrom_one] at he
        have := P91.circleFrom_inj hx ⟨le_rfl, one_pos⟩ hcI
          ((P91.circleFrom_zero x).trans he)
        simp only [c] at this; linarith
  intro h0
  refine (h.2.2 _ hK.isOpen_compl ⟨_, hc⟩).ne' (measure_mono_null (t := {z | a < S04.turn x z ∧ S04.turn x z < b} ∪ S04.boundaryCircleᶜ) (fun z hz => ?_)
    (measure_union_null h0 h.1))
  by_cases hzc : z ∈ S04.boundaryCircle
  · have ht := P91.turn_mem x z
    have hce := P91.circleFrom_turn hx hzc
    exact Or.inl ⟨not_le.1 fun hh => hz ⟨_, Or.inl ⟨ht.1, hh⟩, hce⟩, not_le.1 fun hh => hz ⟨_, Or.inr ⟨hh, ht.2.le⟩, hce⟩⟩
  · exact Or.inr hzc

theorem interval_unique {ν : Measure ℂ} (h : P228.CircleGood ν) {x : ℂ} (hx : x ∈ S04.boundaryCircle) {l r l' r' : ℝ} (h0 : 0 ≤ l) (h1 : l < r) (h2 : r ≤ 1)
    (h0' : 0 ≤ l') (h1' : l' < r') (h2' : r' ≤ 1)
    (he : ∀ᵐ z ∂ν, (l < S04.turn x z ∧ S04.turn x z < r) ↔ (l' < S04.turn x z ∧ S04.turn x z < r')) : l = l' ∧ r = r' := by
  have key : ∀ {l r l' r' : ℝ}, 0 ≤ l → l < r → r ≤ 1 → 0 ≤ l' → l' < r' → r' ≤ 1 →
      (∀ᵐ z ∂ν, (l < S04.turn x z ∧ S04.turn x z < r) → (l' < S04.turn x z ∧ S04.turn x z < r')) → l' ≤ l ∧ r ≤ r' := by
    intro l r l' r' h0 h1 h2 h0' h1' h2' he
    constructor
    · by_contra hh
      rw [not_le] at hh
      refine interval_mass h hx h0 (b := min r l') (lt_min h1 hh) ((min_le_left _ _).trans h2) (measure_mono_null (fun z hz => ?_) he)
      exact fun hi => absurd (hi ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩).1 (not_lt.2 (hz.2.le.trans (min_le_right _ _)))
    · by_contra hh
      rw [not_le] at hh
      refine interval_mass h hx (a := max l r') (b := r) (h0.trans (le_max_left _ _)) (max_lt h1 hh) h2 (measure_mono_null (fun z hz => ?_) he)
      exact fun hi => absurd (hi ⟨(le_max_left _ _).trans_lt hz.1, hz.2⟩).2 (not_lt.2 ((le_max_right _ _).trans hz.1.le))
  obtain ⟨a1, a2⟩ := key h0 h1 h2 h0' h1' h2' (he.mono fun z hz => hz.1)
  obtain ⟨b1, b2⟩ := key h0' h1' h2' h0 h1 h2 (he.mono fun z hz => hz.2)
  exact ⟨le_antisymm b1 a1, le_antisymm a2 b2⟩

variable {K : Set Sph} {V U : Window} {A : List DirectedPortion} {W O : Set Sph}

theorem slot_turn (H : SlotOK M d w s n) {y : ℂ} (hy : ‖y‖ = 1) : (slotFan M d w s n).T ((w.1.quantum s n).sphereMap (pt y)) = S04.turn (w.2 s n).1 y :=
  congrArg (S04.turn (w.2 s n).1) (slot_back H y hy)

theorem used_marked (H : One (slotFan M d w s n) (tests w s n) A W O) {a : Curve} (ha : a ∈ A) :
    Used (slotFan M d w s n) (tests w s n) a ↔ Marked (slotFan M d w s n) a ∧ Fwd (slotFan M d w s n) a := by
  constructor
  · rintro ⟨q, hq, hu⟩
    exact ⟨⟨q, H.sub hq, uses_mem hu⟩, ((uses_fwd H ha (H.sub hq)).1 hu).2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨q, hq, hm⟩ := marked_test H ha h1
    exact ⟨q, hq, h2 q (H.sub hq) hm⟩

/-- The chosen interval of a marker is its gap; a marker which no test path runs through has none. -/
theorem slot_interval (H : SlotOK M d w s n) (h1 : One (slotFan M d w s n) (tests w s n) A W O) {a : Curve} (ha : a ∈ A) {I : TargetInterval ℂ}
    (hI : AnchorIntervalSpec d w s n a I) : Used (slotFan M d w s n) (tests w s n) a ∧
      (w.1.quantum s n).embed I.left = (slotFan M d w s n).pos (gapOf (slotFan M d w s n) (tests w s n) a).1 ∧
      (w.1.quantum s n).embed I.right = (slotFan M d w s n).pos (gapOf (slotFan M d w s n) (tests w s n) a).2 := by
  obtain ⟨i1, i2, i3, i4, -, -⟩ := hI
  have hx : (w.2 s n).1 ∈ S04.boundaryCircle := H.disc.dense.1.1
  have hy : ∀ᵐ y ∂P227.rim (w.1.quantum s n), (UsesAnchor ((slotFan M d w s n).P ((w.1.quantum s n).sphereMap (pt y))) a ↔ y ∈ I.carrier (S04.turn (w.2 s n).1)) ∧
      (w.1.quantum s n).sphereMap (pt y) ∈ (slotFan M d w s n).Y ∧ ‖y‖ = 1 := by
    filter_upwards [i4, H.most] with y h2 h3
    have hY : (w.1.quantum s n).sphereMap (pt y) ∈ (slotFan M d w s n).Y := ⟨⟨y, h3.1, rfl⟩, h3.2⟩
    refine ⟨?_, hY, (good_ends H h3.1).2.1⟩
    rw [slot_path H hY]; exact h2
  have hu : Used (slotFan M d w s n) (tests w s n) a := by
    by_contra hn
    refine interval_mass H.rim hx (P91.turn_mem _ _).1 i3 (P91.turn_mem _ _).2.le (measure_mono_null (fun y hyI => ?_) hy)
    rintro ⟨k1, k2, -⟩
    have := (uses_fwd h1 ha k2).1 (k1.2 hyI)
    exact hn ((used_marked h1 ha).2 ⟨⟨_, k2, this.1⟩, this.2⟩)
  obtain ⟨hm, hf⟩ := (used_marked h1 ha).1 hu
  have G := gapOf_spec h1 ha hm
  refine ⟨hu, ?_⟩
  obtain ⟨e1, e2⟩ := interval_unique H.rim hx G.1 G.2.1 G.2.2.1.le (P91.turn_mem _ _).1 i3 (P91.turn_mem _ _).2.le (hy.mono fun y hy => by
    obtain ⟨k1, k2, k3⟩ := hy
    rw [uses_fwd h1 ha k2, G.2.2.2.1 _ k2, slot_turn H k3] at k1
    exact ⟨fun h => k1.1 ⟨h, hf⟩, fun h => (k1.2 h).1⟩)
  rw [e1, e2]
  have back : ∀ z ∈ S04.boundaryCircle, (w.1.quantum s n).embed z = (slotFan M d w s n).pos (S04.turn (w.2 s n).1 z) := fun z hz => by
    show _ = (w.1.quantum s n).sphereMap (pt (S04.circleFrom (w.2 s n).1 (S04.turn (w.2 s n).1 z)))
    rw [P91.circleFrom_turn hx hz]; rfl
  exact ⟨back _ i1, back _ i2⟩

theorem code_end (q : QuantumChart) (x z : ℂ) : codeIntervalEnd q V [] x z = endAt V (q.embed z) := rfl

theorem read_ends (H : SlotOK M d w s n) (h1 : One (slotFan M d w s n) (tests w s n) A W O)
    (hex : ∀ a ∈ A, Used (slotFan M d w s n) (tests w s n) a → ∃ I, AnchorIntervalSpec d w s n a I) (j : ℕ) :
    (jointIntervalRecord d w s n K V U A []).endpoints j = (A.attach[j]?).bind fun a =>
      if (kap4 (slotFan M d w s n) (tests w s n) (anchorRepresentative d w s n) A O a).1 then some (kap5 (slotFan M d w s n) (tests w s n) A V a) else none := by
  show ((A[j]?).bind (anchorInterval d w s n)).map _ = _
  by_cases hj : j < A.length
  · have ha : A[j] ∈ A := List.getElem_mem hj
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by rwa [List.length_attach]), List.getElem_attach]
    show (anchorInterval d w s n A[j]).map _ = if Used _ _ A[j] then _ else none
    unfold anchorInterval
    by_cases hu : Used (slotFan M d w s n) (tests w s n) A[j]
    · have h2 := hex _ ha hu
      obtain ⟨-, e1, e2⟩ := slot_interval H h1 ha h2.choose_spec
      rw [dite_eq_left h2, ite_eq_left hu, Option.map_some, code_end, code_end, e1, e2]
      unfold kap5
      rw [ite_eq_left ((used_marked h1 ha).1 hu).1]
    · rw [ite_eq_right hu, dite_eq_right (fun hh => hu (slot_interval H h1 ha hh.choose_spec).1)]
      rfl
  · rw [List.getElem?_eq_none (not_lt.1 hj), List.getElem?_eq_none (by rw [List.length_attach]; exact not_lt.1 hj)]
    rfl

end CriticalFK.P227
#print axioms CriticalFK.P227.slot_interval
#print axioms CriticalFK.P227.read_ends

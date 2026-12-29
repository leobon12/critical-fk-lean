import CriticalFK.P1646Rank
import CriticalFK.P865Central
import CriticalFK.P1312Ports
import CriticalFK.P872Geometry

/-! P1646: the central ring and the ring of a step are rings in the sense of `P1646.Ring`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1646
open I01 S03 P872

theorem count_ct (w : List Bool) (m : ℕ) : (w.take m).count true = P490.ct w true m :=
  List.countP_eq_length_filter

theorem number_true {w : List Bool} (i : Fin w.length) (h : w[i] = true) :
    (w.take (i.val + 1)).count true - 1 = P490.ct w true i.val := by
  rw [count_ct, P490.ct_succ, ite_eq_left h]; rfl

theorem number_mono (w : List Bool) {i j : ℕ} (h : i ≤ j) :
    (w.take (i + 1)).count true - 1 ≤ (w.take (j + 1)).count true - 1 := by
  rw [count_ct, count_ct]
  exact Nat.sub_le_sub_right (P490.ct_mono w true (by omega)) 1

theorem number_lt (w : List Bool) (i : ℕ) (h : 0 < P490.ct w true w.length) :
    (w.take i).count true - 1 < P490.ct w true w.length := by
  have := (List.take_sublist i w).count_le true
  rw [← List.take_length (l := w), List.take_take, count_ct] at this
  rw [← count_ct, List.take_length] at h ⊢
  have := (List.take_sublist i w).count_le true
  omega

/-- A boundary label. -/
theorem label_get {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) {i : ℕ} (hi : i < D.filling.1) :
    (boundaryDart D.filling.2 i).map (sideNumber ∘ D.dart) = some (D.boundary[i]?.getD 0) := by
  rw [P656.boundary_get D hi, P656.slotDart_spec D (by omega) i]; rfl

section central
variable {k l : ℕ} (w : RingWord k l)

theorem ct_card (b : Bool) : ∀ m ≤ k + l, P490.ct (List.ofFn w.val) b m =
    (Finset.univ.filter fun j : Fin (k+l) => j.val < m ∧ w.val j = b).card := by
  intro m
  induction m with
  | zero => intro _; simp [P490.ct_zero]
  | succ m ih =>
    intro hm
    have h1 := P490.ct_succ b (⟨m, by simpa using hm⟩ : Fin (List.ofFn w.val).length)
    simp only [Fin.getElem_fin, List.getElem_ofFn] at h1
    rw [h1, ih (by omega)]
    have h2 : (Finset.univ.filter fun j : Fin (k+l) => j.val < m + 1 ∧ w.val j = b) =
        (Finset.univ.filter fun j : Fin (k+l) => j.val < m ∧ w.val j = b) ∪
          (Finset.univ.filter fun j : Fin (k+l) => j.val = m ∧ w.val j = b) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ← or_and_right]
      exact and_congr_left fun _ => by omega
    have h3 : (Finset.univ.filter fun j : Fin (k+l) => j.val = m ∧ w.val j = b).card =
        if w.val ⟨m, hm⟩ = b then 1 else 0 := by
      split_ifs with h
      · rw [Finset.card_eq_one]
        refine ⟨⟨m, hm⟩, ?_⟩
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        exact ⟨fun h => h.1, fun h' => ⟨h', by rw [show j = ⟨m, hm⟩ from Fin.ext h']; exact h⟩⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro j - ⟨h', h2⟩
        exact h (by rw [← h2, show (⟨m, hm⟩ : Fin (k+l)) = j from Fin.ext h'.symm])
    rw [h2, Finset.card_union_of_disjoint, h3]
    refine Finset.disjoint_left.2 fun j h h' => ?_
    have := (Finset.mem_filter.1 h).2.1
    have := (Finset.mem_filter.1 h').2.1
    omega

theorem rank_ct (i : Fin (k+l)) (b : Bool) : wordRank w i b = P490.ct (List.ofFn w.val) b i.val :=
  (ct_card w b i.val i.isLt.le).symm

theorem ct_all : P490.ct (List.ofFn w.val) true (List.ofFn w.val).length = k ∧
    P490.ct (List.ofFn w.val) false (List.ofFn w.val).length = l := by
  have h1 : P490.ct (List.ofFn w.val) true (List.ofFn w.val).length = k := by
    rw [← count_ct, List.take_length, count_word]
  have h2 : ∀ v : List Bool, ∀ m ≤ v.length, P490.ct v true m + P490.ct v false m = m := by
    intro v m
    induction m with
    | zero => simp [P490.ct_zero]
    | succ m ih =>
      intro hm
      have h3 := P490.ct_succ true (⟨m, hm⟩ : Fin v.length)
      have h4 := P490.ct_succ false (⟨m, hm⟩ : Fin v.length)
      have h5 := ih (by omega)
      simp only at h3 h4
      rw [h3, h4]
      cases h : v[(⟨m, hm⟩ : Fin v.length)] <;> simp <;> omega
  have h3 := h2 (List.ofFn w.val) _ le_rfl
  rw [h1, List.length_ofFn] at h3
  refine ⟨h1, ?_⟩
  rw [List.length_ofFn]; omega

theorem ranks_word (b : Bool) : Ranks w.val b (fun i => wordRank w i b) (if b then k else l) := by
  have H := ranks_ct (List.ofFn w.val) b
  have e : P490.ct (List.ofFn w.val) b (List.ofFn w.val).length = if b then k else l := by
    cases b
    · exact (ct_all w).2
    · exact (ct_all w).1
  rw [e] at H
  have hl : (List.ofFn w.val).length = k + l := List.length_ofFn
  have hw (i : Fin (k+l)) : (List.ofFn w.val)[Fin.cast hl.symm i] = w.val i := by simp
  refine ⟨fun i hi => ?_, fun i j hi hj hij => ?_, fun c hc => ?_⟩
  · rw [rank_ct]; exact H.lt (Fin.cast hl.symm i) ((hw i).trans hi)
  · rw [rank_ct, rank_ct]
    exact H.mono (Fin.cast hl.symm i) (Fin.cast hl.symm j) ((hw i).trans hi) ((hw j).trans hj) hij
  · obtain ⟨i, hi, h⟩ := H.surj c hc
    exact ⟨Fin.cast hl i, (hw (Fin.cast hl i)).symm.trans hi, by rw [rank_ct]; exact h⟩
end central

/-- **The central ring.** -/
theorem central_ring {x : PalmSample} {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    Ring (centralPanel x) false (palmBlue x) (palmRed x) (fun r => pair.1.boundary[r]?.getD 0)
      (fun r => pair.2.boundary[(palmRed x - r) % palmRed x]?.getD 0) := by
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
    have hpanel : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x,
        (fun i => ((List.ofFn c.1.val).take (i.val+1)).count true - 1),
        (fun i => crossedFlag (h.choose.symm (.inr (i,c.1.val i)))),
        (fun i => (ringBase c.1 c.2.1 c.2.2 i).map (fun a => sideNumber (h.choose.symm a))),
        c.1.val⟩ := by
      unfold centralPanel palmBlue palmRed
      dsimp only
      rw [hq]
      exact dite_eq_left h
    suffices key : ∀ r : RingPanel (ST1.representative x.2.1.1.1), r = centralPanel x → Ring r false (palmBlue x) (palmRed x)
        (fun r => (EmbeddedDisk.boundary (M := ST1.representative (markedLoop x).map)
          ⟨⟨palmBlue x, c.2.1⟩, fun a => h.choose.symm (.inl (.inl a)), (markedLoop x).start, true⟩)[r]?.getD 0)
        (fun r => (EmbeddedDisk.boundary (M := ST1.representative (markedLoop x).map)
          ⟨⟨palmRed x, c.2.2⟩, fun a => h.choose.symm (.inl (.inr a)), (markedLoop x).start, false⟩)[(palmRed x - r) %
            palmRed x]?.getD 0) from key _ rfl
    intro r hr
    rw [hpanel] at hr
    subst hr
    have R1 : Ranks c.1.val true (fun i => wordRank c.1 i true) (palmBlue x) := ranks_word c.1 true
    have R2 : Ranks c.1.val false (fun i => wordRank c.1 i false) (palmRed x) := ranks_word c.1 false
    refine ⟨_, _, R1, R2, fun i hi => ?_, fun i j hij => ?_, fun i hk => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · have hl : (List.ofFn c.1.val).length = palmBlue x + palmRed x := List.length_ofFn
      have h1 := number_true (w := List.ofFn c.1.val) (Fin.cast hl.symm i) (by
        change (List.ofFn c.1.val)[i.val]'_ = true
        rw [List.getElem_ofFn]; exact hi)
      exact h1.trans (rank_ct c.1 i true).symm
    · exact number_mono _ hij
    · have h1 : P490.ct (List.ofFn c.1.val) true (List.ofFn c.1.val).length = palmBlue x := (ct_all c.1).1
      have h2 := number_lt (List.ofFn c.1.val) (i.val + 1) (by rw [h1]; exact hk)
      rw [h1] at h2; exact h2
    · replace hi : c.1.val i = true := hi
      have e : ringBase c.1 c.2.1 c.2.2 i = (boundaryDart c.2.1 (wordRank c.1 i true)).map (Sum.inl ∘ Sum.inl) :=
        ite_eq_left hi
      dsimp only
      rw [e, Option.map_map]
      exact label_get (M := ST1.representative (markedLoop x).map) ⟨⟨palmBlue x, c.2.1⟩, fun a => h.choose.symm (.inl (.inl a)),
        (markedLoop x).start, true⟩ (R1.lt i hi)
    · replace hi : c.1.val i = false := hi
      have e : ringBase c.1 c.2.1 c.2.2 i = (boundaryDart c.2.2 ((palmRed x - wordRank c.1 i false) % palmRed x)).map
          (Sum.inl ∘ Sum.inr) := ite_eq_right (by rw [hi]; simp)
      dsimp only
      rw [e, Option.map_map]
      exact label_get (M := ST1.representative (markedLoop x).map) ⟨⟨palmRed x, c.2.2⟩, fun a => h.choose.symm (.inl (.inr a)),
        (markedLoop x).start, false⟩ (Nat.mod_lt _ (Nat.zero_lt_of_lt (R2.lt i hi)))

theorem central_places : P965.CentralPlaces := by
  intro x pair hp
  have H := central_ring hp
  refine ⟨fun lo hi h1 h2 => ⟨?_, ?_⟩, H.before_all⟩
  · exact H.outer h1 h2
  · exact H.inner lo hi

end CriticalFK.P1646

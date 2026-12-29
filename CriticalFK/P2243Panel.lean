import CriticalFK.P2243Text
import CriticalFK.P1596Runs
import CriticalFK.P2128Data

/-! P2243, Way B: the head of the central panel is the head of the ring word of the code; it is at most the first run. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2243
open I01 S03 P659 P1596

/-- Length of the longest beginning with the property p. -/
theorem lead_card {n : ℕ} (p : Fin n → Bool) : ((List.finRange n).takeWhile p).length = (Finset.univ.filter fun i : Fin n => ∀ j ≤ i, p j = true).card := by
  set t := ((List.finRange n).takeWhile p).length with ht
  have htn : t ≤ n := by simpa using (List.takeWhile_prefix (l := List.finRange n) p).length_le
  have hget : ∀ j (hj : j < t), p ⟨j, hj.trans_le htn⟩ = true := by
    intro j hj
    have h1 : ((List.finRange n).takeWhile p)[j] ∈ (List.finRange n).takeWhile p := List.getElem_mem hj
    have h2 := List.mem_takeWhile_imp h1
    rw [(List.takeWhile_prefix (l := List.finRange n) p).getElem hj] at h2
    simpa using h2
  have hend : ∀ h : t < n, p ⟨t, h⟩ ≠ true := by
    intro h h1
    have e := List.takeWhile_append_dropWhile (p := p) (l := List.finRange n)
    have hne : (List.finRange n).dropWhile p ≠ [] := by
      intro h0
      have := congrArg List.length e
      rw [h0, List.append_nil, List.length_finRange] at this
      omega
    have h2 := List.head_dropWhile_not p hne
    have h3 : ((List.finRange n).dropWhile p).head hne = ⟨t, h⟩ := by
      have h4 := congrArg (fun l => l[t]?) e
      simp only [List.getElem?_append_right ht.symm.le] at h4
      rw [← ht, Nat.sub_self] at h4
      rw [← List.getElem_zero (List.length_pos_iff.2 hne)]
      rw [List.getElem?_eq_getElem (List.length_pos_iff.2 hne), List.getElem?_eq_getElem (by simpa using h)] at h4
      simpa using h4
    rw [h3, h1] at h2
    cases h2
  have e : (Finset.univ.filter fun i : Fin n => ∀ j ≤ i, p j = true) = Finset.univ.filter fun i : Fin n => i.val < t := by
    refine Finset.filter_congr fun i _ => ⟨fun h => ?_, fun h j hj => hget j.val (lt_of_le_of_lt hj h)⟩
    by_contra hn
    have h1 : t < n := lt_of_le_of_lt (not_lt.1 hn) i.isLt
    exact hend h1 (h ⟨t, h1⟩ (not_lt.1 hn))
  rw [e, Fin.card_filter_val_lt, min_eq_right htn]

theorem blues_zero {k l : ℕ} (w : RingWord k l) (i : Fin (k+l)) : blues w i = 0 ↔ ∀ j ≤ i, (!w.1 j) = true := by
  unfold blues
  rw [List.count_eq_zero]
  constructor
  · intro h j hj
    by_contra hn
    refine h (List.mem_iff_getElem.2 ⟨j.val, ?_, ?_⟩)
    · rw [List.length_take, List.length_ofFn]
      exact lt_min (Nat.lt_succ_of_le hj) j.isLt
    · rw [List.getElem_take, List.getElem_ofFn]
      simpa using hn
  · intro h hm
    obtain ⟨j, h1, h2⟩ := List.mem_iff_getElem.1 hm
    rw [List.length_take, List.length_ofFn] at h1
    rw [List.getElem_take, List.getElem_ofFn] at h2
    have h3 := h ⟨j, h1.trans_le (min_le_right _ _)⟩ (Nat.lt_succ_iff.1 (h1.trans_le (min_le_left _ _)))
    rw [h2] at h3
    cases h3

theorem word_lead {k l : ℕ} (w : RingWord k l) : ((List.finRange (k+l)).takeWhile fun i => !w.1 i).length = wordHead w := by
  rw [lead_card, wordHead]
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  exact (blues_zero w i).symm

theorem panel_head (x : PalmSample) (hb : x.2.2.2 = false) : panelHead x = wordHead (readCode x).2.1 := by
  have hr := P505.ring_law
  obtain ⟨q, hq'⟩ : ∃ q : RingWord (palmBlue x) (palmRed x) × (Disk (palmBlue x) × Disk (palmRed x)),
      selectedCut (markedLoop x) (palmBlue x) (palmRed x) = some q :=
    P85.selected_exists hr (m := markedLoop x) hb rfl rfl
  have hex : ∃ e, RingInOriginal (markedLoop x) q.1 q.2.1 q.2.2 e :=
    P505.ringInOriginal_of_cut (P85.selected_spec hq')
  have hp : (⟨(centralPanel x).length, (centralPanel x).outerBase⟩ : Σ n, Fin n → Bool) =
      ⟨palmBlue x + palmRed x, q.1.1⟩ := by
    unfold centralPanel
    dsimp only
    rw [hq']
    dsimp only
    exact congrArg (fun r : RingPanel (ST1.representative x.2.1.1.1) => (⟨r.length, r.outerBase⟩ : Σ n, Fin n → Bool))
      (dite_eq_left hex)
  have h1 : panelHead x = wordHead q.1 := by
    rw [← word_lead]
    exact congrArg (fun p : Σ n, Fin n → Bool => ((List.finRange p.1).takeWhile fun i => !p.2 i).length) hp
  rw [h1, readCode_of_selected hq']

/-- **The head is at most the first run.** -/
theorem panel_le (x : PalmSample) (hb : x.2.2.2 = false) (hk : 0 < palmBlue x) : panelHead x ≤ P2128.size (centralPanel x) 0 - 1 := by
  obtain ⟨h1, h2⟩ := central_runs P505.ring_law x hb
  have h3 : 0 < (readCode x).1.1 := by rw [h2]; exact hk
  have h4 := head_le (readCode x).2.1 h3
  rw [← h1, ← panel_head x hb] at h4
  refine h4.trans (le_of_eq ?_)
  unfold P1302.centralRuns P2128.size
  obtain ⟨n, hn⟩ : ∃ n, palmBlue x = n + 1 := ⟨palmBlue x - 1, by omega⟩
  rw [hn, List.range_succ_eq_map]
  rfl

end CriticalFK.P2243

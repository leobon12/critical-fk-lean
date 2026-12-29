import CriticalFK.P1176

/-! P1728: the central panel read by the ring word, and the number of letters of a slice. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1728
open ST1 S03 I01 P1176

theorem cnt_all {N : ℕ} (w : Fin N → Bool) : (Finset.univ.filter fun i => w i = true).card = cnt w N := by
  unfold cnt; congr 1; ext i; simp

/-- The central panel in terms of the ring word. -/
theorem panel_reads {z : PalmSample} (hb : z.2.2.2 = false) (hc : ∃ pair, embeddedCut (markedLoop z) = some pair) :
    ∃ (w : Fin (palmBlue z + palmRed z) → Bool) (f : Fin (palmBlue z + palmRed z) → Bool → ST1.Flag (ST4.size z.1)),
      Reads (representative z.2.1.1.1) w f ∧ (∀ i, i.val = 0 → f i true = z.2.2) ∧ (∀ i j b, f i b = f j b → i = j) ∧
      cnt w (palmBlue z + palmRed z) = palmBlue z ∧ (centralPanel z).length = palmBlue z + palmRed z ∧
      ∀ (i : Fin (centralPanel z).length) (i' : Fin (palmBlue z + palmRed z)), i.val = i'.val →
        (centralPanel z).baseIndex i = cnt w (i'.val + 1) - 1 ∧ (centralPanel z).flag i = some (f i' (w i')) := by
  obtain ⟨pair, hp⟩ := hc
  unfold embeddedCut at hp
  obtain ⟨q, hq, hp⟩ := Option.bind_eq_some_iff.mp hp
  split_ifs at hp with hex
  obtain ⟨c1, c2, c3, c4⟩ := hex.choose_spec
  obtain ⟨g, g1, g2, g3⟩ := reads_of (representative z.2.1.1.1) hex.choose hb c1 c2 c3 c4
  have e : centralPanel z = ⟨palmBlue z + palmRed z, palmBlue z, (fun i => ((List.ofFn q.1.val).take (i.val+1)).count true - 1),
      (fun i => crossedFlag (hex.choose.symm (.inr (i,q.1.val i)))),
      (fun i => (S03.ringBase q.1 q.2.1 q.2.2 i).map (fun a => sideNumber (hex.choose.symm a))), q.1.val⟩ := by
    unfold centralPanel
    dsimp only
    rw [show selectedCut (markedLoop z) (palmBlue z) (palmRed z) = some q from hq]
    exact dite_eq_left hex
  refine ⟨q.1.val, g, g2, g3, fun i j b h => ?_, ?_, congrArg RingPanel.length e, ?_⟩
  · have h1 := g1 i b
    rw [h, g1 j b] at h1
    exact (Prod.ext_iff.1 (Sum.inr.inj h1)).1.symm
  · exact (cnt_all q.1.val).symm.trans q.1.property
  · rw [e]
    intro i i' hi
    obtain rfl : i = i' := Fin.ext hi
    refine ⟨congrArg (· - 1) (cnt_take q.1.val (i.val + 1) i.isLt), ?_⟩
    exact congrArg crossedFlag ((Equiv.symm_apply_eq hex.choose).2 (g1 i (q.1.val i)).symm)

theorem cnt_mono {N : ℕ} (w : Fin N → Bool) {a b : ℕ} (h : a ≤ b) : cnt w a ≤ cnt w b :=
  Finset.card_le_card fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨hj.1.trans_le h, hj.2⟩

theorem filter_le {n a : ℕ} {p : Fin n → Bool} (h : ∀ i, p i = true → i.val < a) : ((List.finRange n).filter p).length ≤ a := by
  have h1 : (((List.finRange n).filter p).map Fin.val).Nodup := ((List.nodup_finRange n).filter p).map Fin.val_injective
  have h2 : ((List.finRange n).filter p).map Fin.val ⊆ List.range a := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (h i (List.mem_filter.1 hi).2)
  simpa using (List.subperm_of_subset h1 h2).length_le

theorem le_filter {n a : ℕ} (ha : a ≤ n) {p : Fin n → Bool} (h : ∀ i, i.val < a → p i = true) : a ≤ ((List.finRange n).filter p).length := by
  have h2 : List.range a ⊆ ((List.finRange n).filter p).map Fin.val := fun x hx => by
    have hx := List.mem_range.1 hx
    exact List.mem_map.2 ⟨⟨x, hx.trans_le ha⟩, List.mem_filter.2 ⟨List.mem_finRange _, h _ hx⟩, rfl⟩
  simpa using (List.subperm_of_subset List.nodup_range h2).length_le

/-- **The place of a letter is twice its base number**, when all slices are balanced. -/
theorem place_near {n K : ℕ} {g : Fin n → ℕ} (hg : ∀ i j, i.val ≤ j.val → g i ≤ g j) (hK : ∀ i, g i + 1 ≤ K) {E : ℝ}
    (h : ∀ lo hi : ℕ, lo ≤ hi → hi ≤ K →
      |(((List.finRange n).filter fun i => lo ≤ g i ∧ g i < hi).length : ℝ) - 2 * ((hi : ℝ) - lo)| < E) :
    |(n : ℝ) - 2 * K| < E ∧ ∀ i, |(i.val : ℝ) - 2 * g i| ≤ E + 2 := by
  constructor
  · have h1 := h 0 K (Nat.zero_le _) le_rfl
    have h2 : ((List.finRange n).filter fun i => 0 ≤ g i ∧ g i < K).length = n :=
      le_antisymm (filter_le fun i _ => i.isLt) (le_filter le_rfl fun i _ => decide_eq_true ⟨Nat.zero_le _, hK i⟩)
    rw [h2] at h1
    simpa using h1
  · intro i
    have a1 := (abs_lt.1 (h 0 (g i) (Nat.zero_le _) (by have := hK i; omega))).1
    have a2 := (abs_lt.1 (h 0 (g i + 1) (Nat.zero_le _) (hK i))).2
    have b1 : ((List.finRange n).filter fun j => 0 ≤ g j ∧ g j < g i).length ≤ i.val := filter_le fun j hj => by
      by_contra hn
      exact absurd (hg i j (not_lt.1 hn)) (not_le.2 (of_decide_eq_true hj).2)
    have b2 : i.val + 1 ≤ ((List.finRange n).filter fun j => 0 ≤ g j ∧ g j < g i + 1).length := le_filter i.isLt fun j hj =>
      decide_eq_true ⟨Nat.zero_le _, Nat.lt_succ_of_le (hg j i (Nat.le_of_lt_succ hj))⟩
    have b1' : (((List.finRange n).filter fun j => 0 ≤ g j ∧ g j < g i).length : ℝ) ≤ i.val := by exact_mod_cast b1
    have b2' : (i.val : ℝ) + 1 ≤ ((List.finRange n).filter fun j => 0 ≤ g j ∧ g j < g i + 1).length := by exact_mod_cast b2
    push_cast at a1 a2
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The base numbers of the central panel. -/
theorem panel_bases {z : PalmSample} (hb : z.2.2.2 = false) (hc : ∃ pair, embeddedCut (markedLoop z) = some pair) (hk : 0 < palmBlue z) :
    palmBlue z ≤ (centralPanel z).length ∧
    (∀ i j, i.val ≤ j.val → (centralPanel z).baseIndex i ≤ (centralPanel z).baseIndex j) ∧
    ∀ i, (centralPanel z).baseIndex i + 1 ≤ palmBlue z := by
  obtain ⟨w, f, -, -, -, h4, h5, h6⟩ := panel_reads hb hc
  have key := fun i : Fin (centralPanel z).length => (h6 i ⟨i.val, h5 ▸ i.isLt⟩ rfl).1
  refine ⟨by omega, fun i j hij => ?_, fun i => ?_⟩
  · rw [key, key]
    exact Nat.sub_le_sub_right (cnt_mono w (Nat.succ_le_succ hij)) 1
  · rw [key]
    have h7 : cnt w (i.val + 1) ≤ palmBlue z := (cnt_mono w (by have := i.isLt; omega)).trans h4.le
    dsimp only
    omega

end CriticalFK.P1728
#print axioms CriticalFK.P1728.place_near
#print axioms CriticalFK.P1728.panel_bases

import CriticalFK.P1311Slices

/-! P1311: the central ring. The triangles with base index in `[lo, hi)` are a stretch of its word. -/
noncomputable section
open Finset
open scoped Classical
namespace CriticalFK.P1311
open I01 S03

/-- Number of letters `true` among the first `i`. -/
def trues {N : ℕ} (w : Fin N → Bool) (i : ℕ) : ℕ := ((List.ofFn w).take i).count true

theorem trues_succ {N : ℕ} (w : Fin N → Bool) {i : ℕ} (hi : i < N) :
    trues w (i + 1) = trues w i + if w ⟨i, hi⟩ then 1 else 0 := by
  unfold trues
  rw [List.take_add_one, List.count_append]
  congr 1
  simp only [List.getElem?_ofFn, hi, dite_true]
  cases w ⟨i, hi⟩ <;> rfl

theorem trues_mono {N : ℕ} (w : Fin N → Bool) : Monotone (trues w) := fun _ _ h =>
  ((List.take_sublist_take_left h).count_le true)

theorem pre_trues {N : ℕ} (w : Fin N → Bool) : ∀ {m : ℕ}, m ≤ N → pre w m = 2 * (trues w m : ℤ) - m
  | 0, _ => by simp [pre, trues]
  | m + 1, h => by
    have h1 := pre_trues w (m := m) (by omega)
    unfold pre at h1 ⊢
    rw [sum_range_succ, h1, trues_succ w (by omega), dite_eq_left (show m < N by omega)]
    unfold sg
    split_ifs <;> push_cast <;> ring

/-- Where the triangles with base index `< s` end. -/
theorem exists_place {N k : ℕ} (w : Fin N → Bool) (hk : trues w N = k) {s : ℕ} (hs : s ≤ k) :
    ∃ p ≤ N, trues w p = s ∧ ∀ i < N, (trues w (i + 1) - 1 < s ↔ i < p) := by
  have hex : ∃ p, p = N ∨ s ≤ trues w (p + 1) - 1 := ⟨N, Or.inl rfl⟩
  set p := Nat.find hex with hp
  have hpN : p ≤ N := Nat.find_min' hex (Or.inl rfl)
  have hlow : ∀ i < p, trues w (i + 1) - 1 < s := fun i hi => by
    have := Nat.find_min hex hi
    push Not at this; exact this.2
  have hhigh : ∀ i, p ≤ i → i < N → s ≤ trues w (i + 1) - 1 := fun i h1 h2 => by
    rcases Nat.find_spec hex with h3 | h3
    · omega
    · exact h3.trans (Nat.sub_le_sub_right (trues_mono w (by omega)) 1)
  refine ⟨p, hpN, ?_, fun i hi => ⟨fun h => ?_, hlow i⟩⟩
  · have hup : trues w p ≤ s := by
      rcases Nat.eq_zero_or_pos p with h0 | h0
      · rw [h0]; simp [trues]
      · have := hlow (p - 1) (by omega)
        rw [show p - 1 + 1 = p by omega] at this; omega
    refine le_antisymm hup ?_
    rcases Nat.lt_or_ge p N with h1 | h1
    · have h2 := hhigh p le_rfl h1
      have h3 := trues_succ w h1
      rcases Nat.eq_zero_or_pos s with h4 | h4
      · omega
      · split_ifs at h3 <;> omega
    · rw [show p = N by omega, hk]; exact hs
  · by_contra hc
    exact absurd h (not_lt.2 (hhigh i (by omega) hi))

theorem count_place {N k : ℕ} (w : Fin N → Bool) (hk : trues w N = k) {lo hi : ℕ} (h1 : lo ≤ hi) (h2 : hi ≤ k) :
    ∃ p q, p ≤ q ∧ q ≤ N ∧ trues w p = lo ∧ trues w q = hi ∧
      ((List.finRange N).filter fun i => lo ≤ trues w (i.val + 1) - 1 ∧ trues w (i.val + 1) - 1 < hi).length = q - p := by
  obtain ⟨p, hp, e1, H1⟩ := exists_place w hk (h1.trans h2)
  obtain ⟨q, hq, e2, H2⟩ := exists_place w hk h2
  have hpq : p ≤ q := by
    by_contra hc
    have h3 := (H1 q (by omega)).2 (by omega)
    have h4 := mt (H2 q (by omega)).1 (lt_irrefl _)
    omega
  refine ⟨p, q, hpq, hq, e1, e2, ?_⟩
  have e3 : ((List.finRange N).filter fun i => lo ≤ trues w (i.val + 1) - 1 ∧ trues w (i.val + 1) - 1 < hi).length =
      (univ.filter fun i : Fin N => p ≤ i.val ∧ i.val < q).card := by
    rw [show (univ.filter fun i : Fin N => p ≤ i.val ∧ i.val < q) =
      univ.filter fun i : Fin N => lo ≤ trues w (i.val + 1) - 1 ∧ trues w (i.val + 1) - 1 < hi from filter_congr fun i _ => by
        rw [H2 i i.2, ← not_lt, ← not_lt (b := lo), H1 i i.2]]
    rfl
  rw [e3, ← Nat.card_Ico, ← card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
  exact ⟨fun ⟨a, h, e⟩ => e ▸ h, fun h => ⟨⟨i, by omega⟩, h, rfl⟩⟩

theorem trues_all {k l : ℕ} (w : RingWord k l) : trues w.val (k + l) = k := by
  have h : ∀ m (hm : m ≤ k + l), trues w.val m = (univ.filter fun i : Fin (k + l) => i.val < m ∧ w.val i = true).card := by
    intro m
    induction m with
    | zero => intro _; simp [trues]
    | succ m ih =>
      intro hm
      rw [trues_succ w.val (by omega), ih (by omega)]
      split_ifs with h
      · rw [show (univ.filter fun i : Fin (k + l) => i.val < m + 1 ∧ w.val i = true) =
          insert ⟨m, by omega⟩ (univ.filter fun i : Fin (k + l) => i.val < m ∧ w.val i = true) from ?_, card_insert_of_notMem (by simp)]
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        constructor
        · intro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | h3
          · exact Or.inr ⟨h3, h2⟩
          · exact Or.inl h3
        · rintro (h1 | ⟨h1, h2⟩)
          · refine ⟨by omega, ?_⟩
            rw [show i = ⟨m, by omega⟩ from Fin.ext h1]; exact h
          · exact ⟨by omega, h2⟩
      · rw [add_zero]
        congr 1
        ext i
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
        by_contra hc
        rw [show i = ⟨m, by omega⟩ from Fin.ext (by simp only; omega)] at h2
        exact h h2
  rw [h _ le_rfl]
  conv_rhs => rw [← w.2]
  congr 1
  ext i
  simp

theorem sliced_central {x : PalmSample} (hx : x.2.2.2 = false) {ε P : ℝ}
    (h : ¬ MapBad (ε * P / 2) x.2.1.1.1) : Sliced ε P x none := by
  intro lo hi h1 h2
  obtain ⟨q, hq⟩ := P85.selected_exists P660.ring_law (m := markedLoop x) hx rfl rfl
  have hex := P505.ringInOriginal_of_cut (P85.selected_spec hq)
  have e : centralCount x lo hi = ((List.finRange (palmBlue x + palmRed x)).filter fun i =>
      lo ≤ trues q.1.val (i.val + 1) - 1 ∧ trues q.1.val (i.val + 1) - 1 < hi).length := by
    have e1 : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x, fun i => trues q.1.val (i.val + 1) - 1,
        fun i => crossedFlag (hex.choose.symm (.inr (i, q.1.val i))),
        fun i => (ringBase q.1 q.2.1 q.2.2 i).map (fun a => sideNumber (hex.choose.symm a)), q.1.val⟩ := by
      unfold centralPanel
      dsimp only
      rw [show selectedCut (markedLoop x) (palmBlue x) (palmRed x) = some q from hq]
      exact dite_eq_left hex
    unfold centralCount
    rw [e1]
  obtain ⟨p, r, hpr, hr, e1, e2, e3⟩ := count_place q.1.val (trues_all q.1) h1 h2
  have good : ∀ m ≤ palmBlue x + palmRed x, |(pre q.1.val m : ℝ)| < ε * P / 2 := fun m hm => by
    by_contra hc
    exact h ⟨x.2.2, hx, q, hq, m, hm, not_lt.1 hc⟩
  have g1 := abs_lt.1 (good p (hpr.trans hr))
  have g2 := abs_lt.1 (good r hr)
  rw [pre_trues _ (hpr.trans hr), e1] at g1
  rw [pre_trues _ hr, e2] at g2
  rw [show centralCount x lo hi = r - p from e.trans e3, Nat.cast_sub hpr, abs_lt]
  push_cast at g1 g2 ⊢
  constructor <;> linarith [g1.1, g1.2, g2.1, g2.2]

end CriticalFK.P1311

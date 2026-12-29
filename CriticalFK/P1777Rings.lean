import CriticalFK.P1777Walk
import CriticalFK.P1311Central
import CriticalFK.P1189Sizes
import CriticalFK.P1335Defs

/-! P1777: if no ring word of the sphere takes a level often, then neither do the prefix discrepancies of the central ring and of the
rings of all callers. -/
noncomputable section
open Finset
open scoped Classical
namespace CriticalFK.P1777
open I01 S03 S08 S48 P656 P659 P487 P1311

/-- One ring word of the map, read from some start, takes a level at least `d` times. -/
def MapLev (d : ℝ) {n : ℕ+} (M : ST1.F n) : Prop :=
  ∃ t : ST1.Flag n, t.2 = false ∧ ∃ q, selectedCut ⟨M, (ST1.interfaceGraph (ST1.representative M).1.val (ST1.representative M).2).connectedComponentMk t, t, rfl⟩
      (bluePerimeter (ST1.representative M) ((ST1.interfaceGraph (ST1.representative M).1.val (ST1.representative M).2).connectedComponentMk t))
      (redPerimeter (ST1.representative M) ((ST1.interfaceGraph (ST1.representative M).1.val (ST1.representative M).2).connectedComponentMk t)) = some q ∧
    LevBad d q.1.val

/-- A closed strip is a prefix of a strip which starts at a flag with bit `false`, read forwards or backwards. -/
theorem whole {n : ℕ+} {M : ST1.Decorated n} {m : ℕ} {w : Fin m → Bool} {φ} (h : Strand M m w φ) (hl : 0 < m) :
    ∃ t : ST1.Flag n, t.2 = false ∧ ∀ (N : ℕ) (v : Fin N → Bool) (ψ) (hN : 0 < N), Strand M N v ψ → ψ ⟨0, hN⟩ = t →
      ∃ hle : m ≤ N, (∀ j (hj : j < m), v ⟨j, by omega⟩ = w ⟨j, hj⟩) ∨ ∀ j (hj : j < m), v ⟨j, by omega⟩ = !w ⟨m - 1 - j, by omega⟩ := by
  set a := φ ⟨0, hl⟩ with ha
  have hit : ∀ j (hj : j < m), φ ⟨j, hj⟩ = (turn M)^[j] a := fun j hj => by
    rw [ha, ← h.iterate 0 j (by omega)]; congr 1; ext; simp
  have hw : ∀ j (hj : j < m), w ⟨j, hj⟩ = letter M ((turn M)^[j] a) := fun j hj => by rw [← h.read, hit]
  have hne : ∀ p q, p < q → q < m → (turn M)^[p] a ≠ (turn M)^[q] a := fun p q h1 h2 h3 => by
    rw [← hit p (by omega), ← hit q h2] at h3
    have := congrArg Fin.val (h.inj h3)
    simp only at this; omega
  have hv : ∀ (N : ℕ) (v : Fin N → Bool) (ψ) (hN : 0 < N), Strand M N v ψ → ∀ j (hj : j < N),
      v ⟨j, hj⟩ = letter M ((turn M)^[j] (ψ ⟨0, hN⟩)) := fun N v ψ hN hs j hj => by
    rw [← hs.read, ← hs.iterate 0 j (by omega)]
    congr 2; ext; simp
  cases hb : a.2
  · refine ⟨a, hb, fun N v ψ hN hs h0 => ?_⟩
    have hle : m ≤ N := by
      by_contra hc
      have h1 := hs.period hN
      rw [h0] at h1
      exact hne 0 N hN (by omega) h1.symm
    exact ⟨hle, Or.inl fun j hj => by rw [hv N v ψ hN hs j (by omega), h0, hw]⟩
  · refine ⟨seam M ((turn M)^[m - 1] a), by rw [P70.seam_bit, iterate_bit, hb]; rfl, fun N v ψ hN hs h0 => ?_⟩
    have hle : m ≤ N := by
      by_contra hc
      have h1 := hs.period hN
      rw [h0, back M a (m - 1) N (by omega)] at h1
      exact hne (m - 1 - N) (m - 1) (by omega) (by omega) ((P70.seam_involutive M).injective h1)
    exact ⟨hle, Or.inr fun j hj => by
      rw [hv N v ψ hN hs j (by omega), h0, back M a (m - 1) j (by omega), letter_seam, hw]⟩

theorem visits_same {N m : ℕ} {v : Fin N → Bool} {w : Fin m → Bool} (hle : m ≤ N)
    (h : ∀ j (hj : j < m), v ⟨j, by omega⟩ = w ⟨j, hj⟩) (c : ℤ) : visits w c m ≤ visits v c m := by
  have key : ∀ p ≤ m, pre v p = pre w p := by
    intro p
    induction p with
    | zero => intro _; simp [pre]
    | succ p ih => intro hp; rw [pre_succ v (by omega), pre_succ w (by omega), ih (by omega), h]
  refine card_le_card fun p hp => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hp
  exact mem_filter.2 ⟨h1, by rw [key p (by have := mem_range.1 h1; omega)]; exact h2⟩

theorem visits_back {N m : ℕ} {v : Fin N → Bool} {w : Fin m → Bool} (hle : m ≤ N)
    (h : ∀ j (hj : j < m), v ⟨j, by omega⟩ = !w ⟨m - 1 - j, by omega⟩) (c : ℤ) : visits w c m ≤ visits v (c - pre w m) m := by
  have key : ∀ p ≤ m, pre v p = pre w (m - p) - pre w m := by
    intro p
    induction p with
    | zero => intro _; simp [pre]
    | succ p ih =>
      intro hp
      have h1 := pre_succ w (m := m - 1 - p) (by omega)
      rw [show m - 1 - p + 1 = m - p by omega] at h1
      rw [pre_succ v (by omega), ih (by omega), h p (by omega), sg_not, h1, show m - (p + 1) = m - 1 - p by omega]
      ring
  refine card_le_card_of_injOn (fun p => m - p) (fun p hp => ?_) fun p hp q hq hpq => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hp)
    have h3 := mem_range.1 h1
    refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by simp only; omega), ?_⟩)
    simp only
    rw [key _ (by omega), show m - (m - p) = p by omega, h2]
  · have h1 := mem_range.1 (mem_filter.1 (mem_coe.1 hp)).1
    have h2 := mem_range.1 (mem_filter.1 (mem_coe.1 hq)).1
    simp only at hpq; omega

/-- The word of a closed strip takes no level often. -/
theorem strand_lev {n : ℕ+} {M : ST1.F n} {d : ℝ} (hd : 1 < d) (hM : ¬ MapLev d M) {m : ℕ} {w : Fin m → Bool} {φ}
    (h : Strand (ST1.representative M) m w φ) (c : ℤ) : (visits w c m : ℝ) < d := by
  rcases Nat.eq_zero_or_pos m with rfl | hl
  · have h1 : visits w c 0 ≤ 1 := (card_filter_le _ _).trans_eq (card_range _)
    have h2 : (visits w c 0 : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  obtain ⟨t, ht, H⟩ := whole h hl
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨q, hq⟩ := P85.selected_exists P660.ring_law (m := ⟨M, _, t, rfl⟩) ht rfl rfl
  obtain ⟨e, he⟩ := P505.ringInOriginal_of_cut (P85.selected_spec hq)
  obtain ⟨ψ, h1, h0, h2⟩ := ring_strand he
  obtain ⟨hle, h3⟩ := H _ _ ψ h0 h1 h2
  rcases h3 with h3 | h3
  · exact hM ⟨t, ht, q, hq, c, hc.trans (Nat.cast_le.2 ((visits_same hle h3 c).trans (visits_mono _ _ hle)))⟩
  · exact hM ⟨t, ht, q, hq, _, hc.trans (Nat.cast_le.2 ((visits_back hle h3 c).trans (visits_mono _ _ hle)))⟩

/-- Outer numbers are places of the word. -/
theorem count_lift {N m K : ℕ} (w : Fin N → Bool) (D : ℕ → ℤ)
    (H : ∀ o ≤ K, ∃ p ≤ m, (p : ℤ) = D o + 2 * o ∧ pre w p = -D o) (c : ℤ) :
    ((range (K + 1)).filter fun o => D o = c).card ≤ visits w (-c) m := by
  refine card_le_card_of_injOn (fun o => (c + 2 * (o : ℤ)).toNat) (fun o ho => ?_) fun o ho o' ho' h => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ho)
    obtain ⟨p, hp, h3, h4⟩ := H o (by have := mem_range.1 h1; omega)
    have h5 : (c + 2 * (o : ℤ)).toNat = p := by omega
    refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by simp only [h5]; omega), ?_⟩)
    simp only [h5, h4, h2]
  · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ho)
    obtain ⟨p, hp, h3, h4⟩ := H o (by have := mem_range.1 h1; omega)
    obtain ⟨h1', h2'⟩ := mem_filter.1 (mem_coe.1 ho')
    obtain ⟨p', hp', h3', h4'⟩ := H o' (by have := mem_range.1 h1'; omega)
    simp only at h; omega

theorem word_length (l : List ℕ) : (word l).length = l.length + l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : word (a :: l) = true :: (List.replicate a false ++ word l) := by simp [word]
    rw [this]; simp [ih]; ring

/-- The levels of a list of runs, in the word of these runs. -/
theorem runs_word (l : List ℕ) (c : ℤ) :
    ((range (l.length + 1)).filter fun o => ((l.take o).sum : ℤ) - o = c).card ≤
      visits (fun i : Fin (word l).length => (word l)[i]) (-c) (word l).length := by
  refine count_lift _ (fun o => ((l.take o).sum : ℤ) - o) (fun o ho => ?_) c
  have e : word l = [] ++ word (l.take o) ++ word (l.drop o) := by
    rw [List.nil_append, ← word_append, List.take_append_drop]
  obtain ⟨hl, h⟩ := part_sum e
  have h1 : (word (l.take o)).length = o + (l.take o).sum := by rw [word_length, List.length_take, min_eq_left ho]
  have h2 : (word (l.take o)).length ≤ (word l).length := by simpa using hl
  refine ⟨_, h2, by rw [h1]; push_cast; ring, ?_⟩
  rw [word_balance, List.length_take, min_eq_left ho] at h
  rw [pre_eq _ h2, neg_sub, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

theorem runs_reverse (l : List ℕ) (c : ℤ) :
    ((range (l.length + 1)).filter fun o => ((l.take o).sum : ℤ) - o = c).card ≤
      ((range (l.reverse.length + 1)).filter fun o => ((l.reverse.take o).sum : ℤ) - o = (l.sum : ℤ) - l.length - c).card := by
  refine card_le_card_of_injOn (fun o => l.length - o) (fun o ho => ?_) fun p hp q hq hpq => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ho)
    have h3 := mem_range.1 h1
    refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 (by simp only [List.length_reverse]; omega), ?_⟩)
    simp only
    have h4 : (l.take o).sum + (l.drop o).sum = l.sum := by rw [← List.sum_append, List.take_append_drop]
    rw [List.take_reverse, show l.length - (l.length - o) = o by omega, List.sum_reverse]
    omega
  · have h1 := mem_range.1 (mem_filter.1 (mem_coe.1 hp)).1
    have h2 := mem_range.1 (mem_filter.1 (mem_coe.1 hq)).1
    simp only at hpq; omega

theorem runs_side (s : F14.Side) (l : List ℕ) (c : ℤ) : ∃ c' : ℤ,
    ((range (l.length + 1)).filter fun o => ((l.take o).sum : ℤ) - o = c).card ≤
      visits (fun i : Fin (runWord s l).length => (runWord s l)[i]) c' (runWord s l).length := by
  have key : ∀ W : List Bool, W = word l ∨ W = word l.reverse → ∃ c' : ℤ,
      ((range (l.length + 1)).filter fun o => ((l.take o).sum : ℤ) - o = c).card ≤ visits (fun i : Fin W.length => W[i]) c' W.length := by
    rintro _ (rfl | rfl)
    · exact ⟨_, runs_word l c⟩
    · exact ⟨_, (runs_reverse l c).trans (runs_word l.reverse _)⟩
  refine key _ ?_
  rw [runWord_eq, ord]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem falses {N : ℕ} (w : Fin N → Bool) {m : ℕ} (hm : m ≤ N) :
    ((univ.filter fun i : Fin N => w i = false ∧ i.val < m).card : ℤ) = m - trues w m := by
  have h1 := pre_sum w hm
  have h2 : ∀ i : Fin N, (if i.val < m then (sg (w i) : ℝ) else 0) =
      (if i.val < m then 1 else 0) - 2 * (if w i = false ∧ i.val < m then 1 else 0) := fun i => by
    by_cases h : i.val < m <;> cases w i <;> (simp [h, sg]; try norm_num)
  have h3 : ∑ i : Fin N, (if i.val < m then (1 : ℝ) else 0) = m := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < m then (1 : ℝ) else 0) N, sum_boole]
    rw [show (range N).filter (fun j => j < m) = range m by ext j; simp only [mem_filter, mem_range]; omega, card_range]
  rw [sum_congr rfl fun i _ => h2 i, sum_sub_distrib, h3, ← mul_sum, sum_boole, pre_trues w hm] at h1
  have h4 : (((univ.filter fun i : Fin N => w i = false ∧ i.val < m).card : ℤ) : ℝ) = ((m - trues w m : ℤ) : ℝ) := by
    push_cast at h1 ⊢; linarith
  exact_mod_cast h4

theorem falses_list {N : ℕ} (w : Fin N → Bool) {p o : ℕ} (hp : p ≤ N) (h : ∀ i < N, (trues w (i + 1) - 1 < o ↔ i < p)) :
    (((List.finRange N).filter fun i => w i = false ∧ trues w (i.val + 1) - 1 < o).length : ℤ) = p - trues w p := by
  rw [← falses w hp]
  congr 1
  rw [show (univ.filter fun i : Fin N => w i = false ∧ i.val < p) = univ.filter fun i : Fin N => w i = false ∧ trues w (i.val + 1) - 1 < o from
    filter_congr fun i _ => by rw [h i i.2]]
  rfl

/-- **No level is taken often**, if this holds for the ring words. -/
theorem thin_of {x : PalmSample} (hx : x.2.2.2 = false) {d : ℝ} (hd : 1 < d) (hM : ¬ MapLev d x.2.1.1.1) : P1335.Thin d x := by
  constructor
  · intro c
    obtain ⟨q, hq⟩ := P85.selected_exists P660.ring_law (m := markedLoop x) hx rfl rfl
    have hex := P505.ringInOriginal_of_cut (P85.selected_spec hq)
    have e : ∀ o, P965.innerBefore (centralPanel x) o = ((List.finRange (palmBlue x + palmRed x)).filter fun i =>
        q.1.val i = false ∧ trues q.1.val (i.val + 1) - 1 < o).length := fun o => by
      have e1 : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x, fun i => trues q.1.val (i.val + 1) - 1,
          fun i => crossedFlag (hex.choose.symm (.inr (i, q.1.val i))),
          fun i => (ringBase q.1 q.2.1 q.2.2 i).map (fun a => sideNumber (hex.choose.symm a)), q.1.val⟩ := by
        unfold centralPanel
        dsimp only
        rw [show selectedCut (markedLoop x) (palmBlue x) (palmRed x) = some q from hq]
        exact dite_eq_left hex
      unfold P965.innerBefore
      rw [e1]
      rfl
    have h1 := count_lift (K := palmBlue x) (m := palmBlue x + palmRed x) q.1.val
      (fun o => (P965.innerBefore (centralPanel x) o : ℤ) - o) (fun o ho => by
        obtain ⟨p, hp, h2, h3⟩ := exists_place q.1.val (trues_all q.1) ho
        have h4 : (P965.innerBefore (centralPanel x) o : ℤ) = p - o := by
          rw [e]
          refine (falses_list q.1.val hp h3).trans ?_
          rw [h2]
        refine ⟨p, hp, by simp only [h4]; ring, ?_⟩
        rw [pre_trues _ hp, h2]; simp only [h4]; ring) c
    by_contra hc
    exact hM ⟨x.2.2, hx, q, hq, -c, (not_lt.1 hc).trans (Nat.cast_le.2 h1)⟩
  · intro a e he side runs hs c
    obtain ⟨z, hz, hev⟩ := P1189.mosaic_event hx he
    rcases e with ⟨step, inst, C, Z⟩
    dsimp only at hs
    subst hs
    have hinj := hev.1.1
    obtain ⟨-, -, -, -, hm⟩ := hev
    cases inst with
    | bridge => cases hm
    | face s' degree xs co =>
      obtain ⟨-, -, ⟨-, -, -, e, hm, -⟩, -⟩ := hm
      obtain ⟨φ, hφ⟩ := face_strand hz hinj hm
      obtain ⟨c', h1⟩ := runs_side side runs c
      exact (Nat.cast_le.2 h1).trans_lt (strand_lev hd hM hφ c')

end CriticalFK.P1777

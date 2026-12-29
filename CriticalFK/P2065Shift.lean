import CriticalFK.P1311Strand
import CriticalFK.P651Finite
import CriticalFK.P84Disks

/-! P2065: the cut of a loop with the start moved to the next triangle: the same two disks, read from other slots. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P2065
open I01 S03 P84

section word
variable {k l : ℕ}

theorem next_zero {n : ℕ} (i : Fin n) (h : i.val + 1 = n) : (cyclicNext i).val = 0 := by simp [cyclicNext, h]
theorem next_succ {n : ℕ} (i : Fin n) (h : i.val + 1 < n) : (cyclicNext i).val = i.val + 1 := by simp [cyclicNext, Nat.mod_eq_of_lt h]

/-- The letters after the first `j`, as a sum. -/
def cnt (f : ℕ → Bool) (b : Bool) (j : ℕ) : ℕ := ∑ x ∈ Finset.range j, if f x = b then 1 else 0

theorem rank_cnt (w : RingWord k l) (f : ℕ → Bool) (hf : ∀ i : Fin (k+l), f i.val = w.val i) (i : Fin (k+l)) (b : Bool) :
    wordRank w i b = cnt f b i.val := by
  unfold wordRank cnt
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun j _ => j.val) (fun j hj => ?_) (fun a _ b _ h => Fin.ext h) fun x hx => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
    exact ⟨hj.1, (hf j).trans hj.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
    have := i.isLt
    exact ⟨⟨x, by omega⟩, ⟨hx.1, (hf _).symm.trans hx.2⟩, rfl⟩

theorem total_cnt (w : RingWord k l) (f : ℕ → Bool) (hf : ∀ i : Fin (k+l), f i.val = w.val i) (b : Bool) :
    cnt f b (k+l) = if b then k else l := by
  have h : cnt f b (k+l) = (Finset.univ.filter fun i => w.val i = b).card := by
    unfold cnt
    rw [Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun x => if f x = b then 1 else 0)]
    simp only [hf]
  rw [h]
  cases b
  · exact word_false w
  · exact w.property

theorem rank_le (w : RingWord k l) (i : Fin (k+l)) (b : Bool) : wordRank w i b ≤ if b then k else l := by
  let f : ℕ → Bool := fun x => if h : x < k+l then w.val ⟨x, h⟩ else true
  have hf : ∀ i : Fin (k+l), f i.val = w.val i := fun i => dite_eq_left i.isLt
  rw [rank_cnt w f hf, ← total_cnt w f hf b]
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 i.isLt.le)

/-- The word from the second letter on. -/
def tailWord (w : RingWord k l) : RingWord k l := ⟨fun i => w.val (cyclicNext i), by
  refine Eq.trans ?_ w.property
  rw [← Finset.card_map (cycP (k+l)).toEmbedding]
  congr 1
  ext i
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show cyclicNext ((cycP (k+l)).symm i) = i from (cycP (k+l)).apply_symm_apply i]⟩

/-- Ranks after the first letter. -/
theorem tail_rank (w : RingWord k l) (h0 : 0 < k + l) (i : Fin (k+l)) (b : Bool) :
    wordRank (tailWord w) i b + (if w.val ⟨0, h0⟩ = b then 1 else 0) = wordRank w (cyclicNext i) b ∨
      wordRank (tailWord w) i b + (if w.val ⟨0, h0⟩ = b then 1 else 0) = (if b then k else l) ∧ wordRank w (cyclicNext i) b = 0 := by
  let f : ℕ → Bool := fun x => if h : x < k+l then w.val ⟨x, h⟩ else w.val ⟨0, h0⟩
  have hf : ∀ i : Fin (k+l), f i.val = w.val i := fun i => dite_eq_left i.isLt
  have hg : ∀ i : Fin (k+l), (fun x => f (x+1)) i.val = (tailWord w).val i := fun i => by
    change f (i.val + 1) = w.val (cyclicNext i)
    by_cases h : i.val + 1 < k + l
    · rw [← hf, next_succ i h]
    · have h1 : f (i.val + 1) = w.val ⟨0, h0⟩ := dite_eq_right h
      rw [h1]; exact congrArg w.val (Fin.ext (next_zero i (by omega)).symm)
  have hs : cnt (fun x => f (x+1)) b i.val + (if w.val ⟨0, h0⟩ = b then 1 else 0) = cnt f b (i.val + 1) := by
    unfold cnt
    rw [Finset.sum_range_succ', ← hf ⟨0, h0⟩]
  rw [rank_cnt _ (fun x => f (x+1)) hg, hs, rank_cnt w f hf]
  by_cases h : i.val + 1 < k + l
  · left; rw [next_succ i h]
  · right
    have h1 : i.val + 1 = k + l := by omega
    rw [next_zero i h1, h1, total_cnt w f hf]
    exact ⟨rfl, rfl⟩

end word

/-- The slots at which the two disks are read after one step. -/
def blueShift {k l : ℕ} (w : RingWord k l) (h0 : 0 < k + l) : ℕ := if w.val ⟨0, h0⟩ = true then 1 else 0
def redShift {k l : ℕ} (w : RingWord k l) (h0 : 0 < k + l) : ℕ := l - if w.val ⟨0, h0⟩ = false then 1 else 0

theorem bd_mod {p : ℕ} (D : Disk p) (m : ℕ) : boundaryDart D (m % p) = boundaryDart D m := by
  cases D with
  | inl _ => rfl
  | inr D => exact P480.bd_period D m

section shift
variable {k l : ℕ} {w : RingWord k l} {D D' : Disk k} {E E' : Disk l} (h0 : 0 < k + l)
  {r : DiskDart D' ≃ DiskDart D} {q : DiskDart E' ≃ DiskDart E}

/-- Darts of the ring with the second triangle first. -/
def shiftDart (r : DiskDart D' ≃ DiskDart D) (q : DiskDart E' ≃ DiskDart E) : RingDart D' E' ≃ RingDart D E :=
  Equiv.sumCongr (Equiv.sumCongr r q) (Equiv.prodCongr (cycP (k+l)) (Equiv.refl _))

variable (hr : S48.IsReroot ⟨k, D'⟩ ⟨k, D⟩ (blueShift w h0) r) (hq : S48.IsReroot ⟨l, E'⟩ ⟨l, E⟩ (redShift w h0) q)
include hr hq

theorem shift_flip (y : RingDart D' E') : shiftDart r q (ringFlip D' E' y) = ringFlip D E (shiftDart r q y) := by
  rcases y with (a | a) | ⟨i, _ | _⟩
  · exact congrArg (fun a => Sum.inl (Sum.inl a)) (hr.2.1 a)
  · exact congrArg (fun a => Sum.inl (Sum.inr a)) (hq.2.1 a)
  · change (Sum.inr (cyclicNext (cyclicPrev i), true) : RingDart D E) = .inr (cyclicPrev (cyclicNext i), true)
    rw [next_prev, prev_next]
  · rfl

theorem shift_base (i : Fin (k+l)) : (ringBase (tailWord w) D' E' i).map (shiftDart r q) = ringBase w D E (cyclicNext i) := by
  have hw : (tailWord w).val i = w.val (cyclicNext i) := rfl
  have hlt : ∀ b, w.val (cyclicNext i) = b → 0 < if b then k else l := by
    intro b hb
    cases b
    · exact (word_red w).1 ⟨_, hb⟩
    · exact (word_blue w).1 ⟨_, hb⟩
  unfold ringBase
  rw [hw]
  cases hc : w.val (cyclicNext i)
  · have hl : 0 < l := hlt _ hc
    simp only [Bool.false_eq_true, ite_false, Option.map_map]
    have h1 := hq.2.2.2.2 ((l - wordRank (tailWord w) i false) % l) (Nat.mod_lt _ hl)
    have h2 : boundaryDart E (((l - wordRank (tailWord w) i false) % l + redShift w h0) % l) = boundaryDart E ((l - wordRank w (cyclicNext i) false) % l) := by
      congr 1
      have h3 := tail_rank w h0 i false
      have h4 := rank_le (tailWord w) i false
      have h5 := rank_le w (cyclicNext i) false
      simp only [Bool.false_eq_true, ite_false] at h3 h4 h5
      unfold redShift
      rw [Nat.mod_add_mod]
      set d := (if w.val ⟨0, h0⟩ = false then 1 else 0 : ℕ) with hd
      have hd1 : d ≤ 1 := by rw [hd]; split_ifs <;> omega
      rcases h3 with h3 | ⟨h3, h6⟩
      · rw [show l - wordRank (tailWord w) i false + (l - d) = (l - wordRank w (cyclicNext i) false) + l by omega, Nat.add_mod_right]
      · rw [h6, show l - wordRank (tailWord w) i false + (l - d) = l by omega, Nat.sub_zero]
    rw [← h2, ← h1, Option.map_map]; rfl
  · have hk : 0 < k := hlt _ hc
    simp only [ite_true, Option.map_map]
    have h1 := hr.2.2.2.2 (wordRank (tailWord w) i true % k) (Nat.mod_lt _ hk)
    dsimp only at h1
    rw [bd_mod] at h1
    have h2 : boundaryDart D ((wordRank (tailWord w) i true % k + blueShift w h0) % k) = boundaryDart D (wordRank w (cyclicNext i) true) := by
      rw [Nat.mod_add_mod]
      unfold blueShift
      rcases tail_rank w h0 i true with h3 | ⟨h3, h6⟩
      · rw [h3, bd_mod]
      · rw [h3, h6]; simp
    rw [← h2, ← h1, Option.map_map]; rfl

theorem shift_next (y : RingDart D' E') : shiftDart r q (ringNext (tailWord w) D' E' y) = ringNext w D E (shiftDart r q y) := by
  obtain ⟨G, -, hp, hw, -, hb, -, hn⟩ := glue_exists h0 w D E
  obtain ⟨G', -, hp', hw', -, hb', -, hn'⟩ := glue_exists h0 (tailWord w) D' E'
  have hB : ∀ i, Equiv.sumCongr r q (G'.base i) = G.base (cyclicNext i) := fun i => by
    have := shift_base h0 hr hq i
    rw [hb, hb'] at this
    exact Sum.inl.inj (Option.some.inj this)
  rw [← hn, ← hn']
  rcases y with a | ⟨i, b⟩
  · by_cases h : ∃ i, G'.base i = a
    · obtain ⟨i, rfl⟩ := h
      rw [G'.gNext_base]
      change (Sum.inr (cyclicNext i, G'.w i) : RingDart D E) = G.gNext (.inl (Equiv.sumCongr r q (G'.base i)))
      rw [hB, G.gNext_base, hw, hw']; rfl
    · rw [G'.gNext_out _ fun i hi => h ⟨i, hi⟩]
      change (Sum.inl (Equiv.sumCongr r q (G'.p a)) : RingDart D E) = G.gNext (.inl (Equiv.sumCongr r q a))
      rw [G.gNext_out, hp, hp']
      · rcases a with a | a
        · exact congrArg (fun a => Sum.inl (Sum.inl a)) (by rw [dP_apply, dP_apply]; exact hr.2.2.1 a)
        · exact congrArg (fun a => Sum.inl (Sum.inr a)) (by rw [dP_apply, dP_apply]; exact hq.2.2.1 a)
      · intro j hj
        refine h ⟨cyclicPrev j, (Equiv.sumCongr r q).injective ?_⟩
        rw [hB, next_prev, hj]
  · by_cases h : b = G'.w i
    · subst h
      rw [G'.gNext_same]
      have : G'.w i = G.w (cyclicNext i) := by rw [hw, hw']; rfl
      change (Sum.inr (cyclicNext i, !G'.w i) : RingDart D E) = G.gNext (.inr (cyclicNext i, G'.w i))
      rw [this, G.gNext_same]
    · have e1 : G'.gNext (.inr (i, b)) = .inl (G'.base i) := ite_eq_right h
      have e2 : G.gNext (.inr (cyclicNext i, b)) = .inl (G.base (cyclicNext i)) := ite_eq_right (by rw [hw]; rw [hw'] at h; exact h)
      rw [e1]
      change (Sum.inl (Equiv.sumCongr r q (G'.base i)) : RingDart D E) = G.gNext (.inr (cyclicNext i, b))
      rw [e2, hB]

theorem shift_cross (y : RingDart D' E') : ringCrossed D' E' y ↔ ringCrossed D E (shiftDart r q y) := by
  rcases y with (a | a) | ⟨i, b⟩
  · exact hr.2.2.2.1 a
  · exact hq.2.2.2.1 a
  · exact Iff.rfl

end shift

/-- **One step of the start.** -/
theorem cut_step {n : ℕ+} {M : ST1.F n} {L} {t t' : ST1.Flag n} {h h'} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}
    {e : TutteSide (ST1.representative M) ≃ RingDart D E} (H : RingInOriginal ⟨M, L, t, h⟩ w D E e) (ht : t' = P1311.turn (ST1.representative M) t) :
    ∃ (w' : RingWord k l) (D' : Disk k) (E' : Disk l) (e' : TutteSide (ST1.representative M) ≃ RingDart D' E'),
      RingInOriginal ⟨M, L, t', h'⟩ w' D' E' e' ∧
      (∃ i r, S48.IsReroot ⟨k, D'⟩ ⟨k, D⟩ i r ∧ ∀ a, e'.symm (.inl (.inl a)) = e.symm (.inl (.inl (r a)))) ∧
      ∃ i r, S48.IsReroot ⟨l, E'⟩ ⟨l, E⟩ i r ∧ ∀ a, e'.symm (.inl (.inr a)) = e.symm (.inl (.inr (r a))) := by
  obtain ⟨hf, hn, hc, i, hi, hs⟩ := H
  have h0 : 0 < k + l := by omega
  obtain ⟨D', hD⟩ := P651.reroot_exists D (blueShift w h0)
  obtain ⟨E', hE⟩ := P651.reroot_exists E (redShift w h0)
  obtain ⟨r, hr⟩ := (P651.isReroot_iff _ _).1 hD
  obtain ⟨q, hq⟩ := (P651.isReroot_iff _ _).1 hE
  let R := shiftDart (D := D) (D' := D') (E := E) (E' := E') r q
  have hR : ∀ y, R (R.symm y) = y := R.apply_symm_apply
  refine ⟨tailWord w, D', E', e.trans R.symm, ⟨fun a => ?_, fun a => ?_, fun a => ?_, i, hi, ?_⟩, ⟨_, r, hr, fun a => rfl⟩, _, q, hq, fun a => rfl⟩
  · apply R.injective
    simp only [Equiv.trans_apply]
    rw [hR, shift_flip h0 hr hq, hR, hf]
  · apply R.injective
    simp only [Equiv.trans_apply]
    rw [hR, shift_next h0 hr hq, hR, hn]
  · rw [shift_cross h0 hr hq]
    simp only [Equiv.trans_apply]
    rw [hR]; exact hc a
  · obtain ⟨φ, hφ, h1⟩ := P1311.strand_of (M := ST1.representative M) (w := w.val) (f := fun y => e.symm (.inr y))
      (fun a b h => Sum.inr_injective (e.symm.injective h))
      (fun i b => (hc _).2 (by rw [e.apply_symm_apply]; trivial))
      (fun i => by rw [Equiv.symm_apply_eq, hf, e.apply_symm_apply]; rfl)
      (fun i => by rw [eq_comm, Equiv.symm_apply_eq, hn, e.apply_symm_apply]; simp [ringNext])
    have h2 : φ i = t := by
      have := h1 i
      dsimp only at hs
      rw [← hs, e.symm_apply_apply] at this
      exact (Sum.inl.inj this).symm
    apply R.injective
    simp only [Equiv.trans_apply]
    rw [hR, ht, ← h2, ← hφ.step, ← h1, e.apply_symm_apply]; rfl

end CriticalFK.P2065

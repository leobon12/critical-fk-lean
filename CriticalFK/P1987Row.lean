import CriticalFK.P1987Defs
import CriticalFK.P1921Desig

/-! P1987: THE ORDER OF THE PIECES OF A CALLER. In a good chart x the sweeps and the designated jumps of a caller a follow each other without a gap:
there is a list L of request numbers such that every cut lies at the sum of the widths before it; with the durations of a key k' in the place
of those of x the same sums are the places `placeOf` in the twin. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1987
open I01 P1402 P1893
open P1302 (callers stopStep)
open P1751 (requests)
open P1752 (pieceOf durOf sweepSet)
open P1921 (St)
open P1598 (AtJump InSweep)

/-- Width of a piece in the key k: the duration of a sweep, one step for a jump. -/
def wide (c : FiniteChartCode) (k : RawChartKey c) (j : ℕ) : ℕ := if j ∈ sweepSet c then durOf c k j else 1

def width (c : FiniteChartCode) (k : RawChartKey c) (L : List ℕ) : ℕ := (L.map (wide c k)).sum

/-- L lists the pieces of the caller a up to its step n, in their order (a jump by one of its requests). -/
structure Row (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (a : S12.Address) (n : ℕ) (L : List ℕ) : Prop where
  nodup : L.Nodup
  kind : ∀ j ∈ L, ∃ r, (requests c)[j]? = some r ∧ r.address = a ∧ (r.isSweep = true ∨ r.isJump = true) ∧ (pieceOf c x P m j r).last ≤ n
  sweep : ∀ j r, (requests c)[j]? = some r → r.isSweep = true → r.address = a → (pieceOf c x P m j r).last ≤ n → j ∈ L
  jump : ∀ i l, designatedStep x P (requests c) m a i = some l → l < n →
    ∃ j ∈ L, ∃ r, (requests c)[j]? = some r ∧ r.isJump = true ∧ designatedStep x P (requests c) m a j = some l
  first : ∀ q j r, L[q]? = some j → (requests c)[j]? = some r → (pieceOf c x P m j r).first = width c (keyOf c P m x) (L.take q) ∧
    ∀ k', placeOf c P m x k' a (pieceOf c x P m j r).first = width c k' (L.take q)
  stop : n = width c (keyOf c P m x) L ∧ ∀ k', placeOf c P m x k' a n = width c k' L

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample}

theorem jump_iff (G : St c P m x) {a : S12.Address} {l : ℕ} : (∃ i < (requests c).length, designatedStep x P (requests c) m a i = some l) ↔ AtJump c x P m a l := by
  constructor
  · rintro ⟨i, -, h⟩
    obtain ⟨r, ε, f, h1, h2, h3, h4, -⟩ := P1921.desig_piece G h
    exact ⟨i, r, h1, h2, h3, h4⟩
  · rintro ⟨i, r, h1, h2, rfl, h4⟩
    exact ⟨i, (List.getElem?_eq_some_iff.1 h1).1, by rw [← h4]; exact P1921.piece_desig G h1 h2⟩

theorem not_both {r : MosaicRequest} (h : r.isJump = true) : ¬ r.isSweep = true := by
  cases r <;> simp_all [MosaicRequest.isJump, MosaicRequest.isSweep]

/-- A sweep: it is not empty and ends before the stop; its width in the key of x. -/
theorem sweep_piece (G : St c P m x) {j : ℕ} {r : MosaicRequest} (h : (requests c)[j]? = some r) (hs : r.isSweep = true) :
    (pieceOf c x P m j r).first < (pieceOf c x P m j r).last ∧ (pieceOf c x P m j r).last ≤ stopStep c x P m r.address ∧
      (pieceOf c x P m j r).last = (pieceOf c x P m j r).first + wide c (keyOf c P m x) j := by
  have h1 := P1752.durOf_eq G.real h hs
  have h2 := P1302.last_le_stop (P1598.pc_mem (x := x) (P := P) (m := m) h)
  rw [P1598.pc_request] at h2
  have h3 : j ∈ sweepSet c := P1752.mem_sweepSet.2 ⟨r, h, hs⟩
  refine ⟨h1.1, h2, ?_⟩
  have h4 : durOf c (keyOf c P m x) j = _ := h1.2
  rw [wide, ite_eq_left h3, h4]; omega

theorem sweep_apart (G : St c P m x) {i j : ℕ} {r s : MosaicRequest} (hi : (requests c)[i]? = some r) (hj : (requests c)[j]? = some s)
    (h1 : r.isSweep = true) (h2 : s.isSweep = true) (h : r.address = s.address) (hne : i ≠ j) :
    (pieceOf c x P m i r).last ≤ (pieceOf c x P m j s).first ∨ (pieceOf c x P m j s).last ≤ (pieceOf c x P m i r).first :=
  P1302.sweeps_apart (p := pieceOf c x P m i r) (q := pieceOf c x P m j s) (by rw [P1598.pc_request]; exact h1) (by rw [P1598.pc_request]; exact h2)
    (G.adm.separate _ _ _ _ hi hj hne) (by rw [P1598.pc_request, P1598.pc_request, h])

theorem sweep_jump (G : St c P m x) {j : ℕ} {r : MosaicRequest} (h : (requests c)[j]? = some r) (hs : r.isSweep = true) {l : ℕ}
    (hl : AtJump c x P m r.address l) : l < (pieceOf c x P m j r).first ∨ (pieceOf c x P m j r).last ≤ l := by
  by_contra hn
  push Not at hn
  cases r with
  | sweep a t u =>
    have := G.sweep_free (G.jump_entered hl) h hn.1
    exact absurd hn.2 (not_lt.2 this)
  | _ => simp [MosaicRequest.isSweep] at hs

/-- Every step before n lies in a sweep which ends before n, or at a jump. -/
def Full (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (a : S12.Address) (n : ℕ) : Prop :=
  ∀ t < n, (∃ j r, (requests c)[j]? = some r ∧ r.isSweep = true ∧ r.address = a ∧ (pieceOf c x P m j r).first ≤ t ∧ t < (pieceOf c x P m j r).last ∧
    (pieceOf c x P m j r).last ≤ n) ∨ AtJump c x P m a t

/-- The place moves on by a sweep. -/
theorem place_sweep (G : St c P m x) {j : ℕ} {r : MosaicRequest} (h : (requests c)[j]? = some r) (hs : r.isSweep = true) (k' : RawChartKey c) :
    placeOf c P m x k' r.address (pieceOf c x P m j r).last = placeOf c P m x k' r.address (pieceOf c x P m j r).first + wide c k' j := by
  have hd := sweep_piece G h hs
  have h3 : j ∈ sweepSet c := P1752.mem_sweepSet.2 ⟨r, h, hs⟩
  have e1 : (sweepSet c).filter (fun i => ∃ s, (requests c)[i]? = some s ∧ s.address = r.address ∧ (pieceOf c x P m i s).last ≤ (pieceOf c x P m j r).last) =
      insert j ((sweepSet c).filter fun i => ∃ s, (requests c)[i]? = some s ∧ s.address = r.address ∧ (pieceOf c x P m i s).last ≤ (pieceOf c x P m j r).first) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨hi, s, h1, h2, h4⟩
      by_cases hij : i = j
      · exact .inl hij
      · obtain ⟨s', h1', hs'⟩ := P1752.mem_sweepSet.1 hi
        rw [h1, Option.some.injEq] at h1'
        subst h1'
        have h5 := sweep_apart G h1 h hs' hs h2 hij
        have h6 := sweep_piece G h1 hs'
        exact .inr ⟨hi, s, h1, h2, by omega⟩
    · rintro (rfl | ⟨hi, s, h1, h2, h4⟩)
      · exact ⟨h3, r, h, rfl, le_rfl⟩
      · exact ⟨hi, s, h1, h2, by omega⟩
  have e2 : (Finset.range (pieceOf c x P m j r).last).filter (fun l => ∃ i < (requests c).length, designatedStep x P (requests c) m r.address i = some l) =
      (Finset.range (pieceOf c x P m j r).first).filter fun l => ∃ i < (requests c).length, designatedStep x P (requests c) m r.address i = some l := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(sweep_jump G h hs ((jump_iff G).1 h2)).resolve_right (by omega), h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  have hj : j ∉ (sweepSet c).filter fun i => ∃ s, (requests c)[i]? = some s ∧ s.address = r.address ∧ (pieceOf c x P m i s).last ≤ (pieceOf c x P m j r).first := by
    rintro hj
    obtain ⟨-, s, h1, -, h4⟩ := Finset.mem_filter.1 hj
    rw [h, Option.some.injEq] at h1
    subst h1; omega
  rw [placeOf, placeOf, e1, e2, Finset.sum_insert hj, wide, ite_eq_left h3]
  omega

/-- The place moves on by a jump. -/
theorem place_jump (G : St c P m x) {a : S12.Address} {l : ℕ} (hl : AtJump c x P m a l) (k' : RawChartKey c) :
    placeOf c P m x k' a (l + 1) = placeOf c P m x k' a l + 1 := by
  have e1 : (sweepSet c).filter (fun i => ∃ s, (requests c)[i]? = some s ∧ s.address = a ∧ (pieceOf c x P m i s).last ≤ l + 1) =
      (sweepSet c).filter fun i => ∃ s, (requests c)[i]? = some s ∧ s.address = a ∧ (pieceOf c x P m i s).last ≤ l := by
    refine Finset.filter_congr fun i hi => exists_congr fun s => and_congr_right fun h1 => and_congr_right fun h2 => ⟨fun h3 => ?_, fun h3 => by omega⟩
    obtain ⟨s', h1', hs'⟩ := P1752.mem_sweepSet.1 hi
    rw [h1, Option.some.injEq] at h1'
    subst h1' h2
    have h4 := sweep_jump G h1 hs' hl
    have h5 := sweep_piece G h1 hs'
    omega
  have e2 : (Finset.range (l + 1)).filter (fun l => ∃ i < (requests c).length, designatedStep x P (requests c) m a i = some l) =
      insert l ((Finset.range l).filter fun l => ∃ i < (requests c).length, designatedStep x P (requests c) m a i = some l) := by
    rw [Finset.range_add_one, Finset.filter_insert, ite_eq_left ((jump_iff G).2 hl)]
  rw [placeOf, placeOf, e1, e2, Finset.card_insert_of_notMem (by simp)]
  omega

theorem width_snoc (k : RawChartKey c) (L : List ℕ) (j : ℕ) : width c k (L ++ [j]) = width c k L + wide c k j := by simp [width]

/-- **The list, up to a cut.** -/
theorem row_upto (G : St c P m x) (a : S12.Address) : ∀ n, Full c P m x a n → ∃ L, Row c P m x a n L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hF
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨[], List.nodup_nil, by simp, fun j r h1 h2 _ h3 => ?_, fun _ l _ h => by omega, fun q j r h => by simp at h, rfl, fun k' => ?_⟩
    · have := (sweep_piece G h1 h2).1; omega
    · have e : (sweepSet c).filter (fun i => ∃ s, (requests c)[i]? = some s ∧ s.address = a ∧ (pieceOf c x P m i s).last ≤ 0) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun i hi => ?_
        rintro ⟨s, h1, -, h3⟩
        obtain ⟨s', h1', hs'⟩ := P1752.mem_sweepSet.1 hi
        rw [h1, Option.some.injEq] at h1'
        subst h1'
        have := (sweep_piece G h1 hs').1; omega
      rw [placeOf, e]; simp [width]
  -- one more piece j, from n₀ to n
  have snoc : ∀ {L : List ℕ} {n₀ j : ℕ} {r : MosaicRequest}, n₀ < n → Row c P m x a n₀ L → (requests c)[j]? = some r → r.address = a →
      (r.isSweep = true ∨ r.isJump = true) → (pieceOf c x P m j r).first = n₀ → (pieceOf c x P m j r).last = n →
      n = n₀ + wide c (keyOf c P m x) j → (∀ k', placeOf c P m x k' a n = placeOf c P m x k' a n₀ + wide c k' j) →
      (∀ i s, (requests c)[i]? = some s → s.isSweep = true → s.address = a → (pieceOf c x P m i s).last ≤ n → i = j ∨ (pieceOf c x P m i s).last ≤ n₀) →
      (∀ l, AtJump c x P m a l → n₀ ≤ l → l < n → r.isJump = true ∧ l = n₀) → Row c P m x a n (L ++ [j]) := by
    intro L n₀ j r h0 R hj ha hk h1 h2 h3 h4 h5 h6
    have hnew : j ∉ L := fun hjL => by
      obtain ⟨r', h7, -, -, h8⟩ := R.kind j hjL
      rw [hj, Option.some.injEq] at h7
      subst h7; omega
    refine ⟨List.nodup_append.2 ⟨R.nodup, List.nodup_singleton j, fun i hi i' hi' h => ?_⟩, fun i hi => ?_, fun i s g1 g2 g3 g4 => ?_, fun i l g1 g2 => ?_,
      fun q i s g1 g2 => ?_, ?_, fun k' => ?_⟩
    · rw [List.mem_singleton] at hi'; exact hnew (hi' ▸ h ▸ hi)
    · rcases List.mem_append.1 hi with hi | hi
      · obtain ⟨s, g1, g2, g3, g4⟩ := R.kind i hi
        exact ⟨s, g1, g2, g3, by omega⟩
      · rw [List.mem_singleton] at hi; subst hi
        exact ⟨r, hj, ha, hk, h2.le⟩
    · rcases h5 i s g1 g2 g3 g4 with rfl | g5
      · simp
      · exact List.mem_append_left _ (R.sweep i s g1 g2 g3 g5)
    · by_cases g3 : l < n₀
      · obtain ⟨i', g4, g5⟩ := R.jump i l g1 g3
        exact ⟨i', List.mem_append_left _ g4, g5⟩
      · have g4 := h6 l (by
          obtain ⟨r', ε, f, g, g5, g6, g7, -⟩ := P1921.desig_piece G g1
          exact ⟨i, r', g, g5, g6, g7⟩) (not_lt.1 g3) g2
        refine ⟨j, by simp, r, hj, g4.1, ?_⟩
        rw [← ha, g4.2, ← h1]; exact P1921.piece_desig G hj g4.1
    · rcases Nat.lt_or_ge q L.length with g3 | g3
      · rw [List.getElem?_append_left g3] at g1
        rw [List.take_append_of_le_length g3.le]
        exact R.first q i s g1 g2
      · rw [List.getElem?_append_right g3] at g1
        have g4 : q = L.length := by
          have := (List.getElem?_eq_some_iff.1 g1).1
          simp at this; omega
        subst g4
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at g1
        subst g1
        rw [hj, Option.some.injEq] at g2
        subst g2
        rw [List.take_left, h1]
        exact R.stop
    · rw [width_snoc, ← R.stop.1]; exact h3
    · rw [width_snoc, ← R.stop.2]; exact h4 k'
  rcases hF (n - 1) (by omega) with ⟨j, r, hj, hs, ha, h1, h2, h3⟩ | hJ
  · -- the last piece is a sweep
    have hd := sweep_piece G hj hs
    have hlast : (pieceOf c x P m j r).last = n := by omega
    have hF' : Full c P m x a (pieceOf c x P m j r).first := fun t ht => by
      rcases hF t (by omega) with ⟨i, s, g1, g2, g3, g4, g5, g6⟩ | h
      · refine .inl ⟨i, s, g1, g2, g3, g4, g5, ?_⟩
        by_cases hij : i = j
        · subst hij; rw [hj, Option.some.injEq] at g1; subst g1; omega
        · have := sweep_apart G g1 hj g2 hs (g3.trans ha.symm) hij; omega
      · exact .inr h
    obtain ⟨L, R⟩ := ih _ (by omega) hF'
    refine ⟨_, snoc (by omega) R hj ha (.inl hs) rfl hlast (by omega) (fun k' => ?_) (fun i s g1 g2 g3 g4 => ?_) fun l g1 g2 g3 => ?_⟩
    · have := place_sweep G hj hs k'
      rwa [ha, hlast] at this
    · by_cases hij : i = j
      · exact .inl hij
      · have := sweep_apart G g1 hj g2 hs (g3.trans ha.symm) hij
        have := sweep_piece G g1 g2
        exact .inr (by omega)
    · have := sweep_jump G hj hs (ha.symm ▸ g1); omega
  · -- the last piece is a jump
    obtain ⟨j, r, hj, hr, ha, h1⟩ := id hJ
    obtain ⟨e, -, -, h2, -⟩ := G.jump_data hj hr
    have hF' : Full c P m x a (n - 1) := fun t ht => by
      rcases hF t (by omega) with ⟨i, s, g1, g2, g3, g4, g5, g6⟩ | h
      · have := sweep_jump G g1 g2 (g3.symm ▸ hJ)
        exact .inl ⟨i, s, g1, g2, g3, g4, g5, by omega⟩
      · exact .inr h
    obtain ⟨L, R⟩ := ih _ (by omega) hF'
    have hw : ∀ k', wide c k' j = 1 := fun k' => ite_eq_right fun h => by
      obtain ⟨s, g1, g2⟩ := P1752.mem_sweepSet.1 h
      rw [hj, Option.some.injEq] at g1
      subst g1
      exact not_both hr g2
    refine ⟨_, snoc (by omega) R hj ha (.inr hr) h1 (h2.trans (by rw [h1]; omega)) (by rw [hw]; omega) (fun k' => ?_) (fun i s g1 g2 g3 g4 => ?_) fun l g1 g2 g3 => ⟨hr, by omega⟩⟩
    · have := place_jump G hJ k'
      rw [Nat.sub_add_cancel hn] at this
      rw [this, hw]
    · have := sweep_jump G g1 g2 (g3.symm ▸ hJ)
      have := sweep_piece G g1 g2
      exact .inr (by omega)

/-- **The pieces of a caller up to its stop.** -/
theorem row_of (h : Draft c P m x) (hc : codeAt c P m x = c) {a : S12.Address} (ha : a ∈ callers c) :
    ∃ L, Row c P m x a (stopStep c x P m a) L := by
  have G := P1921.st_of (h.whole hc)
  refine row_upto G a _ fun t ht => ?_
  rcases G.covered ha ht with ⟨i, h1, h2, h3⟩ | h1
  · have h4 := P1598.s_spec i
    exact .inl ⟨_, _, h4.1, h4.2.1, h1, h2, h3, h1 ▸ (sweep_piece G h4.1 h4.2.1).2.1⟩
  · exact .inr ((G.entered_iff ha).1 h1)

end CriticalFK.P1987

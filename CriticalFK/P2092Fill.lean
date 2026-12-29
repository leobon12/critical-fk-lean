import CriticalFK.P2092Twin

/-! P2092: the steps of the twin blueprint: its entered steps, its disks, its rings. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2092
open I01 P1402 P1893 P1987
open P1302 (callers childStep readsTarget stopStep)
open P1751 (requests)
open P1752 (pieceOf isCut outerOf durOf sweepSet)
open P1921 (St)
open P1598 (AtJump)

variable {c : FiniteChartCode} {P P' : ℝ} {m : MosaicMarks} {x : PalmSample} {k' : RawChartKey c}
variable {σ : ℕ → F14.Side} {β : S12.Address → S12.Address} {L : S12.Address → List ℕ}

/-- The prescribed rests: retained terminals. -/
def Kept (c : FiniteChartCode) (a : S12.Address) : Prop := ∃ p : TeIx c, Held c a p

namespace Site
variable (H : Site c P m x σ β L) (F : Fit c P' k')
include H

theorem term_uniq (i j : ℕ) (a : S12.Address) (t u : MosaicTime) (h1 : (requests c)[i]? = some (.terminal a t)) (h2 : (requests c)[j]? = some (.terminal a u)) : i = j := by
  by_contra hne
  have := H.st.adm.separate i _ j _ h1 h2 hne
  unfold MosaicPiece.Separate at this
  rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at this
  exact this rfl

omit H in
/-- The number of the first piece at a place. -/
theorem width_inj {a : S12.Address} {q q' j j' : ℕ} (h1 : (L a)[q]? = some j) (h2 : (L a)[q']? = some j') {u : ℕ} (hu : u < wide c k' j)
    (hj' : wide c k' j' = 1) (h : width c k' ((L a).take q') = width c k' ((L a).take q) + u) : q' = q := by
  have step : ∀ {q j}, (L a)[q]? = some j → ∀ {q'}, q < q' → width c k' ((L a).take q) + wide c k' j ≤ width c k' ((L a).take q') := by
    intro q j hq q' hlt
    have h3 : ((L a).take q').take (q + 1) = (L a).take q ++ [j] := by
      rw [List.take_take, min_eq_left hlt, List.take_add_one, hq]; rfl
    rw [← width_snoc, ← h3]
    exact List.Sublist.sum_le_sum ((List.take_sublist _ _).map _) (fun _ _ => Nat.zero_le _)
  rcases lt_trichotomy q' q with h3 | h3 | h3
  · have := step h2 h3; omega
  · exact h3
  · have := step h1 h3; omega

omit H in
theorem steps_eq (a : S12.Address) : ((twin c P m x k' σ β L).sheet a).steps = (L a).flatMap (pieceWord c P m x k' σ a) := rfl

/-- The entered steps are the jumps. -/
theorem entered {a : S12.Address} (ha : a ∈ callers c) {q j u : ℕ} (hq : (L a)[q]? = some j) (hu : u < wide c k' j) :
    width c k' ((L a).take q) + u ∈ enteredOf c (twin c P m x k' σ β L) a ↔ ¬ ∃ t u, (requests c)[j]? = some (.sweep a t u) := by
  constructor
  · rintro h ⟨t, u', hs⟩
    obtain ⟨b, hb, h1⟩ := List.mem_filterMap.1 h
    split_ifs at h1 with h2
    obtain ⟨h2, h3, h4⟩ := h2
    obtain ⟨d, l, e, -, h5, -⟩ := P1920.child_some (H.draft.whole H.code) hb h2 h3
    have h6 : l ∈ P1302.entered c x a := P1596.mem_entered.2 ⟨b, hb, ⟨h2, h3, h4⟩, h5⟩
    obtain ⟨i, r, g1, g2, g3, g4⟩ := (H.st.entered_iff ha).1 h6
    obtain ⟨-, q', j', r', k1, k2, k3, -, -, -, k4⟩ := H.rep g1 g2
    have k4 := k4 k'
    rw [g3] at k1 k4
    have g4 : (pieceOf c x P m i r).first = l := g4
    have h7 : placeOf c P m x k' a l = width c k' ((L a).take q) + u := by
      have : (twin c P m x k' σ β L).born b = placeOf c P m x k' b.dropLast ((childStep x b).getD 0) := rfl
      rw [this, h5, h4] at h1
      exact Option.some.inj h1
    rw [← g4, k4] at h7
    obtain rfl := width_inj hq k1 hu (wide_jump k2 k3) h7
    rw [hq, Option.some.injEq] at k1
    subst k1
    rw [hs, Option.some.injEq] at k2
    subst k2
    simp [MosaicRequest.isJump] at k3
  · intro h
    rcases H.piece ha (List.mem_of_getElem? hq) with ⟨t, u, h1⟩ | ⟨r, l, h1, h2, h3, h4, h5, h6⟩
    · exact (h ⟨t, u, h1⟩).elim
    rw [wide_jump h1 h2] at hu
    obtain rfl : u = 0 := by omega
    obtain ⟨b, hb, ⟨g1, g2, g3⟩, g4⟩ := P1596.mem_entered.1 ((H.st.entered_iff ha).2 h6)
    refine List.mem_filterMap.2 ⟨b, hb, ?_⟩
    rw [ite_eq_left ⟨g1, g2, g3⟩]
    refine congrArg some ?_
    change placeOf c P m x k' b.dropLast ((childStep x b).getD 0) = _
    rw [g4, g3, Option.getD_some, ← h4, ((H.row a ha).first q j r hq h1).2 k', add_zero]

include F

theorem word_of (a : S12.Address) (ha : a ∈ callers c) {q j : ℕ} (hq : (L a)[q]? = some j) :
    (((twin c P m x k' σ β L).sheet a).steps.drop (width c k' ((L a).take q))).take (wide c k' j) = pieceWord c P m x k' σ a j :=
  word_cut (H.word_wide F.sound ha) hq

/-- The disks at the steps. -/
theorem fill_all {a : S12.Address} (ha : a ∈ callers c) (t : ℕ) (e : Item) (he : ((twin c P m x k' σ β L).sheet a).steps[t]? = some e) :
    if t ∈ enteredOf c (twin c P m x k' σ β L) a then e.2 = ⟨0, S03.pointDisk⟩ else e.2.1 = e.1.child := by
  obtain ⟨q, j, u, h1, rfl, h2, h3⟩ := word_mem (H.word_wide F.sound ha) he
  have h4 : (((L a).take q).map (wide c k')).sum + u ∈ enteredOf c (twin c P m x k' σ β L) a ↔ _ := H.entered (k' := k') ha h1 h2
  rcases H.piece ha (List.mem_of_getElem? h1) with ⟨t, v, g1⟩ | ⟨r, l, g1, g2, g3, g4, g5, -⟩
  · rw [ite_eq_right fun h => h4.1 h ⟨t, v, g1⟩]
    rw [word_sweep g1] at h3
    exact (sweep_fair H.sep F.sound F.one F.fine _ e (List.mem_of_getElem? h3)).child
  · rw [ite_eq_left (h4.2 fun ⟨t, v, h⟩ => by rw [g1, Option.some.injEq] at h; subst h; simp [MosaicRequest.isJump] at g2)]
    rw [wide_jump g1 g2] at h2
    obtain rfl : u = 0 := by omega
    rcases jump_or g2 with ⟨b, ε, rfl⟩ | h5
    · rw [word_bridge g1] at h3; cases h3; rfl
    · rw [word_ring g1 h5 g5] at h3; cases h3; rfl

theorem ring_word (a : S12.Address) (l : ℕ) : RingDrawn c P m x k' (ringAt c P m x a l) (ringRuns c P m x k' (ringAt c P m x a l)) ∧
    ((ringRuns c P m x k' (ringAt c P m x a l)).sum : ℤ) = ∑ i ∈ ringAt c P m x a l, ((outerOf c k' i : ℤ) + discOf c k' i) :=
  ring_drawn H.sep F (ring_apart H.draft a l)

theorem even_all {a : S12.Address} (ha : a ∈ callers c) (e : Item) (he : e ∈ ((twin c P m x k' σ β L).sheet a).steps) {s runs} (hs : e.1 = .face s runs) :
    |(runs.sum : ℝ) - runs.length| ≤ P' ^ (3/4 : ℝ) := by
  obtain ⟨j, hj, h1⟩ := List.mem_flatMap.1 he
  rcases H.piece ha hj with ⟨t, v, g1⟩ | ⟨r, l, g1, g2, g3, g4, g5, -⟩
  · rw [word_sweep g1] at h1
    exact (sweep_fair H.sep F.sound F.one F.fine _ e h1).even s runs hs
  · rcases jump_or g2 with ⟨b, ε, rfl⟩ | h5
    · rw [word_bridge g1, List.mem_singleton] at h1; subst h1; cases hs
    · rw [word_ring g1 h5 g5, List.mem_singleton] at h1; subst h1
      cases hs
      obtain ⟨h6, h7⟩ := H.ring_word F a l
      have h8 : ((ringRuns c P m x k' (ringAt c P m x a l)).sum : ℤ) - (ringRuns c P m x k' (ringAt c P m x a l)).length = ∑ i ∈ ringAt c P m x a l, discOf c k' i := by
        rw [h7, h6.length, Finset.sum_add_distrib]; push_cast; ring
      have h9 := F.ring (ringAt c P m x a l) (Finset.filter_subset _ _)
      rw [← h8] at h9
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h9
      exact h9

end Site
end CriticalFK.P2092

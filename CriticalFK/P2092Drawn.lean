import CriticalFK.P2092Fill

/-! P2092: every continuation of the twin blueprint is drawn with the data of its key. -/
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

theorem up_ring {r : MosaicRequest} (h : P865.isRing r = true) : P1923.isUp r = true := by
  cases r <;> simp_all [P865.isRing, P1923.isUp]

namespace Site
variable (H : Site c P m x σ β L) (F : Fit c P' k')
include H F

/-- **The twin is drawn.** -/
theorem drawn (hsame : ∀ j j' a ε ε', (requests c)[j]? = some (.bridge a ε) → (requests c)[j']? = some (.bridge a ε') →
      designatedStep x P (requests c) m a j = designatedStep x P (requests c) m a j' → val c k' (.bridge j) = val c k' (.bridge j'))
    {B'' : Blueprint} (A : Agree c (Kept c) (twin c P m x k' σ β L) B'') : Drawn c P m x P' k' B'' := by
  have G := H.st
  have addr : ∀ {j r}, (requests c)[j]? = some r → r.isSweep = true → r.address ∈ callers c ∧ j ∈ L r.address := fun {j r} h1 h2 => by
    have ha : r.address ∈ callers c := by
      have := P1302.address_caller (P1598.pc_mem (x := x) (P := P) (m := m) h1)
      rwa [P1598.pc_request] at this
    exact ⟨ha, (H.row _ ha).sweep j r h1 h2 rfl (sweep_piece G h1 h2).2.1⟩
  have sweep : ∀ {j a t u}, (requests c)[j]? = some (.sweep a t u) →
      ((B''.sheet a).steps.drop (placeOf c P m x k' a (stp c P m x a t))).take (durOf c k' j) = sweepWord k' (sweepRank (requests c) j) := fun {j a t u} h1 => by
    obtain ⟨ha, hj⟩ := addr h1 rfl
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hj
    have h2 := ((H.row a ha).first q j _ hq h1).2 k'
    have h3 := H.word_of F a ha hq
    rw [← h2, wide_sweep h1, word_sweep h1] at h3
    rw [A.steps a ha]; exact h3
  have jump : ∀ {j r}, (requests c)[j]? = some r → r.isJump = true → r.address ∈ callers c ∧ ∃ j' r', (requests c)[j']? = some r' ∧ r'.isJump = true ∧ r'.address = r.address ∧
      (pieceOf c x P m j' r').first = (pieceOf c x P m j r).first ∧ designatedStep x P (requests c) m r.address j' = some (pieceOf c x P m j r).first ∧
      ∀ e, pieceWord c P m x k' σ r.address j' = [e] → (B''.sheet r.address).steps[placeOf c P m x k' r.address (pieceOf c x P m j r).first]? = some e := fun {j r} h1 h2 => by
    obtain ⟨ha, q, j', r', g1, g2, g3, g4, g5, g6, g7⟩ := H.rep h1 h2
    refine ⟨ha, j', r', g2, g3, g4, g5, g6, fun e he => ?_⟩
    rw [A.steps _ ha, g7 k']
    exact word_get (H.word_wide F.sound ha) g1 he
  refine ⟨fun b hb h1 h2 => ?_, fun a ha => ?_, fun j a t u h => ?_, fun j a t u h b i hi => ?_, fun j a ε h => ?_, fun j r h hr => ?_, ?_, fun a ha => ?_, fun a i ha => ?_,
    fun j a t h b i hi => ?_, fun a ha e he s runs hs => ?_⟩
  · obtain ⟨d, l, e, -, h5, -⟩ := P1920.child_some (H.draft.whole H.code) hb h1 h2
    refine ⟨l, h5, ?_⟩
    rw [A.born]
    change placeOf c P m x k' b.dropLast ((childStep x b).getD 0) = _
    rw [h5]; rfl
  · rw [A.steps a ha, steps_eq, word_length (H.word_wide F.sound ha)]
    exact ((H.row a ha).stop.2 k').symm
  · rw [sweep h]; exact sweep_forget H.sep F.sound _
  · rw [sweep h, ← hi]; exact sweep_kept H.sep b i
  · obtain ⟨ha, j', r', g1, g2, g3, g4, g5, g6⟩ := jump h rfl
    obtain ⟨e, -, -, h1, h2⟩ := P1960.jump_get G.real h rfl
    obtain ⟨e', -, -, h1', h2'⟩ := P1960.jump_get G.real g1 g2
    rw [g4, g3, h1, Option.some.injEq] at h1'
    subst h1'
    rw [ite_eq_right (by simp [P1923.isUp])] at h2
    obtain ⟨s, n, h2⟩ := h2
    have g7 : ∃ ε', r' = .bridge a ε' := by
      rcases jump_or g2 with ⟨b, ε', rfl⟩ | h4
      · cases g3; exact ⟨ε', rfl⟩
      · rw [ite_eq_left (up_ring h4)] at h2'
        obtain ⟨s', runs, h2'⟩ := h2'
        rw [h2] at h2'; cases h2'
    obtain ⟨ε', rfl⟩ := g7
    have g8 := P1921.piece_desig G h rfl
    have g9 : σ j' = s := by
      rw [← H.side j' _ e g1 rfl (by rw [g4]; exact h1), h2]; rfl
    refine ⟨_, e, s, n, (val c k' (.bridge j')).toNat, ⟨0, S03.pointDisk⟩, g8, h1, h2, ?_, ?_⟩
    · exact g9 ▸ g6 _ (word_bridge g1)
    · rw [Int.toNat_of_nonneg (F.bridge _ _ _ g1)]
      exact hsame _ _ _ _ _ g1 h (g5.trans g8.symm)
  · obtain ⟨ha, j', r', g1, g2, g3, g4, g5, g6⟩ := jump h (P865.ring_jump hr).1
    obtain ⟨e, -, -, h1, h2⟩ := P1960.jump_get G.real h (P865.ring_jump hr).1
    obtain ⟨e', -, -, h1', h2'⟩ := P1960.jump_get G.real g1 g2
    rw [g4, g3, h1, Option.some.injEq] at h1'
    subst h1'
    rw [ite_eq_left (up_ring hr)] at h2
    obtain ⟨s, runs, h2⟩ := h2
    have g7 : P865.isRing r' = true := by
      rcases jump_or g2 with ⟨b, ε', rfl⟩ | h4
      · rw [ite_eq_right (by simp [P1923.isUp])] at h2'
        obtain ⟨s', k, h2'⟩ := h2'
        rw [h2] at h2'; cases h2'
      · exact h4
    have g9 : σ j' = s := by
      rw [← H.side j' _ e g1 g2 (by rw [g4, g3]; exact h1), h2]; rfl
    exact ⟨_, e, s, runs, _, ⟨0, S03.pointDisk⟩, P1921.piece_desig G h (P865.ring_jump hr).1, h1, h2, g9 ▸ g6 _ (word_ring g1 g7 g5), (H.ring_word F _ _).1⟩
  · rw [A.runs]; exact (ring_drawn H.sep F (mid_apart H.draft)).1
  · obtain ⟨h1, h2, h3⟩ := H.birth a 0 ha
    rw [A.source a h1]
    change ((if β a = a ∧ readsTarget c a then _ else 0 : ℕ) : ℤ) = _
    rw [ite_eq_left ⟨h2, h3⟩]; exact Int.toNat_of_nonneg (F.mark a 0 ha)
  · obtain ⟨h1, h2, h3⟩ := H.birth a _ ha
    refine ⟨(val c k' (.freshMark (Encodable.encode a) (i + 1))).toNat, A.list a h1 i _ ?_, Int.toNat_of_nonneg (F.mark a _ ha)⟩
    have h4 : i + 1 ≤ markMax c := List.le_sum_of_mem (List.mem_map.2 ⟨_, ha, rfl⟩)
    change (if β a = a then _ else [] : List ℕ)[i]? = _
    rw [ite_eq_left h2, List.getElem?_map, List.getElem?_range (by omega), Option.map_some, ite_eq_left ha]
  · have h1 : Held c a ⟨b, i⟩ := ⟨t, by rw [← h, ← hi]⟩
    have ha : a ∈ callers c := by
      have := P1302.address_caller (P1598.pc_mem (x := x) (P := P) (m := m) h)
      rwa [P1598.pc_request] at this
    rw [A.rest a ha ⟨_, h1⟩]
    exact rest_held H.sep H.term_uniq h1
  · rw [A.steps a ha] at he
    exact H.even_all F ha e he hs

end Site
end CriticalFK.P2092

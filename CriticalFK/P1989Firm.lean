import CriticalFK.P1981Jump
import CriticalFK.P1989Shapes
import CriticalFK.P1649Names

/-! P1989: `Ctx` holds for a regular sequence of charts. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1989
open I01 S08 P965 P873 P1514 P1649
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)
open P1981 (Env)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n : S12.Address}

/-- **`Ctx` for a regular sequence.** -/
theorem ctx_of (E : Env c Q M X) : Ctx c Q M X where
  alive n hn := .of_forall fun j => P1986.reads_alive (E.draft j) hn
  known n hn := .of_forall fun j => P1981.caller (E.draft j) hn
  caller n hn := P1981.reads_mem hn
  cut n hn t ht := .of_forall fun j => P1981.cut_le (E.draft j) ht
  order n hn t u ht hu := by
    rcases P1981.order E (P1981.reads_mem hn) ht hu with h | h | h
    · exact .inl (.of_forall h)
    · exact .inr (.of_forall fun j => (h j).not_lt)
    · exact .inr (.of_forall fun j => (h j).not_gt)
  sharp n hn y hy := (E.firm.tame n hn y hy).sharp E.firm.scale
  loose := E.loose
  tops n hn t u ht hu hl s := by
    refine (Settles.of_fixed (E.firm.tops n hn t u s ht hu)).congr (.of_forall fun j => ?_)
    obtain ⟨z, hz⟩ := P1981.state_at (E.draft j) (P1981.reads_mem hn) ht
    obtain ⟨w, hw⟩ := P1981.state_at (E.draft j) (P1981.reads_mem hn) hu
    have e : sideLen (X j) n (stp c Q M X n u j) s = (w.frame.sideList s).length := sideLen_eq hw s
    constructor
    · rintro ⟨v, ⟨w', h1, rfl⟩, z', h2, h3⟩
      cases hw.symm.trans h1
      exact ⟨z', w, h2, hw, by rw [← e]; exact h3⟩
    · rintro ⟨z', w', h1, h2, h3⟩
      cases hw.symm.trans h2
      exact ⟨_, ⟨w, hw, rfl⟩, z', h1, by rw [e]; exact h3⟩
  parent n hn := by
    rcases child_cases n with h | h | ⟨b, s, rfl⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨b, P1981.kid_reads (E.draft 0) hn, s, rfl⟩)
  births n hn s hs := by
    obtain ⟨i, r, K⟩ := P1981.kid E hs
    have hi := (K 0).get
    have hj := (K 0).jump
    have ha := (K 0).addr
    by_cases hu : P1923.isUp r
    · refine .inl (.of_forall fun j => ?_)
      obtain ⟨z, e, h1, h2⟩ := (K j).born
      rw [ite_eq_left hu] at h2
      obtain ⟨σ, runs, h2⟩ := h2
      exact ⟨e, σ, runs, by rw [← (K j).step]; exact h1.1.2, h2⟩
    · right
      have hb : ∀ j, ∃ z e, BornAt (X j) (Q j) c.key.requests (M j) n (child n s) i z e ∧ ∃ s k, e.step = .bridge s k := fun j => by
        obtain ⟨z, e, h1, h2⟩ := (K j).born
        rw [ite_eq_right hu] at h2
        exact ⟨z, e, h1, h2⟩
      obtain ⟨σ, h⟩ := P1981.bridge_side E hi ha hj (.of_forall fun j => by
        obtain ⟨z, e, h1, σ, k, h2⟩ := hb j
        obtain ⟨d, hd⟩ := P1981.caller (E.draft j) (P1981.reads_mem hn)
        exact ⟨d, z, e, σ, k, hd, h1.1, h2⟩)
      refine ⟨i, σ, .before hi ha hj, .after hi ha hj, h.mono fun j h => ?_⟩
      obtain ⟨z, e, h1, -⟩ := hb j
      obtain ⟨k, h3⟩ := h z e h1.1
      exact ⟨(K j).step, (P1981.after_stp E hi ha hj j).trans (congrArg (· + 1) (K j).step), z, e, k, h1, h3⟩
  sib n hn s s' hs hs' hne := by
    obtain ⟨i, r, K⟩ := P1981.kid E hs
    obtain ⟨i', r', K'⟩ := P1981.kid E hs'
    rcases P1981.order E (P1981.reads_mem hn) (.before (K 0).get (K 0).addr (K 0).jump) (.before (K' 0).get (K' 0).addr (K' 0).jump) with h | h | h
    · exact .inl (.of_forall fun j => by rw [← (K j).step, ← (K' j).step]; exact h j)
    · exact absurd (P1981.births (E.draft 0) hs hs' (by rw [← (K 0).step, ← (K' 0).step]; exact h 0)) hne
    · exact .inr (.of_forall fun j => by rw [← (K j).step, ← (K' j).step]; exact h j)
  roots := .of_forall fun j => by
    obtain ⟨d, hd⟩ := P1981.caller (E.draft j) (P1983.nil_mem (E.draft j))
    exact P1981.roots_apart hd

end CriticalFK.P1989

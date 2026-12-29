import CriticalFK.P1752Ring

/-! P1752: without a forgotten step, the place of a cut of a clock is a sum of recorded durations plus the
number of jumps before it. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1752
open I01

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Recorded duration of sweep number j of the requests. -/
def durOf (c : FiniteChartCode) (k : RawChartKey c) (j : ℕ) : ℕ :=
  (keyWord c k (sweepRank (reqs c) j)).length

def sweepSet (c : FiniteChartCode) : Finset ℕ :=
  (Finset.range (reqs c).length).filter fun j => ∃ b, (reqs c)[j]? = some b ∧ b.isSweep = true

theorem mem_sweepSet {j : ℕ} : j ∈ sweepSet c ↔ ∃ b, (reqs c)[j]? = some b ∧ b.isSweep = true := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
  obtain ⟨b, hb, -⟩ := h
  exact Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hb).1

theorem durOf_eq (hx : c.Realized x P m) {j : ℕ} {a : MosaicRequest} (ha : (reqs c)[j]? = some a)
    (hs : a.isSweep = true) : (pieceOf c x P m j a).first < (pieceOf c x P m j a).last ∧
      durOf c (rawChartKey c x P m) j = (pieceOf c x P m j a).last - (pieceOf c x P m j a).first := by
  have h := P1302.sweep_facts hx.1 (piece_valid hx ha).2 (by rw [P562.readMosaicPiece_request]; exact hs)
  refine ⟨h.1, ?_⟩
  unfold durOf
  rw [P562.raw_key_word, List.length_map, ← h.2.1]
  simp [actualSweep, P865.sweep_value (x := x) (P := P) (m := m) ha hs]

theorem clock_place (hx : c.Realized x P m) (hN : P1300.NoGap (finiteMosaicPieces x P c.key.requests m)) :
    ∀ (n i : ℕ) (a : MosaicRequest), (reqs c)[i]? = some a → (a.isSweep = true ∨ a.isJump = true) →
      (pieceOf c x P m i a).last = n →
      ∃ J ⊆ sweepSet c, ∃ G ⊆ Finset.range (reqs c).length, (a.isSweep = true → i ∈ J) ∧
        (∀ j ∈ J ∪ G, ∃ b, (reqs c)[j]? = some b ∧ (pieceOf c x P m j b).last ≤ n) ∧
        n = ∑ j ∈ J, durOf c (rawChartKey c x P m) j + G.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i a ha hc hn
    have hp := (piece_valid hx ha).2
    have hlt : (pieceOf c x P m i a).first < n := by
      rcases hc with hs | hj
      · exact hn ▸ (durOf_eq hx ha hs).1
      · obtain ⟨_, -, h, -⟩ := P1302.jump_facts hx.1 hp (by rw [P562.readMosaicPiece_request]; exact hj)
        omega
    have hil : i ∈ Finset.range (reqs c).length := Finset.mem_range.2 (List.getElem?_eq_some_iff.1 ha).1
    obtain ⟨J, hJ, G, hG, hle, hs⟩ : ∃ J ⊆ sweepSet c, ∃ G ⊆ Finset.range (reqs c).length,
        (∀ j ∈ J ∪ G, ∃ b, (reqs c)[j]? = some b ∧ (pieceOf c x P m j b).last ≤ (pieceOf c x P m i a).first) ∧
        (pieceOf c x P m i a).first = ∑ j ∈ J, durOf c (rawChartKey c x P m) j + G.card := by
      rcases Nat.eq_zero_or_pos (pieceOf c x P m i a).first with h0 | h0
      · exact ⟨∅, by simp, ∅, by simp, by simp, by simp [h0]⟩
      · obtain ⟨q, hq, -, hc', hl⟩ := hN _ hp h0
        obtain ⟨j, hj, he⟩ := P1302.piece_read hq
        rw [he] at hl
        obtain ⟨J, hJ, G, hG, -, h1, h2⟩ := ih _ hlt j _ hj hc' hl
        exact ⟨J, hJ, G, hG, h1, h2⟩
    have hni : i ∉ J ∪ G := fun h => by
      obtain ⟨b, hb, h1⟩ := hle i h
      obtain rfl := Option.some.inj (ha.symm.trans hb)
      omega
    rw [Finset.mem_union, not_or] at hni
    have key : ∀ j ∈ insert i (J ∪ G), ∃ b, (reqs c)[j]? = some b ∧ (pieceOf c x P m j b).last ≤ n := by
      intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact ⟨a, ha, hn.le⟩
      · obtain ⟨b, hb, h1⟩ := hle j hj
        exact ⟨b, hb, h1.trans hlt.le⟩
    by_cases h : a.isSweep = true
    · refine ⟨insert i J, Finset.insert_subset (mem_sweepSet.2 ⟨a, ha, h⟩) hJ, G, hG, by simp, ?_, ?_⟩
      · rw [Finset.insert_union]; exact key
      · have := (durOf_eq hx ha h).2
        rw [Finset.sum_insert hni.1]; omega
    · refine ⟨J, hJ, insert i G, Finset.insert_subset hil hG, fun h' => absurd h' h, ?_, ?_⟩
      · rw [Finset.union_insert]; exact key
      · obtain ⟨_, -, h1, -⟩ := P1302.jump_facts hx.1 hp
          (by rw [P562.readMosaicPiece_request]; exact hc.resolve_left h)
        rw [Finset.card_insert_of_notMem hni.2]; omega

end CriticalFK.P1752

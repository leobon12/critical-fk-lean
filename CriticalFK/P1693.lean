import CriticalFK.P1693Rank
import CriticalFK.P1693Index
import CriticalFK.P560Plan

/-! P1693: `P560.Gap4`: the limit tree and the limiting axes determine the modes and the trees of all entries of sweeps. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1693
open I01 P560

/-- Ranks which belong to no sweep have no entries. -/
theorem entries_none {c : FiniteChartCode} {s : ℕ} (h : ¬ IsRank c s) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    entries x P c.key.requests m s = [] := by
  cases hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s with
  | none => rw [entries, hp]; rfl
  | some p =>
    obtain ⟨i, n, y, z, h1, h2, -⟩ := piece_rank hp
    exact absurd ⟨i, n, y, z, h1, h2⟩ h

theorem flatMap_ranks (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (ss : List ℕ) :
    ss.flatMap (entries x P c.key.requests m) = (ss.filter fun s => decide (IsRank c s)).flatMap (entries x P c.key.requests m) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    by_cases h : IsRank c s
    · rw [List.filter_cons_of_pos (by simpa using h), List.flatMap_cons, List.flatMap_cons, ih]
    · rw [List.filter_cons_of_neg (by simpa using h), List.flatMap_cons, entries_none h, List.nil_append, ih]

theorem Gap4_of : CriticalFK.P560.Gap4 := by
  intro c _ P x m P' x' m' t C C' h h' hC b i hT
  rcases index_cases c b i hT with ⟨ss, r, hs⟩ | hs
  swap
  · obtain ⟨h1, h2⟩ := entry_none h (.of_forall fun j => (hs _ _ _ (h.real j)).1) (.of_forall fun j => (hs _ _ _ (h.real j)).2)
    obtain ⟨h3, h4⟩ := entry_none h' (.of_forall fun j => (hs _ _ _ (h'.real j)).1) (.of_forall fun j => (hs _ _ _ (h'.real j)).2)
    exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  set ss' := ss.filter fun s => decide (IsRank c s) with hss
  have hs' : ∀ s ∈ ss', IsRank c s := fun s hs => by simpa using (List.mem_filter.1 hs).2
  have hsort : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
      cutEntry c x P m b i = (sorted c x P m ss')[r]?.join ∧ cutSign c x P m b i = none := fun x P m hR => by
    have h1 := hs x P m hR
    rw [flatMap_ranks] at h1
    exact h1
  by_cases hne : ss' = []
  · have h0 : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m → cutEntry c x P m b i = none := fun x P m hR => by
      rw [(hsort x P m hR).1, hne, sorted, List.flatMap_nil, List.mergeSort_nil]; rfl
    obtain ⟨h1, h2⟩ := entry_none h (.of_forall fun j => h0 _ _ _ (h.real j)) (.of_forall fun j => (hsort _ _ _ (h.real j)).2)
    obtain ⟨h3, h4⟩ := entry_none h' (.of_forall fun j => h0 _ _ _ (h'.real j)) (.of_forall fun j => (hsort _ _ _ (h'.real j)).2)
    exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  · obtain ⟨κ, l, hκ, hl⟩ := ranks_long h hs' hne r
    have key : ∀ {P x m C}, Run c P x m t C → (ranks t C.1.2.2 ss' κ)[r]? = some l → C.2.1 b i = modeAt (t l) ∧ C.2.2 b i = P1163.subtree l t :=
      fun {P x m C} h hl => entry_at h ((rank_ev h hs' hκ hl).mono fun j hj => by rw [(hsort _ _ _ (h.real j)).1, hj]; rfl)
        (.of_forall fun j => (hsort _ _ _ (h.real j)).2)
    obtain ⟨h1, h2⟩ := key h hl
    obtain ⟨h3, h4⟩ := key h' (by rw [← hC]; exact hl)
    exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩

end CriticalFK.P1693
#check (CriticalFK.P1693.Gap4_of : CriticalFK.P560.Gap4)
#print axioms CriticalFK.P1693.Gap4_of

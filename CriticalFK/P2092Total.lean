import CriticalFK.P2092Fill
import CriticalFK.P2092Seq

/-! P2092: the two lengths of a ring which is drawn with a key, and their pairs along the sequence. -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P2092
open I01 P1402 P1893 P1987
open P1302 (callers childStep readsTarget stopStep)
open P1751 (requests)
open P1752 (pieceOf isCut outerOf durOf sweepSet)

/-- The slices of a list make up the list. -/
theorem slices_sum (S : Finset ℕ) (lo hi n : ℕ → ℕ) (h1 : ∀ i ∈ S, lo i < hi i) (h2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) :
    ∀ runs : List ℕ, runs.length = ∑ i ∈ S, n i → runs.sum = ∑ j ∈ S, ((runs.drop (∑ i ∈ S.filter (fun i => hi i ≤ lo j), n i)).take (n j)).sum := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro runs hl
    rcases S.eq_empty_or_nonempty with rfl | hne
    · have : runs = [] := List.length_eq_zero_iff.1 (by simpa using hl)
      simp [this]
    obtain ⟨j, hj, hmax⟩ := S.exists_max_image lo hne
    have h3 : ∀ i ∈ S, i ≠ j → hi i ≤ lo j := fun i hi' hne => (h2 i hi' j hj hne).resolve_right fun h => by
      have := hmax i hi'; have := h1 j hj; omega
    have hsum : ∑ i ∈ S.erase j, n i + n j = runs.length := by rw [hl, Finset.sum_erase_add _ _ hj]
    set N := ∑ i ∈ S.erase j, n i with hN
    have g := ih (S.erase j) (Finset.erase_ssubset hj) (fun i hi => h1 i (Finset.mem_of_mem_erase hi))
      (fun i hi i' hi' => h2 i (Finset.mem_of_mem_erase hi) i' (Finset.mem_of_mem_erase hi')) (runs.take N) (by rw [List.length_take]; omega)
    rw [← Finset.sum_erase_add _ _ hj, ← List.sum_take_add_sum_drop runs N, g]
    congr 1
    · refine Finset.sum_congr rfl fun i hi' => ?_
      obtain ⟨hij, hi'S⟩ := Finset.mem_erase.1 hi'
      have e : S.filter (fun i' => hi i' ≤ lo i) = (S.erase j).filter fun i' => hi i' ≤ lo i := by
        ext i'
        simp only [Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun h => ⟨⟨?_, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
        rintro rfl
        have := h1 i' hj; have := h1 i hi'S; have := hmax i hi'S; have := h.2; omega
      rw [e]
      set a := ∑ i' ∈ (S.erase j).filter fun i' => hi i' ≤ lo i, n i' with ha
      have h6 : a + n i ≤ N := by
        rw [hN, ha, add_comm, ← Finset.sum_insert (s := (S.erase j).filter fun i' => hi i' ≤ lo i) (a := i) (f := n)]
        · exact Finset.sum_le_sum_of_subset (Finset.insert_subset hi' (Finset.filter_subset _ _))
        · intro h; have := (Finset.mem_filter.1 h).2; have := h1 i hi'S; omega
      rw [List.drop_take, List.take_take, min_eq_left (by omega)]
    · have e : S.filter (fun i' => hi i' ≤ lo j) = S.erase j := by
        ext i'
        simp only [Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun h => ⟨?_, h.1⟩, fun h => ⟨h.2, h3 i' h.2 h.1⟩⟩
        rintro rfl
        have := h1 i' hj; have := h.2; omega
      rw [e, List.take_of_length_le (by rw [List.length_drop]; omega)]

/-- The inner length of a drawn ring. -/
theorem ring_total {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {k' : RawChartKey c} {S : Finset ℕ} {runs : List ℕ} (h : Apart c P m x S)
    (R : RingDrawn c P m x k' S runs) : (runs.sum : ℤ) = ∑ i ∈ S, ((outerOf c k' i : ℤ) + discOf c k' i) := by
  let lo : ℕ → ℕ := fun i => ((requests c)[i]?.map fun r => (pieceOf c x P m i r).outerStart).getD 0
  let hi : ℕ → ℕ := fun i => ((requests c)[i]?.map fun r => (pieceOf c x P m i r).outerStop).getD 0
  have hcut : ∀ j ∈ S, cutOf c P m x k' S j = ∑ i ∈ S.filter (fun i => hi i ≤ lo j), outerOf c k' i := fun j hj => by
    obtain ⟨s, h2, -⟩ := h.1 j hj
    refine Finset.sum_congr (Finset.filter_congr fun i hi' => ?_) fun i hi' => rfl
    obtain ⟨r, h1, -⟩ := h.1 i hi'
    simp [lo, hi, h1, h2]
  rw [slices_sum S lo hi (outerOf c k') (fun i hi' => by
      obtain ⟨r, h1, -, h3⟩ := h.1 i hi'
      simpa [lo, hi, h1] using h3) (fun i hi' j hj hne => by
        obtain ⟨r, h1, -⟩ := h.1 i hi'
        obtain ⟨s, h2, -⟩ := h.1 j hj
        simpa [lo, hi, h1, h2] using h.2 i hi' j hj hne r s h1 h2) runs R.length, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [← hcut j hj]; exact R.sums j hj

theorem Duo.sum {T : Set Pair} (D : Duo T) {S : Finset ℕ} {f f' : ℕ → ℕ → ℤ} (h : ∀ j ∈ S, (f j, f' j) ∈ T) :
    (fun i => ∑ j ∈ S, f j i, fun i => ∑ j ∈ S, f' j i) ∈ T := by
  induction S using Finset.induction_on with
  | empty => simpa using D.const 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact D.add (h a (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

namespace Tandem
variable {c : FiniteChartCode} {Q Q' : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {K : ℕ → RawChartKey c} {s : ChartScales}
variable (H : Tandem c Q Q' M X K s)
include H

/-- The outer length of a ring. -/
theorem ring_out (A : Set ℕ) (S : Finset ℕ) (hS : ∀ j ∈ S, ∃ r, (requests c)[j]? = some r ∧ r.isChunk = true ∧ chunkRank (requests c) j ∉ A) {f f' : ℕ → ℕ}
    (h : ∀ᶠ i in atTop, f i = ∑ j ∈ S, outerOf c (mineOf c Q M X i) j ∧ f' i = ∑ j ∈ S, outerOf c (K i) j) : Tied (Group c A (mineOf c Q M X) K) f f' := by
  have D := H.duo A
  refine D.congr _ (Duo.sum D (S := S) (f := fun j i => (outerOf c (mineOf c Q M X i) j : ℤ)) (f' := fun j i => (outerOf c (K i) j : ℤ)) fun j hj => ?_) _
    (h.mono fun i hi => ?_) (h.mono fun i hi => ?_)
  · obtain ⟨r, h1, h2, h3⟩ := hS j hj
    exact D.nat_mem (H.outer_tied A h1 h2 h3)
  · simp only [hi.1]; push_cast; rfl
  · simp only [hi.2]; push_cast; rfl

/-- The inner length of a ring. -/
theorem ring_in (A : Set ℕ) (S : Finset ℕ) (hS : ∀ j ∈ S, ∃ r, (requests c)[j]? = some r ∧ r.isChunk = true ∧ chunkRank (requests c) j ∈ A) {f f' : ℕ → ℕ}
    (h : ∀ᶠ i in atTop, (f i : ℤ) = ∑ j ∈ S, ((outerOf c (mineOf c Q M X i) j : ℤ) + discOf c (mineOf c Q M X i) j) ∧
      (f' i : ℤ) = ∑ j ∈ S, ((outerOf c (K i) j : ℤ) + discOf c (K i) j)) : Tied (Group c A (mineOf c Q M X) K) f f' := by
  have D := H.duo A
  refine D.congr _ (Duo.sum D (S := S) (f := fun j i => (outerOf c (mineOf c Q M X i) j : ℤ) + discOf c (mineOf c Q M X i) j)
    (f' := fun j i => (outerOf c (K i) j : ℤ) + discOf c (K i) j) fun j hj => ?_) _ (h.mono fun i hi => hi.1.symm) (h.mono fun i hi => hi.2.symm)
  obtain ⟨r, h1, h2, h3⟩ := hS j hj
  have e : ∀ k : RawChartKey c, 1 ≤ val c k (.outer (chunkRank (requests c) j)) →
      val c k (.outer (chunkRank (requests c) j)) + dsc c k (chunkRank (requests c) j) = (outerOf c k j : ℤ) + discOf c k j := fun k hk => by
    have : (outerOf c k j : ℤ) = val c k (.outer (chunkRank (requests c) j)) := Int.toNat_of_nonneg (zero_le_one.trans hk)
    rw [this]; rfl
  exact D.congr _ (H.inner_tied A h1 h2 h3) _ (.of_forall fun i => e _ (own_slice H.run.sep (H.run.draft i) H.nodup h1 h2).1)
    (H.fit.mono fun i hi => e _ (hi.outer j r h1 h2).1)

end Tandem
end CriticalFK.P2092

import CriticalFK.P1987Plan
import CriticalFK.P1736
import CriticalFK.P2090Marks
import CriticalFK.P2090Seq

/-! P2090: `P1987.Gap3`, **THE MARKS CAN BE PUT**: each mark goes to the middle of the step (or of the outer edge) at which the key k' has the cut. -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P2090
open I01 P1402 P1893 P1987
open P1302 (callers stopStep)
open P1751 (requests)
open P1752 (outerOf durOf sweepSet pieceOf isCut ringId spotAt timeAt spots Mark useI useA useB use_spec oS dS)
open P1921 (St)

variable {c : FiniteChartCode}

theorem Gap3_of : CriticalFK.P1987.Gap3 := by
  intro c hc bound P hP hlim ok _ s hs J M X J' K H
  have G : ∀ i, St c (P (J i)) (M i) (X i) := fun i => P1921.st_of ((H.chart.good i).2.1.whole (H.code i))
  have hn : c.key.schema.first.Nodup := P1736.schema_nodup (G 0).real
  filter_upwards [outer_ev hP hlim hs H hn, dur_ev hP hlim hs H hn, clock_ev hP hlim hs H hn, ring_ev hP hlim hs H hn] with i a1 a2 a3 a4
  have hx := (H.chart.good i).2.1
  refine ⟨newSeeds c (P (J i)) (M i) (X i) (P (J' i)) (K i), ⟨(H.chart.good i).1.1, (H.chart.good i).1.2⟩,
    marked_of hx (H.code i) (H.proper i) (hP _) a2 (fun j r h => a1 j (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h).1) r h) ?_⟩
  intro j r b lo hi n h hb
  have hj : j ∈ Finset.range (requests c).length := Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h).1
  obtain ⟨hI, hf, -⟩ := P1752.spot_floor (G i).real h hb
  have ht0 : (0:ℝ) ≤ mosaicTime (M i) (.mark lo hi n) := hI.1.trans hI.2.2.1.le
  have hfl := (Nat.floor_eq_iff (mul_nonneg (P1752.spotLen_nonneg (hP (J i)) _) ht0)).1 hf.symm
  by_cases hr : isCut r = true
  · obtain ⟨R, hj'⟩ := ring_ok (G i) h hr
    obtain ⟨hown, hlt⟩ := cut_facts (G i) (H.proper i) h hr hb
    have hlen : P1752.spotLen (P (J i)) (spotAt (pieceOf c (X i) (P (J i)) (M i) j r) b) =
        ((∑ q ∈ ringNamed c (P (J i)) (M i) (X i) (ringId c (X i) (P (J i)) (M i) j r), outerOf c (keyOf c (P (J i)) (M i) (X i)) q : ℕ) : ℝ) := by
      rw [R.total, P1752.spot_cut hr]; rfl
    rw [goal, ite_eq_left hr]
    refine a4 j hj b _ (Finset.mem_powerset.2 fun q hq => ?_) (before c (P (J i)) (M i) (X i) _ (spotAt (pieceOf c (X i) (P (J i)) (M i) j r) b).1) (Finset.mem_powerset.2 (Finset.filter_subset _ _)) r lo hi n h hb hI.1 hI.2.1 R.slices
      (R.before_ne hown hlt) _ hI.2.2.1 hI.2.2.2 ?_ ?_
    · obtain ⟨r', g1, -⟩ := R.slices q hq
      exact Finset.mem_range.2 (List.getElem?_eq_some_iff.1 g1).1
    · rw [hown, ← hlen]; exact hfl.1
    · rw [hown, ← hlen]; exact hfl.2
  · have hr' : isCut r = false := by simpa using hr
    obtain ⟨T, hT, g, hg, h1⟩ := place_parts c (P (J i)) (M i) (X i) r.address (spotAt (pieceOf c (X i) (P (J i)) (M i) j r) b).1
    have hown := place_own hx (H.code i) h hr' hb
    rw [h1] at hown
    have hlen := clock_len (c := c) (P := P (J i)) (m := M i) (x := X i) (i := j) hr' hb
    rw [goal, ite_eq_right hr, h1]
    refine a3 j hj b T (Finset.mem_powerset.2 hT) g (Finset.mem_range.2 (Nat.lt_succ_of_le hg)) r lo hi n h hb hI.1 hI.2.1 _ hI.2.2.1 hI.2.2.2 ?_ ?_
    · rw [hown, ← hlen]; exact hfl.1
    · rw [hown, ← hlen]; exact hfl.2

#print axioms Gap3_of
end CriticalFK.P2090

import CriticalFK.P1830Plan
import CriticalFK.P1828Parity
import CriticalFK.P192Placed

/-! P1837: `P1830.Gap4`, the parity rule for the blue sides of the loops of one finite map. `P1828.pair_parity` is the rule for a map
whose loops have combinatorial sides; `P1828.sides_exist` gives these for the chosen representatives. The sides are carried to every
labelled map by a relabelling of the darts. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1837
open ST1 S03 P84

variable {n : ℕ+}

/-- The combinatorial sides of a loop are carried along a relabelling. -/
theorem sides_relabel {M N : Decorated n} (r : P70.MapRelabelling M N) (t : Flag n) {A B bl : Flag n → Prop}
    (H : Sides N (comp N (r.flags t)) A B bl) :
    Sides M (comp M t) (fun u => A (r.flags u)) (fun u => B (r.flags u)) (fun u => bl (r.flags u)) := by
  have hc : ∀ u, comp M u = comp M t ↔ comp N (r.flags u) = comp N (r.flags t) := fun u => by
    rw [SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq]
    refine ⟨P192.reach_relabel r, fun h => ?_⟩
    have h1 := P192.reach_relabel (P192.reverse r) h
    have e : ∀ v, (P192.reverse r).flags (r.flags v) = v := fun v => Prod.ext (r.darts.symm_apply_apply v.1) rfl
    rwa [e, e] at h1
  have ho : ∀ u, Occ N (r.flags u) ↔ Occ M u := fun u => (r.occupied u.1).symm
  exact {
    cover := fun u => by rw [hc]; exact H.cover _
    ab := fun u => H.ab _
    al := fun u h h' => H.al _ h ((hc u).1 h')
    bL := fun u h h' => H.bL _ h ((hc u).1 h')
    a1 := fun u h => by rw [r.across_map]; exact H.a1 _ h
    b1 := fun u h => by rw [r.across_map]; exact H.b1 _ h
    aS := fun u h => by rw [r.seam_map]; exact H.aS _ h
    bS := fun u h => by rw [r.seam_map]; exact H.bS _ h
    other := fun u => by rw [r.otherSeam_map]; exact H.other _
    abl := fun u h => H.abl _ h
    bbl := fun u h => H.bbl _ h
    lbl := fun u h => (H.lbl _ ((hc u).1 h)).trans (ho u) }

/-- Every loop of every labelled map has combinatorial sides. -/
theorem sides_all (M : Decorated n) (L : Interface M.1.val M.2) : ∃ A B bl, Sides M L A B bl := by
  let q : ST1.F n := Quotient.mk _ M
  obtain ⟨p, h1, h2, h3, h4⟩ : Isom M (representative q) := isom_symm (Quotient.exact (Quotient.out_eq q))
  let r : P70.MapRelabelling M (representative q) := ⟨p, h1, h2, h3, h4⟩
  obtain ⟨A, B, bl, H⟩ := P1828.sides_exist q (comp (representative q) (r.flags L.out))
  have h := sides_relabel r L.out H
  rw [show comp M L.out = L from Quot.out_eq L] at h
  exact ⟨_, _, _, h⟩

theorem facts_all (M : Decorated n) : SideFacts M := sideFacts_of (P70.tutteSphere_relation M)

theorem Gap4_of : CriticalFK.P1830.Gap4 := by
  intro n M L m hLm
  have hL : comp M L.out = L := Quot.out_eq L
  have hm : comp M m.out = m := Quot.out_eq m
  have h := P1828.pair_parity (facts_all M) (sides_all M) hLm
    (p := flagInclusion M.1.val L.out (segmentPoint M.2 L.out 0))
    (q := flagInclusion M.1.val m.out (segmentPoint M.2 m.out 0)) ⟨_, hL, 0, rfl⟩ ⟨_, hm, 0, rfl⟩
  have eL : ∀ K, K ≠ L → (P1830.blueCorner M L ∈ blueSide M K ↔
      flagInclusion M.1.val L.out (segmentPoint M.2 L.out 0) ∈ blueSide M K) :=
    fun K hK => P1828.side_flag (by rw [hL]; exact hK.symm) _ _
  have em : ∀ K, K ≠ m → (P1830.blueCorner M m ∈ blueSide M K ↔
      flagInclusion M.1.val m.out (segmentPoint M.2 m.out 0) ∈ blueSide M K) :=
    fun K hK => P1828.side_flag (by rw [hm]; exact hK.symm) _ _
  rw [em L hLm, eL m hLm.symm, ← h, P1828.between]
  refine iff_of_eq (congrArg (fun s : Finset (Interface M.1.val M.2) => Even s.card) (Finset.filter_congr fun K _ => ?_))
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [eL K h1, em K h2]

end CriticalFK.P1837
#print axioms CriticalFK.P1837.Gap4_of
#check (CriticalFK.P1837.Gap4_of : CriticalFK.P1830.Gap4)

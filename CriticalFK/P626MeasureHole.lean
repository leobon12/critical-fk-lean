import CriticalFK.P626Hole
import CriticalFK.P626ChartOrder
import CriticalFK.P625Collar

/-! Assembly from equality of the actual boundary measures in physical space. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P626
open S49 ST3

theorem hole_of_boundary_measures {h : PField} {Γ : LoopCollection} {L : Loop}
    (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin)
    (h0 : S08.surroundsZero L)
    (hΓ : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple)
    (hg : P47.CriticalGood h) (hfin : mass 2 h < ⊤)
    {p q : ℂ} {a b : ℂ → ℂ}
    (ha : RingChart ‖q‖ (outside pWin L) (flat L.trace) p a)
    (hb : RingChart 0 (inside L) (flat L.trace) p b)
    (hlim : Tendsto (fun u => pt (a u)) (𝓝[ring ‖q‖] q) (𝓝 (pt 1)))
    (hlen : 0 < perim 2 (chg 2 pWin b h) ∧ perim 2 (chg 2 pWin b h) < ⊤)
    (hcircle : S04.CircleLength (circleLen 2 (chg 2 pWin b h))
      (perim 2 (chg 2 pWin b h)).toReal)
    (hmatch : ∀ n, ‖q‖ ≤ radius n →
      (circleLen 2 (chg 2 pWin b h)).map b =
        (circleLen 2 (chg 2 (ringWin (radius n)) a h)).map a) :
    ∃ O I, LoopHole pWin (pt 1) h Γ L p O I := by
  apply hole_of_chart_lengths hs hsub h0 hΓ hg hfin ha hb hlim hlen hcircle
  intro n hn
  have hν := P625.length_supported (chg 2 (ringWin (radius n)) a h)
  obtain ⟨H, hm⟩ := boundary_labels_match
    (ENNReal.toReal_pos hlen.1.ne' hlen.2.ne) hcircle hν
    (ha.cont.mono subset_union_right) (hb.cont.mono subset_union_right)
    (ha.inj.mono subset_union_right) (hb.inj.mono subset_union_right)
    (ha.edge.trans hb.edge.symm) (hmatch n hn)
    (hb.root.trans ha.root.symm) (disk_chart_reverse_order hs hsub h0 ha hb)
  refine ⟨?_, hm⟩
  exact H.2.1.trans (ENNReal.ofReal_toReal hlen.2.ne)

end CriticalFK.P626

#print axioms CriticalFK.P626.hole_of_boundary_measures

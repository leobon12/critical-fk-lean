import CriticalFK.P626Area
import CriticalFK.P626OuterLoops
import CriticalFK.P612Rims
import CriticalFK.P91Circle
import IGBlueprint.Lib.N30_1Disk

/-! Assembly of a disk cut from the two boundary lengths. Charts need only
be specified on their domains; all outside values are allowed to be junk. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P626
open S49 ST3

theorem disk_inside_subset {L : Loop} (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) : inside L ⊆ points pWin := by
  have hp : pole ∉ L.trace := by
    intro h
    obtain ⟨z, -, he⟩ := hsub h
    exact OnePoint.coe_ne_infty z he
  have hD : P39.planeTrace L ⊆ closedBall (0 : ℂ) 1 := by
    intro z hz
    obtain ⟨w, hw, he⟩ := hsub hz
    rw [P615.points_ringWin] at hw
    rw [← OnePoint.coe_injective he]
    exact mem_closedBall_zero_iff.2 hw.2.le
  intro z hz
  rw [P615.points_ringWin, P615.ring_zero]
  refine ⟨?_, hz.2⟩
  exact Lib.N30_1Disk.jordanIn_subset_ball (P39.planeTrace_jordan hs hp) hD
    (P615.flat_interior hs hp ▸ hz.1)

theorem inner_loopsThrough {L : Loop} (hs : L.IsSimple)
    (hp : pole ∉ L.trace) (h0 : S08.surroundsZero L)
    {p : ℂ} {b : ℂ → ℂ}
    (hb : RingChart 0 (inside L) (flat L.trace) p b)
    {Γ : LoopCollection} (hΓ : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple) :
    ∃ Δ, LoopsThrough b (ring 0) (pt '' inside L) Γ Δ := by
  have hpL : p ∈ flat L.trace := by
    rw [← hb.edge, ← hb.root]
    exact mem_image_of_mem b (show (1 : ℂ) ∈ S04.boundaryCircle from norm_one)
  obtain ⟨c, Δ, hc, hΔ⟩ := inner_chart_loops hs hp h0 hpL hΓ
  have he := P612.inner_chart_unique hs hp h0 hc hb
  exact ⟨Δ, P612.loopsBy_congr
    (P612.atInfinity_eqOn (he.mono subset_union_left)) hΔ⟩

theorem outer_chart_unique {L : Loop} (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    {p : ℂ} {r s : ℝ} {a b : ℂ → ℂ}
    (ha : RingChart r (outside pWin L) (flat L.trace) p a)
    (hb : RingChart s (outside pWin L) (flat L.trace) p b) :
    r = s ∧ EqOn a b (ring r ∪ S04.boundaryCircle) := by
  have hpL : p ∈ flat L.trace := by
    rw [← ha.edge, ← ha.root]
    exact mem_image_of_mem a (show (1 : ℂ) ∈ S04.boundaryCircle from norm_one)
  obtain ⟨t, c, hc⟩ := P615.exists_outer hs hsub h0 hpL
  have hi := P612.full_outer_inj hsub hc
  obtain ⟨hr, hea⟩ := P615.chart_unique hc.toRingChart hc.full hi ha
  obtain ⟨hs', heb⟩ := P615.chart_unique hc.toRingChart hc.full hi hb
  have hrs := hr.trans hs'.symm
  refine ⟨hrs, ?_⟩
  rw [← hrs] at heb
  exact hea.trans heb.symm

theorem outer_loopsThrough {L : Loop} (hs : L.IsSimple)
    (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    {p : ℂ} {r : ℝ} {a : ℂ → ℂ}
    (ha : RingChart r (outside pWin L) (flat L.trace) p a)
    {Γ : LoopCollection} (hΓ : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple) :
    ∃ Δ, LoopsThrough a (ring r) (pt '' outside pWin L) Γ Δ := by
  have hpL : p ∈ flat L.trace := by
    rw [← ha.edge, ← ha.root]
    exact mem_image_of_mem a (show (1 : ℂ) ∈ S04.boundaryCircle from norm_one)
  obtain ⟨q, c, Δ, hc, -, hΔ⟩ := outer_chart_loops hs hsub h0 hpL hΓ
  obtain ⟨hr, he⟩ := outer_chart_unique hs hsub h0 hc ha
  have he' : EqOn c a (ring r) := by
    rw [← hr]
    exact he.mono subset_union_left
  rw [hr] at hΔ
  exact ⟨Δ, P612.loopsBy_congr (P612.atInfinity_eqOn he') hΔ⟩

/-- All geometric, area, multiplicity and all-chart clauses of `LoopHole`
follow from matched length labels in one pair of normalized charts. -/
theorem hole_of_chart_lengths {h : PField} {Γ : LoopCollection} {L : Loop}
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
      perim 2 (chg 2 (ringWin (radius n)) a h) = perim 2 (chg 2 pWin b h) ∧
      ∀ t : ℝ, b (label 2 (chg 2 pWin b h) t) =
        a (label 2 (chg 2 (ringWin (radius n)) a h) (-t))) :
    ∃ O I, LoopHole pWin (pt 1) h Γ L p O I := by
  have hp : pole ∉ L.trace := by
    intro h
    obtain ⟨z, -, he⟩ := hsub h
    exact OnePoint.coe_ne_infty z he
  obtain ⟨Δ, hΔ⟩ := inner_loopsThrough hs hp h0 hb hΓ
  obtain ⟨Ξ, hΞ⟩ := outer_loopsThrough hs hsub h0 ha hΓ
  have hinside := disk_inside_subset hs hsub
  have hmass : mass 2 (chg 2 pWin b h) < ⊤ := by
    unfold S49.mass
    rw [critical_area_total (ringChart_conf hb hinside) hg,
      P615.points_ringWin, hb.image]
    exact (measure_mono (subset_univ _)).trans_lt hfin
  refine ⟨(q, rimFields a q h, Ξ), (chg 2 pWin b h, Δ),
    ⟨hs, h0, hsub, ⟨b, hb, rfl, hΔ, inner_area_map hb hinside hg⟩,
      ⟨a, ha, hlim, rfl, hΞ, rim_area_map ha hg⟩, ?_,
      ⟨⟨hlen.1, hlen.2, hmass⟩, hcircle⟩⟩⟩
  intro n hn
  dsimp only
  rw [rimFields, if_pos hn]
  refine ⟨(hmatch n hn).1, ?_⟩
  intro a' b' ha' hb' t
  have hba := P612.inner_chart_unique hs hp h0 hb' hb
  have haa := (outer_chart_unique hs hsub h0 ha' ha).2
  have hbi : label 2 (chg 2 pWin b h) t ∈ S04.boundaryCircle :=
    P91.label_mem (circleLen 2 (chg 2 pWin b h)) norm_one t
  have hao : label 2 (chg 2 (ringWin (radius n)) a h) (-t) ∈ S04.boundaryCircle :=
    P91.label_mem (circleLen 2 (chg 2 (ringWin (radius n)) a h)) norm_one (-t)
  rw [hba (Or.inr hbi), haa (Or.inr hao)]
  exact (hmatch n hn).2 t

end CriticalFK.P626

#print axioms CriticalFK.P626.hole_of_chart_lengths

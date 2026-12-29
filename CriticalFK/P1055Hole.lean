import CriticalFK.P1055Loop
import CriticalFK.P1055Cell
import CriticalFK.P611Hole
import CriticalFK.P432One

/-! P1055, part 10: the closed inside of a loop as a compact hole of the half-plane; the hole of the disk of the tree seen in the surface. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1055
open S49 ST3 P612 P889

variable {w q z : ℂ} {L : Loop}

theorem outer_compl (L : Loop) : (outer L)ᶜ = loopInterior L ∪ L.trace := by
  ext x
  constructor
  · intro h
    by_cases h1 : x ∈ L.trace
    · exact Or.inr h1
    · exact Or.inl fun h2 => h2.elim h1 h
  · rintro (h | h) ho
    · exact h (Or.inr ho)
    · exact connectedComponentIn_subset _ _ ho h

/-- The closed inside of the loop, in the half-plane. -/
def hole (w : ℂ) (hw : w ∈ H) (L : Loop) : Set ℂ := flat (rootChart w hw '' (outer L)ᶜ)

theorem disc_of_sub (hL : L.IsSimple) (hs : L.trace ⊆ S43.disk 1) : (outer L)ᶜ ⊆ disc := by
  rw [outer_compl]
  rintro x (h | h)
  · induction x using OnePoint.rec with
    | infty => exact (h (Or.inr (mem_connectedComponentIn (P1009.disk_pole hs)))).elim
    | coe u => exact ⟨u, P1009.full_inside_disk hL hs h, rfl⟩
  · exact hs h

theorem disk_of_points (hs : L.trace ⊆ pt '' points pWin) : L.trace ⊆ S43.disk 1 := hs.trans (by
  rintro _ ⟨u, hu, rfl⟩
  rw [P615.points_ringWin] at hu
  exact ⟨u, mem_ball_zero_iff.2 hu.2, rfl⟩)

theorem hole_pt (hw : w ∈ H) (hL : L.IsSimple) (hs : L.trace ⊆ S43.disk 1) : pt '' hole w hw L = rootChart w hw '' (outer L)ᶜ := by
  refine image_preimage_eq_of_subset ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, -, hv⟩ := (rootChart_mem_half hw u).2 (disc_of_sub hL hs hu)
  exact ⟨v, hv⟩

/-- **The hole of a loop.** -/
theorem holed_of (hw : w ∈ H) (hL : L.IsSimple) (hs : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L) {a : ℂ → ℂ}
    (ha : P615.FullChart ‖q‖ (outside pWin L) (flat L.trace) z a) (hi : InjOn a (P615.cring ‖q‖)) (hq : a q = 1) : Holed (hole w hw L) w L z a q := by
  have hd := disk_of_points hs
  have e := hole_pt hw hL hd
  have T := twoSides_loop hL (P1009.disk_pole hd)
  have ho : IsOpen (outer L) := (P170.trace_isClosed _).isOpen_compl.connectedComponentIn
  have hcl : IsClosed (rootChart w hw '' (outer L)ᶜ) := (rootChart w hw).isClosedMap _ ho.isClosed_compl
  have hc : IsCompact (hole w hw L) := (OnePoint.isClosed_image_coe.1 (e.symm ▸ hcl)).2
  refine ⟨hc, fun u hu => ?_, ?_, hL, hs, h0, ?_, ha, hi, hq⟩
  · obtain ⟨v, hv, he⟩ : pt u ∈ rootChart w hw '' (outer L)ᶜ := hu
    obtain ⟨t, ht, hte⟩ := (rootChart_mem_half hw v).2 (disc_of_sub hL hd hv)
    rw [he] at hte
    exact OnePoint.coe_injective hte ▸ ht
  · have h1 : IsOpen (pt ⁻¹' (rootChart w hw '' loopInterior L)) := ((rootChart w hw).isOpenMap _ T.openA).preimage OnePoint.continuous_coe
    refine mem_interior.2 ⟨_, fun u hu => ?_, h1, ⟨pt 0, h0, rootChart_zero hw⟩⟩
    show pt u ∈ rootChart w hw '' (outer L)ᶜ
    rw [outer_compl]; exact image_mono subset_union_left hu
  · apply image_injective.2 OnePoint.coe_injective
    show pt '' _ = pt '' _
    rw [← frontier_pt_compact hc, e, ← rootChart_loop hw hs, ← (rootChart w hw).image_frontier, frontier_compl, T.symm.frontierA]

variable {R : Reader} {p : MDuo} {s : Side} {σ : List ℕ} {v : S44.Node}

/-- The hole of the disk of the tree is the hole of the surface. -/
theorem hole_node (hv : S44.cell s p.1 σ = some v) (hp : p.2 ∈ H) (hw : (content s σ p).2 ∈ H) {M : Loop}
    (hL : L.IsSimple) (hs : L.trace ⊆ S43.disk 1) (hM : M.trace = pt '' (cellIncl s σ p '' flat L.trace))
    (hin : cellIncl s σ p '' flat (loopInterior L) = flat (loopInterior M)) (hMs : M.IsSimple) (hMd : M.trace ⊆ S43.disk 1) :
    inNode v (hole (content s σ p).2 hw L) = hole p.2 hp M := by
  have e := hole_pt hw hL hs
  have hd := disc_of_sub hL hs
  have hup : hole (content s σ p).2 hw L ⊆ H := fun u hu => by
    obtain ⟨v, hv, he⟩ : pt u ∈ rootChart _ hw '' (outer L)ᶜ := hu
    obtain ⟨t, ht, hte⟩ := (rootChart_mem_half hw v).2 (hd hv)
    rw [he] at hte
    exact OnePoint.coe_injective hte ▸ ht
  have h1 : hole (content s σ p).2 hw L ∩ S41.closedH = hole (content s σ p).2 hw L := inter_eq_left.2 fun u hu => (show 0 < u.im from hup hu).le
  have ho : IsOpen (outer L) := (P170.trace_isClosed _).isOpen_compl.connectedComponentIn
  have hcl : IsCompact (rootChart _ hw '' (outer L)ᶜ) := ((rootChart _ hw).isClosedMap _ ho.isClosed_compl).isCompact
  have hsub : rootChart _ hw '' (outer L)ᶜ ⊆ closure half := by
    rintro _ ⟨u, hu, rfl⟩
    exact subset_closure ((rootChart_mem_half hw u).2 (hd hu))
  rw [inNode, h1, e, (hcl.image_of_continuousOn ((P468.cell_cont hv).mono hsub)).isClosed.closure_eq, hole]
  congr 1
  have h2 : (outer M)ᶜ = pt '' (cellIncl s σ p '' flat (outer L)ᶜ) := by
    have h3 : pt '' flat (loopInterior M) = loopInterior M := image_preimage_eq_of_subset (by
      have := disc_of_sub hMs hMd
      rw [outer_compl] at this
      exact (subset_union_left.trans this).trans (image_subset_range _ _))
    rw [outer_compl, outer_compl, hM, show flat (loopInterior L ∪ L.trace) = flat (loopInterior L) ∪ flat L.trace from rfl, image_union, image_union, hin, h3]
  have h4 := P1008.finite_trace_image hd (F := diskChart p.2 hp ∘ v.chart ∘ rootChart _ hw) (f := cellIncl s σ p)
    fun u hu => (P1008.cellIncl_sphere hp hw hv hu).symm
  rw [h2, ← h4, image_comp, image_comp]
  exact ((diskChart p.2 hp).symm_image_image _).symm

/-- All lengths of a normal disk are fine. -/
theorem fine_of_fit {h : HField} (F : P467.Fit h) : FineLengths h := by
  intro t
  refine ⟨(F.2 t).1, (F.2 t).2, fun x => ?_, fun U hU ho hn => ?_⟩
  · by_cases hx : 0 < x
    · rw [P439.bank_ray _ _ (singleton_subset_iff.2 hx) (measurableSet_singleton x), Anc.raySet, image_singleton, P467.lenM_two', F.1.atom, mul_zero]
    · rw [P439.bank_sub _ _ _ (measurableSet_singleton x), show ({x} : Set ℝ) ∩ Ioi 0 = ∅ from
        eq_empty_of_forall_notMem fun y hy => hx (mem_singleton_iff.1 hy.1 ▸ hy.2), measure_empty]
  · exact P291.bank_full F.1 t ho hn hU

end CriticalFK.P1055
#print axioms CriticalFK.P1055.hole_node

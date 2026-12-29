import CriticalFK.P1055Lift2
import CriticalFK.P1055Loops
import CriticalFK.P1007
import CriticalFK.P1104

/-! P1055, part 4: at an odd level the view of the disk is a part of the view of the surface. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1055
open S49 ST3 S44 P615 P889 P603

/-- What is used of the sample at the half-plane. -/
structure Sample (R : Reader) (p : MDuo) : Prop where
  good : P1000.Good R p
  crit : P47.CriticalGood p.1.1
  cells : ∀ s σ v, S44.cell s p.1 σ = some v → P1000.Geometry R (Reader.level s σ.length v.duo)
  cuts : P1105.GoodCuts p.1
  cuts' : P1104.CutsGood p.1
  splits : Splits R p.1

theorem sample_ae {R : Reader} (hR : Reads R) : ∀ᵐ p ∂markedLaw, Sample R p := by
  have c1 := P467.c1_holds
  have c2 := P769.c2_holds
  have hg := P1000.geometry_root hR
  filter_upwards [P1007.marked_good, P607.ae_mark hg, P607.ae_mark (P626.cells_inherit c1 c2 (P1000.geometry_dil hR) hg),
    P607.ae_mark (P1105.goodCuts_ae c1 c2), P607.ae_mark (P1104.cuts_good_ae c1 c2), P607.ae_mark hR.split] with p h1 h2 h3 h4 h5 h6
  exact ⟨⟨h1.1, h2⟩, h1.2, h3, h4, h5, fun s σ v hv => (h6 s σ v hv).2⟩

variable {R : Reader} {p : MDuo} {s : Side} {σ : List ℕ}

/-- A loop which comes from the disk of the tree is a loop of its view. -/
theorem from_cell (hS : Sample R p) (hAt : p ∈ At s σ) (ho : ¬ Even σ.length) {v : Node} (hv : S44.cell s p.1 σ = some v)
    {e : Occurrence (P615.view R (content s σ p)).2 ↪ Occurrence (P615.view R p).2}
    (hm : Matches (P615.view R p).2 (P615.view R (content s σ p)).2 (cellIncl s σ p) e)
    (i : Occurrence (P615.view R p).2) (j : Occurrence (R.cell s σ.length v.duo))
    (hj : (occurrenceLoop i).trace = P612.diskChart p.2 hS.good.1 '' (v.chart '' (occurrenceLoop j).trace)) : ∃ k, e k = i := by
  have hq := P1008.content_good hS.cells hAt
  have hy : DiskLoops (P615.view R p).2 := P1008.pull_geometry hS.good.1 hS.good.2.1 hS.good.2.2
  have hy' : DiskLoops (P615.view R (content s σ p)).2 := P1008.pull_geometry hq.1 hq.2.1 hq.2.2
  have hcell : R.cell s σ.length v.duo = R.disk (content s σ p).1 := by
    unfold Reader.cell
    rw [ite_eq_right ho]
    simp only [content, hv, Option.elim_some]
  have hex : ∃ k : Occurrence (R.disk (content s σ p).1),
      (occurrenceLoop i).trace = P612.diskChart p.2 hS.good.1 '' (v.chart '' (occurrenceLoop k).trace) := by rw [← hcell]; exact ⟨j, hj⟩
  obtain ⟨k, hj'⟩ := hex
  obtain ⟨ez, hez, -⟩ := P1008.pull_equiv hq.1 hq.2.1 hq.2.2
  let z : Occurrence (P615.view R (content s σ p)).2 := ez.symm k
  have hz : (occurrenceLoop k).trace = P612.rootChart (content s σ p).2 hq.1 '' (occurrenceLoop z).trace := by
    have hz := hez (ez.symm k)
    rw [ez.apply_symm_apply] at hz
    exact hz
  refine ⟨z, P613.occurrence_trace_injective hy.1 ?_⟩
  change (occurrenceLoop (e z)).trace = (occurrenceLoop i).trace
  rw [hm, hj', hz]
  symm
  rw [← image_comp, ← image_comp]
  apply P1008.finite_trace_image (hy'.2 z)
  intro u hu
  exact (P1008.cellIncl_sphere hS.good.1 hq.1 hv hu).symm

/-- **The disk is a part of the surface.** -/
theorem part_odd (hS : Sample R p) (hAt : p ∈ At s σ) (ho : ¬ Even σ.length) :
    ∃ e, Part (P615.view R p) (P615.view R (content s σ p)) (cellIncl s σ p) e := by
  have hq := P1008.content_good hS.cells hAt
  have hh : ∀ i : Occurrence (R.disk p.1), (occurrenceLoop i).IsSimple ∧ (occurrenceLoop i).trace ⊆ closure half :=
    fun i => ⟨hS.good.2.1.1 i, (hS.good.2.2 i).trans subset_closure⟩
  obtain ⟨v, hv, hz⟩ := id hAt
  have hC := cell_loops hS.cuts hS.splits hh hv
  have hl := P1008.lift_of_loopsBy hC
  have hy : DiskLoops (P615.view R p).2 := P1008.pull_geometry hS.good.1 hS.good.2.1 hS.good.2.2
  have hy' : DiskLoops (P615.view R (content s σ p)).2 := P1008.pull_geometry hq.1 hq.2.1 hq.2.2
  obtain ⟨e, hm⟩ := P1008.matching_at hv hS.good hq hl
  have hp := hS.good.1
  obtain ⟨ey, hey, hey'⟩ := P1008.pull_equiv hp hS.good.2.1 hS.good.2.2
  refine ⟨e, P1007.cellIncl_map s σ p hAt, P1007.cellIncl_field s σ p hAt, (P291.ag_chart (P603.conf_rootH hp) hS.crit).1, hy, hy', hm, fun i hi => ?_, fun i h0 => ?_⟩
  · have hsub : (occurrenceLoop (ey i)).trace ⊆ v.chart '' closure half := by
      have hi' : (occurrenceLoop (ey i)).trace = _ := hey i
      rw [hi']
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hi hz
      have hu' : pt u ∈ disc := mem_image_of_mem pt hu
      rw [P1008.cellIncl_sphere hp hq.1 hv hu']
      refine ⟨P612.rootChart _ hq.1 (pt u), ?_, ((P612.diskChart p.2 hp).symm_apply_apply _).symm⟩
      exact subset_closure ((P612.rootChart_mem_half hq.1 _).2 hu')
    obtain ⟨b, hb⟩ := hC
    refine from_cell hS hAt ho hv hm i (b.symm ⟨ey i, hsub⟩) ?_
    rw [← (hb _).2.2, b.apply_symm_apply]; exact hey' i
  · obtain ⟨z, hz, hez⟩ := hz
    have hzhalf : pt z ∈ half := mem_image_of_mem pt hz
    have hfinite : v.chart (pt z) = pt p.2 := by
      rw [P1007.chart_pt (P468.cell_charted hv) hz, hez]
    have hzero : P612.diskChart p.2 hp (v.chart (pt z)) = pt 0 := by
      rw [hfinite, ← P612.rootChart_zero hp]
      exact (P612.diskChart p.2 hp).apply_symm_apply _
    have hmaps : MapsTo (P612.diskChart p.2 hp) (closure half) (closure disc) := by
      have hcl : P612.diskChart p.2 hp '' closure half = closure disc := by
        rw [(P612.diskChart p.2 hp).image_closure, P612.diskChart_half hp]
      exact fun w hw => hcl ▸ mem_image_of_mem _ hw
    obtain ⟨j, hj⟩ := P1104.cell_cover hS.cuts' hS.splits (P612.diskChart p.2 hp).continuous.continuousOn
      (P612.diskChart p.2 hp).injective.injOn hmaps (hy.1.1 i) h0 (ey i) (hey' i) hv hzhalf hzero
    exact from_cell hS hAt ho hv hm i j (by rw [hj, image_comp])

/-- The chart of the plan is the one of P889 on the open disk. -/
theorem incl_eq (hAt : p ∈ At s σ) {u : ℂ} (hu : ‖u‖ < 1) : incl s σ p u = cellIncl s σ p u := by
  obtain ⟨v, hv, hz⟩ := hAt
  have hp := (P468.cell_charted hv).region_subset hz
  rw [P1007.cellIncl_eq hv hz (P1007.mem_disk.2 hu)]
  simp only [incl, hv, Option.elim_some, Function.comp_apply, P1007.diskCoord, P612.rootPhase, P615.rootBack, Lib.N34_5FinDsk.mob]
  rw [div_mul_div_comm, ← neg_div_neg_eq]
  congr 1 <;> (try simp only [starRingEnd_apply]) <;> ring

end CriticalFK.P1055
#print axioms CriticalFK.P1055.part_odd

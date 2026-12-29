import CriticalFK.P889Core
import CriticalFK.P612RootChart
import CriticalFK.P607Mark

/-! The field and area consequences of a geometric cell embedding. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P889
open S49 ST3 P719

/-- The raw plane formula cannot be used as an injective boundary chart:
at its pole it takes the same junk value as at the distinguished root. -/
theorem rootH_boundary_collision {w : ℂ} (hw : w ∈ H) :
    ∃ u ∈ S04.boundaryCircle, u ≠ 1 ∧ rootH w u = rootH w 1 := by
  have hd : P603.den w (P612.rootPhase w) = 0 := by
    unfold P603.den P612.rootPhase
    field_simp [P603.w_ne hw] <;> ring
  refine ⟨P612.rootPhase w, P612.rootPhase_norm hw, ?_, ?_⟩
  · intro he
    exact P603.den_one hw (he ▸ hd)
  · simp only [P603.rootH_eq, hd, sub_self, mul_zero, zero_div, div_zero]

/-- The cell inclusion with its spherical boundary values. In particular,
the pole of the child's root chart is not replaced by division-by-zero junk. -/
def cellIncl (s : Side) (σ : List ℕ) (p : MDuo) (u : ℂ) : ℂ :=
  if hp : p.2 ∈ H then
    if hw : (content s σ p).2 ∈ H then
      (S44.cell s p.1 σ).elim 0 fun v =>
        value (P612.diskChart p.2 hp
          (v.chart (P612.rootChart (content s σ p).2 hw (pt u))))
    else 0
  else 0

theorem cellIncl_open {s : Side} {σ : List ℕ} {p : MDuo}
    (hp : p.2 ∈ H) (hw : (content s σ p).2 ∈ H)
    {v : S44.Node} (hv : S44.cell s p.1 σ = some v)
    {u : ℂ} (hu : ‖u‖ < 1) :
    cellIncl s σ p u = value (P612.diskChart p.2 hp
      (v.chart (pt (rootH (content s σ p).2 u)))) := by
  simp only [cellIncl, dite_eq_left hp, dite_eq_left hw, hv, Option.elim_some,
    P612.rootChart_pt hw hu]

/-- The inclusion is regular at the marked point as well as on the
punctured disk. No regularity of its junk values is requested. -/
structure DiskMap (f : ℂ → ℂ) : Prop where
  conf : Conf f pWin pWin
  cont : ContinuousOn f D
  inj : InjOn f D
  zero : f 0 = 0

theorem diskMap_id : DiskMap id :=
  ⟨⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩,
    continuousOn_id, injOn_id _, rfl⟩

/-- Ordinary disk geometry, including loops which do not surround zero. -/
def DiskLoops (Γ : LoopCollection) : Prop :=
  Γ.IsSimpleDisjoint ∧ ∀ i : Occurrence Γ,
    (occurrenceLoop i).trace ⊆ S43.disk 1

/-- The actual field coordinate change for an occupied marked cell. -/
structure CellFields (R : Reader) (s : Side) (σ : List ℕ) (p : MDuo) : Prop where
  map : DiskMap (cellIncl s σ p)
  good : P47.CriticalGood (view R p).1
  field : (view R (content s σ p)).1 =
    chg 2 pWin (cellIncl s σ p) (view R p).1
  mark : (content s σ p).2 ∈ H

/-- Trace matching retains occurrences and hence multiplicities. -/
def Matches (Γ Δ : LoopCollection) (f : ℂ → ℂ)
    (e : Occurrence Δ ↪ Occurrence Γ) : Prop :=
  ∀ j, (occurrenceLoop (e j)).trace = pt '' (f '' flat (occurrenceLoop j).trace)

/-- The exposed boundary is expressed by the actual cell chart. -/
def Boundary (f : ℂ → ℂ) (L : Loop) : Prop :=
  RingChart 0 (inside L) (flat L.trace) (f 1) f

theorem flat_trace_image {f : ℂ → ℂ} {L M : Loop}
    (he : L.trace = pt '' (f '' flat M.trace)) :
    flat L.trace = f '' flat M.trace := by
  change pt ⁻¹' L.trace = _
  rw [he]
  exact preimage_image_eq _ (show Function.Injective pt from OnePoint.coe_injective)

/-- Composing an inner presentation only evaluates the outer map at points
of the punctured disk, including on the inner loop's boundary. -/
theorem ringChart_comp {f : ℂ → ℂ} (hf : Conf f pWin pWin)
    {L M : Loop} (hM : M.IsSimple) (hsub : M.trace ⊆ pt '' points pWin)
    (himage : f '' inside M = inside L)
    (htrace : L.trace = pt '' (f '' flat M.trace))
    {q : ℂ} {b : ℂ → ℂ}
    (hb : RingChart 0 (inside M) (flat M.trace) q b) :
    RingChart 0 (inside L) (flat L.trace) (f q) (f ∘ b) := by
  have hI := P626.disk_inside_subset hM hsub
  have hT : flat M.trace ⊆ points pWin := by
    intro z hz
    obtain ⟨w, hw, he⟩ := hsub hz
    exact OnePoint.coe_injective he ▸ hw
  have hbR : MapsTo b (ring 0) (points pWin) := by
    intro z hz
    exact hI (hb.image ▸ mem_image_of_mem b hz)
  have hbC : MapsTo b (ring 0 ∪ S04.boundaryCircle) (points pWin) := by
    intro z hz
    rcases hz with hz | hz
    · exact hbR hz
    · exact hT (hb.edge ▸ mem_image_of_mem b hz)
  refine ⟨hb.radius, hf.diff.comp hb.hol hbR,
    hf.diff.continuousOn.comp hb.cont hbC, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv he
    exact hb.inj hu hv (hf.inj (hbC hu) (hbC hv) he)
  · rw [image_comp, hb.image, himage]
  · rw [image_comp, hb.edge, flat_trace_image htrace]
  · simp only [Function.comp_apply, hb.root]

theorem presentation_transport {G : Set HField} {h k : PField}
    {f : ℂ → ℂ} (hf : Conf f pWin pWin) (hk : k = chg 2 pWin f h)
    {L M : Loop} (hM : M.IsSimple) (hsub : M.trace ⊆ pt '' points pWin)
    (himage : f '' inside M = inside L)
    (htrace : L.trace = pt '' (f '' flat M.trace))
    (hp : Presentation G k M) : Presentation G h L := by
  obtain ⟨a, w, q, b, ha, hw, hb, he⟩ := hp
  refine ⟨a, w, f q, f ∘ b, ha, hw,
    ringChart_comp hf hM hsub himage htrace hb, ?_⟩
  have hbc : Conf b pWin pWin :=
    P626.ringChart_conf hb (P626.disk_inside_subset hM hsub)
  rw [← chg_comp 2 hf hbc, ← hk]
  exact he

theorem loopArea_transport {y z : Core} {f : ℂ → ℂ}
    (hf : Conf f pWin pWin) (hy : P47.CriticalGood y.1)
    (hz : z.1 = chg 2 pWin f y.1) {L M : Loop}
    (hM : M.IsSimple) (hsub : M.trace ⊆ pt '' points pWin)
    (he : f '' inside M = inside L) : loopArea z M = loopArea y L := by
  unfold loopArea
  rw [hz, P291.area_two, P291.area_two,
    (P291.ag_chart hf hy).2 _ (P626.disk_inside_subset hM hsub)
      (inside_open M).measurableSet, he]

theorem mass_le {y z : Core} {f : ℂ → ℂ}
    (hf : Conf f pWin pWin) (hy : P47.CriticalGood y.1)
    (hz : z.1 = chg 2 pWin f y.1) : mass 2 z.1 ≤ mass 2 y.1 := by
  change S41.area 2 z.1 univ ≤ S41.area 2 y.1 univ
  rw [hz, P626.critical_area_total hf hy]
  exact measure_mono (subset_univ _)

theorem content_field {R : Reader} {s : Side} {σ : List ℕ} {p : MDuo}
    {v : S44.Node} (hv : S44.cell s p.1 σ = some v) :
    (view R (content s σ p)).1 =
      chg 2 pWin (rootH (content s σ p).2) v.duo.1 := by
  change chg 2 pWin (rootH (content s σ p).2) (content s σ p).1.1 = _
  simp only [content, hv, Option.elim_some, Reader.level]

theorem boundary_presentation {G : Set HField} {R : Reader}
    {s : Side} {σ : List ℕ} {p : MDuo} (hc : CellFields R s σ p)
    {v : S44.Node} (hv : S44.cell s p.1 σ = some v) (hg : v.duo.1 ∈ G)
    {L : Loop} (hb : Boundary (cellIncl s σ p) L) :
    Presentation G (view R p).1 L := by
  refine ⟨v.duo.1, (content s σ p).2, cellIncl s σ p 1,
    cellIncl s σ p, hg, hc.mark, hb, ?_⟩
  exact hc.field.symm.trans (content_field hv)

end CriticalFK.P889

#print axioms CriticalFK.P889.presentation_transport
#print axioms CriticalFK.P889.rootH_boundary_collision
#print axioms CriticalFK.P889.cellIncl_open
#print axioms CriticalFK.P889.diskMap_id
#print axioms CriticalFK.P889.loopArea_transport
#print axioms CriticalFK.P889.mass_le
#print axioms CriticalFK.P889.boundary_presentation

import CriticalFK.P1008Occurrences
import CriticalFK.P1000Support

/-! Matching the actual spherical cell charts after marking. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1008
open S49 ST3 P719 P889

/-- The spherical rim of an occupied cell in the parent's disk chart. -/
def Rim (s : Side) (σ : List ℕ) (p : MDuo) (L : Loop) : Prop :=
  ∃ (hp : p.2 ∈ H) (v : S44.Node), S44.cell s p.1 σ = some v ∧
    L.trace = P612.diskChart p.2 hp '' (v.chart '' frontier half)

theorem pull_geometry {Γ : LoopCollection} {w : ℂ} (hw : w ∈ H)
    (hs : Γ.IsSimpleDisjoint)
    (hh : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ half) :
    DiskLoops (pull w Γ) := by
  obtain ⟨e, he⟩ := P612.pull_spec hw hs hh
  refine ⟨⟨fun i => (he i).1, ?_⟩, fun i => (he i).2.1⟩
  intro i j hij
  have hn : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
  have hd := hs.2 _ _ hn
  rw [(he i).2.2, (he j).2.2] at hd
  exact (disjoint_image_iff (P612.rootChart w hw).injective).1 hd

theorem pull_equiv {Γ : LoopCollection} {w : ℂ} (hw : w ∈ H)
    (hs : Γ.IsSimpleDisjoint)
    (hh : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ half) :
    ∃ e : Occurrence (pull w Γ) ≃ Occurrence Γ,
      (∀ i, (occurrenceLoop (e i)).trace =
        P612.rootChart w hw '' (occurrenceLoop i).trace) ∧
      ∀ i, (occurrenceLoop i).trace =
        P612.diskChart w hw '' (occurrenceLoop (e i)).trace := by
  obtain ⟨b, hb⟩ := P612.pull_spec hw hs hh
  let d : {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ univ} ≃ Occurrence Γ :=
    ⟨Subtype.val, fun i => ⟨i, subset_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  refine ⟨b.trans d, fun i => (hb i).2.2, fun i => ?_⟩
  change (occurrenceLoop i).trace = _ '' (occurrenceLoop (b i).1).trace
  rw [(hb i).2.2]
  exact ((P612.diskChart w hw).image_symm_image _).symm

theorem disk_to_cell (R : Reader) (s : Side) (n : ℕ) (x : S44.Duo) :
    Lift (R.cell s n x) (R.disk (Reader.level s n x)) id := by
  unfold Reader.cell
  split_ifs
  · obtain ⟨b, hb, -, -⟩ := P611.withEdge_spec (R.disk (Reader.level s n x))
    let e : Occurrence (R.disk (Reader.level s n x)) ↪
        Option (Occurrence (R.disk (Reader.level s n x))) :=
      ⟨some, Option.some_injective _⟩
    exact ⟨e.trans b.toEmbedding, fun j => by
      change (occurrenceLoop (b (some j))).trace = _
      rw [hb, image_id]⟩
  · exact lift_id _

theorem content_good {R : Reader} {p : MDuo} {s : Side} {σ : List ℕ}
    (hg : ∀ s σ v, S44.cell s p.1 σ = some v →
      P1000.Geometry R (Reader.level s σ.length v.duo))
    (hp : p ∈ At s σ) : P1000.Good R (content s σ p) := by
  obtain ⟨v, hv, z, hz, he⟩ := hp
  have hm : Function.invFunOn (localCoord v.chart) H p.2 = z := by
    rw [← he]
    exact (P468.cell_charted hv).conf.inj.leftInvOn_invFunOn hz
  change (content s σ p).2 ∈ H ∧ P1000.Geometry R (content s σ p).1
  simpa only [content, hv, Option.elim_some, hm] using And.intro hz (hg s σ v hv)

theorem cellIncl_sphere {p : MDuo} {s : Side} {σ : List ℕ} {v : S44.Node}
    (hp : p.2 ∈ H) (hw : (content s σ p).2 ∈ H)
    (hv : S44.cell s p.1 σ = some v) {u : ℂ} (hu : pt u ∈ disc) :
    pt (cellIncl s σ p u) = P612.diskChart p.2 hp
      (v.chart (P612.rootChart (content s σ p).2 hw (pt u))) := by
  have h1 : P612.rootChart (content s σ p).2 hw (pt u) ∈ half := by
    rw [← P612.rootChart_disc hw]
    exact mem_image_of_mem _ hu
  have h2 := (P468.cell_charted hv).maps h1
  have h3 : P612.diskChart p.2 hp (v.chart
      (P612.rootChart (content s σ p).2 hw (pt u))) ∈ disc := by
    rw [← P612.diskChart_half hp]
    exact mem_image_of_mem _ h2
  simp only [cellIncl, dite_eq_left hp, dite_eq_left hw, hv, Option.elim_some]
  obtain ⟨z, -, he⟩ := h3
  rw [← he]
  rfl

theorem finite_trace_image {A : Set Sph} (hA : A ⊆ disc)
    {F : SphereMap} {f : ℂ → ℂ}
    (he : ∀ u, pt u ∈ disc → F (pt u) = pt (f u)) :
    F '' A = pt '' (f '' flat A) := by
  have hfin : pt '' flat A = A := image_preimage_eq_of_subset (by
    intro z hz
    obtain ⟨u, -, rfl⟩ := hA hz
    exact mem_range_self _)
  calc
    F '' A = F '' (pt '' flat A) := congrArg (fun B => F '' B) hfin.symm
    _ = (F ∘ pt) '' flat A := (image_comp _ _ _).symm
    _ = (pt ∘ f) '' flat A := image_congr fun u hu => he u (hA hu)
    _ = pt '' (f '' flat A) := image_comp _ _ _

theorem matching_at {R : Reader} {p : MDuo} {s : Side} {σ : List ℕ}
    {v : S44.Node} (hv : S44.cell s p.1 σ = some v)
    (hp : P1000.Good R p) (hq : P1000.Good R (content s σ p))
    (hl : Lift (R.disk p.1) (R.cell s σ.length v.duo) v.chart) :
    ∃ e : Occurrence (view R (content s σ p)).2 ↪ Occurrence (view R p).2,
      Matches (view R p).2 (view R (content s σ p)).2 (cellIncl s σ p) e := by
  rcases hp with ⟨hp, hps, hpi⟩
  rcases hq with ⟨hq, hqs, hqi⟩
  change ∃ e : Occurrence (pull (content s σ p).2 (R.disk (content s σ p).1)) ↪
      Occurrence (pull p.2 (R.disk p.1)),
    ∀ j, (occurrenceLoop (e j)).trace = pt '' (cellIncl s σ p '' flat (occurrenceLoop j).trace)
  have hlevel : (content s σ p).1 = Reader.level s σ.length v.duo := by
    simp only [content, hv, Option.elim_some]
  have hd := lift_comp hl (disk_to_cell R s σ.length v.duo)
  rw [← hlevel] at hd
  obtain ⟨ec, hec⟩ := hd
  obtain ⟨ey, -, hey⟩ := pull_equiv hp hps hpi
  obtain ⟨ez, hez, -⟩ := pull_equiv hq hqs hqi
  let e := ez.toEmbedding.trans (ec.trans ey.symm.toEmbedding)
  refine ⟨e, fun j => ?_⟩
  change (occurrenceLoop (ey.symm (ec (ez j)))).trace = _
  rw [hey, ey.apply_symm_apply, hec, hez]
  simp only [Function.comp_id]
  rw [← image_comp, ← image_comp]
  apply finite_trace_image ((pull_geometry hq hqs hqi).2 j)
  intro u hu
  exact (cellIncl_sphere hp hq hv hu).symm

theorem even_rim_at {R : Reader} {p : MDuo} {s : Side} {σ : List ℕ}
    {v : S44.Node} (hv : S44.cell s p.1 σ = some v)
    (hp : P1000.Good R p)
    (hl : Lift (R.disk p.1) (R.cell s σ.length v.duo) v.chart)
    (hn : Even σ.length) : ∃ i : Occurrence (view R p).2,
      Rim s σ p (occurrenceLoop i) := by
  rcases hp with ⟨hp, hps, hpi⟩
  change ∃ i : Occurrence (pull p.2 (R.disk p.1)), Rim s σ p (occurrenceLoop i)
  obtain ⟨ec, hec⟩ := hl
  obtain ⟨ey, -, hey⟩ := pull_equiv hp hps hpi
  have hedge : ∃ j : Occurrence (R.cell s σ.length v.duo),
      (occurrenceLoop j).trace = frontier half := by
    rw [Reader.cell, if_pos hn]
    obtain ⟨b, -, -, hb⟩ := P611.withEdge_spec (R.disk (Reader.level s σ.length v.duo))
    exact ⟨b none, hb⟩
  obtain ⟨j, hj⟩ := hedge
  refine ⟨ey.symm (ec j), hp, v, hv, ?_⟩
  rw [hey, ey.apply_symm_apply, hec, hj]

/-- All occurrence transport and support facts needed by the two geometric
localization/boundary obligations. -/
theorem matching_ae (c1 : S41.C1) (c2 : S41.C2) (R : Reader) (hR : Reads R) :
    ∀ᵐ p ∂markedLaw, ∀ s σ, p ∈ At s σ →
      DiskLoops (view R p).2 ∧ DiskLoops (view R (content s σ p)).2 ∧
      (∃ e : Occurrence (view R (content s σ p)).2 ↪ Occurrence (view R p).2,
        Matches (view R p).2 (view R (content s σ p)).2 (cellIncl s σ p) e) ∧
      (Even σ.length → ∃ i : Occurrence (view R p).2, Rim s σ p (occurrenceLoop i)) := by
  have hg := P1000.geometry_root hR
  have hc := P626.cells_inherit c1 c2 (P1000.geometry_dil hR) hg
  filter_upwards [P607.mark_in_half, P607.ae_mark hg, P607.ae_mark hc,
    P607.ae_mark (cell_lift_ae hR)] with p hp hg hc hl s σ hAt
  have hp' : P1000.Good R p := ⟨hp, hg⟩
  have hq := content_good hc hAt
  obtain ⟨v, hv, -⟩ := hAt
  exact ⟨pull_geometry hp hg.1 hg.2, pull_geometry hq.1 hq.2.1 hq.2.2,
    matching_at hv hp' hq (hl s σ v hv), even_rim_at hv hp' (hl s σ v hv)⟩

end CriticalFK.P1008
#print axioms CriticalFK.P1008.matching_ae

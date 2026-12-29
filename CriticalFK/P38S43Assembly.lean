import CriticalFK.P38S43Readout

/-! The remaining disk
geometry obligation is stated explicitly: finiteness across all generations
and disjointness between their boundaries. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open ST3

def NestingGeometry (U : Window) (c : ℝ) (h : Fld U) : Prop :=
  (∀ ε > 0, {s : ActiveIndex U c h |
    ε < Metric.diam (frontier (onSphere (nodeState U c h s).1))}.Finite) ∧
  Pairwise (fun s t : ActiveIndex U c h =>
    Disjoint (frontier (onSphere (nodeState U c h s).1))
      (frontier (onSphere (nodeState U c h t).1)))

theorem s43_geometry_of_readout {U : Window} {c : ℝ} {h : Fld U}
    {Γ : LoopCollection} (hr : S43.IsNestedReadout U c h Γ)
    (hd : Γ.IsSimpleDisjoint) : NestingGeometry U c h := by
  obtain ⟨⟨e, he⟩, _⟩ := s43_readout_iff.1 hr
  constructor
  · intro ε hε
    have hf := (finite_large_occurrences Γ ε hε).preimage e.injective.injOn
    convert hf using 1
    ext s
    change (ε < Metric.diam _) ↔ ε < (occurrenceLoop (e s)).diameter
    rw [Loop.diameter, he s]
  · intro s t hst
    have hh := hd.2 (e s) (e t) (fun hh => hst (e.injective hh))
    simpa only [he] using hh

theorem s43_jordan_of_readout {U : Window} {c : ℝ} {h : Fld U}
    {Γ : LoopCollection} (hr : S43.IsNestedReadout U c h Γ) :
    ∀ s : ActiveIndex U c h, JordanTrace (windowBoundary (nodeState U c h s).1) := by
  obtain ⟨⟨e, he⟩, hs⟩ := s43_readout_iff.1 hr
  intro s
  obtain ⟨η, hη, hinj⟩ := hs (e s)
  refine ⟨η, hinj, ?_⟩
  rw [← trace_loopOf η, hη]
  exact he s

theorem s43_reader_eq_of_readout {U : Window} {c : ℝ} {h : Fld U}
    {Γ : LoopCollection} (hr : S43.IsNestedReadout U c h Γ)
    (hd : Γ.IsSimpleDisjoint) : nestingCollectionReader U c h = Γ := by
  have hg := s43_geometry_of_readout hr hd
  obtain ⟨hread, hsd⟩ := nestingCollectionReader_spec_of_boundaries U c h
    (s43_jordan_of_readout hr) hg.1 hg.2
  exact s43_readout_unique (s43_readout_iff.2 ⟨hread, hsd.1⟩) hr

theorem s43_ae_reader_of_geometry (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ)
    (hg : ∀ᵐ k ∂gffLaw U (fun _ => c), NestingGeometry U c k) :
    ∀ᵐ k ∂gffLaw U (fun _ => c),
      S43.IsNestedReadout U c k (nestingCollectionReader U c k) ∧
      (nestingCollectionReader U c k).IsSimpleDisjoint := by
  filter_upwards [s43_ae_node_jordanTrace h hU c, hg] with k hj hk
  obtain ⟨hr, hd⟩ := nestingCollectionReader_spec_of_boundaries U c k hj hk.1 hk.2
  exact ⟨s43_readout_iff.2 ⟨hr, hd.1⟩, hd⟩

def s43DiskLaw (h : S43.U6_1a) (U : Window) (hU : S43.BoundedDisk U) :
    ProbabilityMeasure LoopCollection := by
  have : IsProbabilityMeasure (gffLaw U (fun _ => 0)) :=
    P202.isProbability_gff (LQGMetric.zbAdmissible_of_isBounded hU.2) 0
  have hm := measurable_nestingCollectionReader_at h.1 hU.2 0
  exact ⟨(gffLaw U (fun _ => 0)).map (nestingCollectionReader U 0),
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance⟩

theorem s43DiskLaw_spec_of_geometry (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U)
    (hg : ∀ᵐ k ∂gffLaw U (fun _ => 0), NestingGeometry U 0 k) :
    S43.IsNestedCLE4In (onSphere U) (s43DiskLaw h U hU) :=
  ⟨U, hU, rfl, nestingCollectionReader U 0,
    (measurable_nestingCollectionReader_at h.1 hU.2 0).aemeasurable, rfl,
    s43_ae_reader_of_geometry h hU 0 hg⟩

theorem s43_disk_exists_unique_of_geometry (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U)
    (hg : ∀ᵐ k ∂gffLaw U (fun _ => 0), NestingGeometry U 0 k) :
    ∃! ν : ProbabilityMeasure LoopCollection, S43.IsNestedCLE4In (onSphere U) ν :=
  ⟨s43DiskLaw h U hU, s43DiskLaw_spec_of_geometry h hU hg,
    fun _ hν => s43_disk_law_unique hν (s43DiskLaw_spec_of_geometry h hU hg)⟩

theorem s43_disk_exists_iff_geometry (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) :
    (∃ ν : ProbabilityMeasure LoopCollection, S43.IsNestedCLE4In (onSphere U) ν) ↔
      ∀ᵐ k ∂gffLaw U (fun _ => 0), NestingGeometry U 0 k := by
  constructor
  · rintro ⟨ν, hν⟩
    obtain ⟨F, _, _, hF⟩ := s43_disk_witness hν
    exact hF.mono fun _ hk => s43_geometry_of_readout hk.1 hk.2
  · intro hg
    exact ⟨s43DiskLaw h U hU, s43DiskLaw_spec_of_geometry h hU hg⟩

theorem s43DiskLaw_eq (h : S43.U6_1a) {U : Window} (hU : S43.BoundedDisk U)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsNestedCLE4In (onSphere U) ν) :
    s43DiskLaw h U hU = ν := by
  obtain ⟨F, _, he, hF⟩ := s43_disk_witness hν
  apply Subtype.ext
  change (gffLaw U (fun _ => 0)).map (nestingCollectionReader U 0) = (ν : Measure _)
  rw [← he]
  exact Measure.map_congr (hF.mono fun _ hk => s43_reader_eq_of_readout hk.1 hk.2)

#print axioms s43_disk_exists_unique_of_geometry
#print axioms s43_disk_exists_iff_geometry
#print axioms s43DiskLaw_eq

end CriticalFK.P38

import CriticalFK.P206Geometry
import CriticalFK.P205Side
import IGBlueprint.Lib.N77_3FinChart
import IGBlueprint.Lib.N30_1ArcSphereChart
import IGBlueprint.Lib.N46_1LoopJordan
import IGBlueprint.Lib.N14_1
import IGBlueprint.Lib.N4_1Loc
import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N46_2FinMeaA

/-! The slit chart selected in Lemma 6.2 is a genuine chart on proper
arcs in bounded windows, including its two prescribed boundary ends. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint

namespace CriticalFK.P204

theorem properArc_trace_subset_closure {B : Window} {W : S10.Wall} {a : Curve}
    (ha : S10.ProperArc B W a) : a.trace ⊆ closure (onSphere B) := by
  obtain ⟨z, hz, he⟩ := ha.2.2.2.1
  have hs : a.openTrace ⊆ onSphere B := by
    rw [he]
    exact (connectedComponentIn_subset _ _).trans inter_subset_right
  exact (P206.trace_subset_closure_openTrace a).trans (closure_mono hs)

theorem properArc_pole_notMem {B : Window} {W : S10.Wall} {a : Curve}
    (hB : Bornology.IsBounded (points B)) (ha : S10.ProperArc B W a) :
    pole ∉ a.trace :=
  fun hp => Lib.N46_1.pole_notMem_closure_image hB
    (properArc_trace_subset_closure ha hp)

/-- No chosen normalization is needed: a simple compact planar arc has a
half-plane chart taking zero to its finish and infinity to its start. -/
theorem exists_slitChart {a : Curve} (ha : a.Simple) (hp : pole ∉ a.trace) :
    ∃ f, ChordChart f a.traceᶜ a.finish a.start := by
  let w : ℝ → ℂ := fun t => value (a.run t)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, a.run t ≠ pole := by
    intro t ht he
    exact hp (he ▸ (show a.run t ∈ a.trace from ⟨t, ht, rfl⟩))
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, pt (w t) = a.run t :=
    fun t ht => Lib.N46_1.pt_value (hne t ht)
  have hc : ContinuousOn w (Icc 0 1) := by
    intro t ht
    exact (Lib.N46_1.continuousAt_value (hne t ht)).comp_continuousWithinAt
      (Lib.N17_2Window.continuous_run a).continuousWithinAt
  have hi : InjOn w (Icc 0 1) := by
    intro s hs t ht he
    apply ha hs ht
    rw [← hpt s hs, ← hpt t ht, he]
  have he : pt '' InteractingSLE.Foundations.ThetaCurve.arc w = a.trace := by
    ext z
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, (hpt t ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨w t, ⟨t, ht, rfl⟩, hpt t ht⟩
  have hconn : IsConnected a.traceᶜ := by
    rw [← he]
    exact Lib.N30_1ArcSphereChart.isConnected_sphere_compl_arc hc hi
  have hfront : a.trace ⊆ frontier a.traceᶜ := by
    rw [← he]
    exact Lib.N30_1ArcSphereChart.arc_subset_sphere_frontier hc hi
  have hcomp : IsComp a.traceᶜ a.traceᶜ := by
    obtain ⟨z, hz⟩ := hconn.nonempty
    exact ⟨z, hz, (hconn.isPreconnected.subset_connectedComponentIn hz
      subset_rfl).antisymm (connectedComponentIn_subset _ _)⟩
  have hcompact : IsCompact a.trace :=
    isCompact_Icc.image (Lib.N17_2Window.continuous_run a)
  have hconnected : IsConnected a.trace :=
    (isConnected_Icc zero_le_one).image a.run
      (Lib.N17_2Window.continuous_run a).continuousOn
  have hs : a.start ∈ a.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hf : a.finish ∈ a.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hsf : a.start ≠ a.finish := by
    intro h
    exact zero_ne_one (ha ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h)
  have hopen : IsOpen a.traceᶜ := hcompact.isClosed.isOpen_compl
  apply Lib.N77_3Fin.exists_chordChart hcompact hconnected
    ⟨a.start, hs, a.finish, hf, hsf⟩ (Lib.N77_3Fin.locConn_trace a) hcomp
  · simpa only [hopen.frontier_eq] using hfront hf
  · simpa only [hopen.frontier_eq] using hfront hs
  · exact hsf.symm

theorem slitChart_spec {a : Curve} (ha : a.Simple) (hp : pole ∉ a.trace) :
    ChordChart (S10.slitChart a) a.traceᶜ a.finish a.start :=
  Classical.epsilon_spec (exists_slitChart ha hp)

theorem properArc_slitChart {B : Window} {W : S10.Wall} {a : Curve}
    (hB : Bornology.IsBounded (points B)) (ha : S10.ProperArc B W a) :
    ChordChart (S10.slitChart a) a.traceᶜ a.finish a.start :=
  slitChart_spec ha.1 (properArc_pole_notMem hB ha)

/-- Taking the open-window representative loses no point of the planar
slit complement. -/
theorem slitWindow_points (a : Curve) :
    points (S10.slitWindow a) = a.finiteTraceᶜ := by
  have hc : IsClosed a.trace :=
    (isCompact_Icc.image (Lib.N17_2Window.continuous_run a)).isClosed
  exact (hc.isOpen_compl.preimage OnePoint.continuous_coe).interior_eq

/-- The slit domain is spherical: the missing coordinate pole must be
restored when applying the Dirichlet-domain interface. -/
theorem slitWindow_sphere {a : Curve} (hp : pole ∉ a.trace) :
    onSphere (S10.slitWindow a) ∪ {pole} = a.traceᶜ := by
  rw [onSphere, slitWindow_points]
  ext z
  constructor
  · rintro (⟨w, hw, rfl⟩ | hz)
    · exact hw
    · have he : z = pole := mem_singleton_iff.mp hz
      subst z
      exact hp
  · intro hz
    by_cases h : z = pole
    · exact Or.inr h
    · exact Or.inl ⟨value z, by
        change pt (value z) ∉ a.trace
        rwa [Lib.N46_1.pt_value h], Lib.N46_1.pt_value h⟩

theorem slitWindow_dirichlet {a : Curve} (ha : a.Simple) (hp : pole ∉ a.trace) :
    S10.IsDirichletDomain (S10.slitWindow a) := by
  apply Or.inr
  rw [slitWindow_sphere hp]
  exact ⟨_, (Lib.N46_2Fin.disc_ext (slitChart_spec ha hp).1).1⟩

/-- The spherical chart also exists when a stopped extension passes through
the coordinate pole. Simplicity already implies distinct endpoints. -/
theorem slitChart_spec_of_simple {a : Curve} (ha : a.Simple) :
    ChordChart (S10.slitChart a) a.traceᶜ a.finish a.start := by
  apply P205.slitChart_spec ha
  intro he
  exact zero_ne_one (ha ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ he)

/-- The chart pushforward defining the complementary-arm law uses an
almost-everywhere measurable map under the actual paired SLE law. -/
theorem slit_readout_aemeasurable_of_simple {a : Curve}
    (ha : a.Simple) :
    AEMeasurable (fun x : Curve × HField => x.1.map (S10.slitChart a))
      (paired 4 (Word.adjacent 0 0)) := by
  have hw := Lib.N6_3.ordered_adjacent 0 0
  have hf := (slitChart_spec_of_simple ha).1.2
  have hm : AEMeasurable (fun c : Curve => c.map (S10.slitChart a))
      ((paired 4 (Word.adjacent 0 0)).map Prod.fst) := by
    rw [Lib.N4_5ZT.paired_fst (by norm_num : (0 : ℝ) < 4) hw]
    exact Lib.N14_1.aemeasurable_map_chordal (by norm_num) hw hf
  exact hm.comp_aemeasurable measurable_fst.aemeasurable

theorem complementaryArmLaw_probability_of_simple {a : Curve}
    (ha : a.Simple) :
    IsProbabilityMeasure (S10.complementaryArmLaw a) := by
  let := Lib.N4_1.isProbabilityMeasure_paired (by norm_num : (0 : ℝ) < 4)
    (Lib.N6_3.ordered_adjacent 0 0)
  exact (Measure.isProbabilityMeasure_map_iff (slit_readout_aemeasurable_of_simple ha)).2
    inferInstance

theorem slit_readout_aemeasurable {a : Curve}
    (ha : a.Simple) (_hp : pole ∉ a.trace) :
    AEMeasurable (fun x : Curve × HField => x.1.map (S10.slitChart a))
      (paired 4 (Word.adjacent 0 0)) :=
  slit_readout_aemeasurable_of_simple ha

theorem complementaryArmLaw_probability {a : Curve}
    (ha : a.Simple) (_hp : pole ∉ a.trace) :
    IsProbabilityMeasure (S10.complementaryArmLaw a) :=
  complementaryArmLaw_probability_of_simple ha

theorem properArc_complementaryArmLaw_probability
    {B : Window} {W : S10.Wall} {a : Curve}
    (hB : Bornology.IsBounded (points B)) (ha : S10.ProperArc B W a) :
    IsProbabilityMeasure (S10.complementaryArmLaw a) :=
  complementaryArmLaw_probability ha.1 (properArc_pole_notMem hB ha)

end CriticalFK.P204

import CriticalFK.P781Code
import CriticalFK.P170Count
import CriticalFK.P39Trace
import CriticalFK.P495Charts

/-! P781, part 2: Borel conditions on a loop and a chart of the closed disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P781
open S08 ST3

instance closure_polish : PolishSpace SphereClosureMap := LQGMetric.polishSpace_continuousMap _ _
instance loop_polish' : PolishSpace Loop := ST3.loop_polish
instance collection_polish' : PolishSpace LoopCollection := ST3.collection_polish

theorem isClosed_trace : IsClosed {p : Loop × Sphere | p.2 ∈ p.1.trace} := by
  have hc : Continuous fun p : Loop × Sphere => infDist p.2 p.1.trace :=
    TopologicalSpace.NonemptyCompacts.lipschitz_infDist.continuous.comp
      (continuous_snd.prodMk (P39.trace_lipschitz.continuous.comp continuous_fst))
  have he : {p : Loop × Sphere | p.2 ∈ p.1.trace} = {p | infDist p.2 p.1.trace = 0} := by
    ext p
    exact (P170.trace_isClosed p.1).mem_iff_infDist_zero (P170.trace_nonempty p.1)
  rw [he]
  exact isClosed_eq hc continuous_const

theorem continuous_ev : Continuous fun p : S07.ClosedDisk × SphereClosureMap => p.2 p.1 :=
  continuous_eval.comp (continuous_snd.prodMk continuous_fst)

theorem ext_of (e : SphereClosureMap) (z : S07.ClosedDisk) : closureExtension e z = e z :=
  dite_eq_left z.2

theorem measurable_ext : Measurable fun p : SphereClosureMap × ℂ => closureExtension p.1 p.2 := by
  have hs : MeasurableSet {p : SphereClosureMap × ℂ | p.2 ∈ closedBall (0 : ℂ) 1} :=
    measurableSet_closedBall.preimage measurable_snd
  refine Measurable.dite (s := {p : SphereClosureMap × ℂ | p.2 ∈ closedBall (0 : ℂ) 1})
    (f := fun p => p.1.1 ⟨p.1.2, p.2⟩) (g := fun _ => OnePoint.infty) ?_ measurable_const hs
  exact continuous_ev.measurable.comp
    ((measurable_subtype_coe.snd.subtype_mk).prodMk measurable_subtype_coe.fst)

/-- Injective charts form a Borel set. -/
theorem measurableSet_inj : MeasurableSet {e : SphereClosureMap | Function.Injective e} := by
  have he : {e : SphereClosureMap | Function.Injective e} =
      ⋂ n : ℕ, {e | ∃ p : S07.ClosedDisk × S07.ClosedDisk, (p, e) ∈
        {q : (S07.ClosedDisk × S07.ClosedDisk) × SphereClosureMap |
          1 / ((n : ℝ) + 1) ≤ dist q.1.1 q.1.2 ∧ q.2 q.1.1 = q.2 q.1.2}}ᶜ := by
    ext e
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, not_exists, not_and]
    constructor
    · intro h n p hp e1
      rw [h e1, dist_self] at hp
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro h x y e1
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      exact h n (x, y) hn.le e1
  rw [he]
  refine MeasurableSet.iInter fun n => (closed_proj ?_).measurableSet.compl
  exact (isClosed_le continuous_const ((continuous_fst.comp continuous_fst).dist
    (continuous_snd.comp continuous_fst))).inter
    (isClosed_eq (continuous_ev.comp (by fun_prop :
        Continuous fun q : (S07.ClosedDisk × S07.ClosedDisk) × SphereClosureMap => (q.1.1, q.2)))
      (continuous_ev.comp (by fun_prop :
        Continuous fun q : (S07.ClosedDisk × S07.ClosedDisk) × SphereClosureMap => (q.1.2, q.2))))

/-! ## The sides -/

theorem side_disjoint (η : Loop) (s : Bool) : sideDomain η s ⊆ η.traceᶜ := by
  cases s
  · exact fun z hz ht => hz (Or.inl ht)
  · exact connectedComponentIn_subset _ _

theorem side_open (η : Loop) (s : Bool) : IsOpen (sideDomain η s) := by
  have ho := (P170.trace_isClosed η).isOpen_compl
  cases s
  · rw [isOpen_iff_mem_nhds]
    intro z hz
    have hz' : z ∈ η.traceᶜ := side_disjoint η false hz
    refine mem_of_superset (ho.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz')) ?_
    rintro y hy (hy' | hy')
    · exact connectedComponentIn_subset _ _ hy hy'
    · refine hz (Or.inr ?_)
      rw [connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn hz'
  · exact ho.connectedComponentIn

/-- A connected set off the loop which meets a side lies in it. -/
theorem side_sat {η : Loop} {s : Bool} {C : Set Sphere} (hC : IsPreconnected C)
    (hd : C ⊆ η.traceᶜ) {z : Sphere} (hz : z ∈ C) (hzs : z ∈ sideDomain η s) :
    C ⊆ sideDomain η s := by
  cases s
  · rintro w hw (h | h)
    · exact hd hw h
    · refine hzs (Or.inr ?_)
      change w ∈ connectedComponentIn η.traceᶜ OnePoint.infty at h
      rw [connectedComponentIn_eq h]
      exact hC.subset_connectedComponentIn hw hd hz
  · change C ⊆ connectedComponentIn η.traceᶜ OnePoint.infty
    change z ∈ connectedComponentIn η.traceᶜ OnePoint.infty at hzs
    rw [connectedComponentIn_eq hzs]
    exact hC.subset_connectedComponentIn hz hd

theorem trace_preconnected (L : Loop) : IsPreconnected L.trace :=
  isPreconnected_range (Quot.out L : ParametrizedLoop).continuous

/-- The loops on one side of a loop: a Borel relation. -/
theorem measurableSet_within :
    MeasurableSet {q : Loop × (Loop × Bool) | q.1.trace ⊆ sideDomain q.2.1 q.2.2} := by
  have hT : MeasurableSet {q : (Loop × (Loop × Bool)) × Sphere | q.2 ∈ q.1.1.trace} :=
    P170.measurableSet_trace.preimage (by fun_prop :
      Measurable fun q : (Loop × (Loop × Bool)) × Sphere => (q.1.1, q.2))
  have hS : MeasurableSet {q : (Loop × (Loop × Bool)) × Sphere | q.2 ∈ sideDomain q.1.2.1 q.1.2.2} :=
    P170.measurableSet_side.preimage (by fun_prop :
      Measurable fun q : (Loop × (Loop × Bool)) × Sphere => (q.1.2, q.2))
  have hD : MeasurableSet {q : Loop × (Loop × Bool) | ∃ z : Sphere,
      (z, (q.1, q.2.1)) ∈ {p : Sphere × (Loop × Loop) | p.1 ∈ p.2.1.trace ∧ p.1 ∈ p.2.2.trace}} := by
    have hC : IsClosed {y : Loop × Loop | ∃ z : Sphere, (z, y) ∈
        {p : Sphere × (Loop × Loop) | p.1 ∈ p.2.1.trace ∧ p.1 ∈ p.2.2.trace}} := closed_proj ?_
    · exact hC.measurableSet.preimage
        (by fun_prop : Measurable fun q : Loop × (Loop × Bool) => (q.1, q.2.1))
    exact (isClosed_trace.preimage (by fun_prop :
        Continuous fun p : Sphere × (Loop × Loop) => (p.2.1, p.1))).inter
      (isClosed_trace.preimage (by fun_prop :
        Continuous fun p : Sphere × (Loop × Loop) => (p.2.2, p.1)))
  refine Cod.meas ?_ ?_
  · refine ((Cod.of_meas hD.compl).inter (Cod.of_meas (hT.inter hS)).proj).congr fun q => ?_
    constructor
    · intro h
      obtain ⟨z, hz⟩ := P170.trace_nonempty q.1
      exact ⟨fun ⟨y, h1, h2⟩ => side_disjoint _ _ (h h1) h2, z, hz, h hz⟩
    · rintro ⟨h1, z, hz, hs⟩
      exact side_sat (trace_preconnected q.1) (fun y hy hy' => h1 ⟨y, hy, hy'⟩) hz hs
  · refine (Cod.of_meas (hT.inter hS.compl)).proj.congr fun q => ?_
    exact not_subset

/-- The open disk is mapped onto a side: a Borel relation for injective charts. -/
def Onto (q : SphereClosureMap × (Loop × Bool)) : Prop :=
  closureExtension q.1 '' ball 0 1 = sideDomain q.2.1 q.2.2

def OntoTest (q : SphereClosureMap × (Loop × Bool)) : Prop :=
  closureExtension q.1 0 ∈ sideDomain q.2.1 q.2.2 ∧
  (∀ m : ℕ, ¬ ∃ z : S07.ClosedDisk, (z, (q.1, q.2.1)) ∈
    {p : S07.ClosedDisk × (SphereClosureMap × Loop) |
      ‖(p.1 : ℂ)‖ ≤ 1 - 1 / ((m : ℝ) + 1) ∧ p.2.1 p.1 ∈ p.2.2.trace}) ∧
  (∀ n : ℕ, TopologicalSpace.denseSeq Sphere n ∈ sideDomain q.2.1 q.2.2 →
    ∃ z : S07.ClosedDisk, (z, q.1) ∈ {p : S07.ClosedDisk × SphereClosureMap |
      p.2 p.1 = TopologicalSpace.denseSeq Sphere n}) ∧
  ∀ n : ℕ, closureExtension q.1 (TopologicalSpace.denseSeq (sphere (0 : ℂ) 1) n) ∉
    sideDomain q.2.1 q.2.2

theorem onto_iff {q : SphereClosureMap × (Loop × Bool)} (hi : Function.Injective q.1) :
    Onto q ↔ OntoTest q := by
  obtain ⟨e, η, s⟩ := q
  have hc := P495.closureExtension_continuous e
  constructor
  · intro h
    change closureExtension e '' ball 0 1 = sideDomain η s at h
    refine ⟨h ▸ mem_image_of_mem _ (mem_ball_self one_pos), fun m ⟨z, hz, ht⟩ => ?_,
      fun n hn => ?_, fun n hn => ?_⟩
    · have hz1 : (z : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]
        have : 0 < 1 / ((m : ℝ) + 1) := by positivity
        have : ‖(z : ℂ)‖ ≤ 1 - 1 / ((m : ℝ) + 1) := hz
        linarith
      refine side_disjoint η s (h ▸ mem_image_of_mem _ hz1) ?_
      rw [ext_of]; exact ht
    · change _ ∈ sideDomain η s at hn
      rw [← h] at hn
      obtain ⟨z, hz, hz'⟩ := hn
      exact ⟨⟨z, ball_subset_closedBall hz⟩, (ext_of e _).symm.trans hz'⟩
    · change _ ∈ sideDomain η s at hn
      rw [← h] at hn
      obtain ⟨z, hz, hz'⟩ := hn
      set u := TopologicalSpace.denseSeq (sphere (0 : ℂ) 1) n
      have h1 := P495.closureExtension_injective hi (ball_subset_closedBall hz)
        (sphere_subset_closedBall u.2) hz'
      have h2 : ‖z‖ = 1 := by rw [h1]; exact mem_sphere_zero_iff_norm.1 u.2
      have h3 := mem_ball_zero_iff.1 hz
      linarith
  · rintro ⟨h0, h1, h2, h3⟩
    change closureExtension e '' ball 0 1 = sideDomain η s
    refine Subset.antisymm ?_ ?_
    · refine side_sat (((convex_ball (0 : ℂ) 1).isPreconnected).image _ (hc.mono ball_subset_closedBall))
        ?_ (mem_image_of_mem _ (mem_ball_self one_pos)) h0
      rintro _ ⟨z, hz, rfl⟩ ht
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball_zero_iff.1 hz))
      refine h1 m ⟨⟨z, ball_subset_closedBall hz⟩, by change ‖z‖ ≤ _; linarith, ?_⟩
      rw [← ext_of]; exact ht
    · have hK : IsClosed (range e) := (isCompact_range e.continuous).isClosed
      have hs : sideDomain η s ⊆ range e := by
        by_contra hn
        obtain ⟨y, hy, hy'⟩ := not_subset.1 hn
        obtain ⟨n, hu⟩ := (TopologicalSpace.denseRange_denseSeq Sphere).exists_mem_open
          ((side_open η s).inter hK.isOpen_compl) ⟨y, hy, hy'⟩
        obtain ⟨z, hz⟩ := h2 n hu.1
        exact hu.2 ⟨z, hz⟩
      intro y hy
      obtain ⟨z, rfl⟩ := hs hy
      refine ⟨z, ?_, ext_of e z⟩
      by_contra hz
      have hz1 : (z : ℂ) ∈ sphere (0 : ℂ) 1 := by
        rw [← closedBall_sdiff_ball]; exact ⟨z.2, hz⟩
      have hO : IsOpen {u : sphere (0 : ℂ) 1 | closureExtension e u ∈ sideDomain η s} :=
        (side_open η s).preimage (hc.comp_continuous continuous_subtype_val
          fun u => sphere_subset_closedBall u.2)
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (sphere (0 : ℂ) 1)).exists_mem_open hO
        ⟨⟨z, hz1⟩, by change closureExtension e z ∈ sideDomain η s; rw [ext_of]; exact hy⟩
      exact h3 n hn

theorem measurable_side {T : Type} [MeasurableSpace T] {f : T → Loop × Bool} {g : T → Sphere}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {t | g t ∈ sideDomain (f t).1 (f t).2} :=
  P170.measurableSet_side.preimage (hf.prodMk hg)

theorem measurableSet_ontoTest : MeasurableSet {q | OntoTest q} := by
  have hx (z : ℂ) : Measurable fun q : SphereClosureMap × (Loop × Bool) => closureExtension q.1 z :=
    measurable_ext.comp (measurable_fst.prodMk measurable_const)
  refine (measurable_side measurable_snd (hx 0)).inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · refine forall_meas fun m => ?_
    have hC : IsClosed {y : SphereClosureMap × Loop | ∃ z : S07.ClosedDisk, (z, y) ∈
        {p : S07.ClosedDisk × (SphereClosureMap × Loop) |
          ‖(p.1 : ℂ)‖ ≤ 1 - 1 / ((m : ℝ) + 1) ∧ p.2.1 p.1 ∈ p.2.2.trace}} := closed_proj ?_
    · exact (hC.measurableSet.preimage (by fun_prop :
        Measurable fun q : SphereClosureMap × (Loop × Bool) => (q.1, q.2.1))).compl
    exact (isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
      continuous_const).inter (isClosed_trace.preimage ((continuous_snd.comp continuous_snd).prodMk
        (continuous_ev.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))))
  · refine forall_meas fun n => ?_
    have h1 := measurable_side (T := SphereClosureMap × (Loop × Bool)) measurable_snd
      (measurable_const (a := TopologicalSpace.denseSeq Sphere n))
    have h2 : MeasurableSet {e : SphereClosureMap | ∃ z : S07.ClosedDisk, (z, e) ∈
        {p : S07.ClosedDisk × SphereClosureMap | p.2 p.1 = TopologicalSpace.denseSeq Sphere n}} :=
      (closed_proj (isClosed_eq continuous_ev continuous_const)).measurableSet
    exact h1.imp (h2.preimage measurable_fst)
  · exact forall_meas fun n => (measurable_side measurable_snd (hx _)).compl

end CriticalFK.P781

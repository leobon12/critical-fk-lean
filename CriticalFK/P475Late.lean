import CriticalFK.P465Layer
import CriticalFK.P465Born
import CriticalFK.P212Birth
import CriticalFK.P110Mob
import CriticalFK.P466Param

/-! P475: **every point of the disk is separated from the target after a finite time.** The components of the complement of the trunk are bounded,
and the path tends to the target. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P475
open S44 S10
open S07 (geometricMarks)
open S05 (parentTrace targetComponent)
open P465 (Good)

variable {h : HField} {g : S05.Geometry} {x y : ℂ}

/-- The components of the complement of the trunk are bounded. -/
def Bdd (h : HField) : Prop := ∀ A, IsComp (IGBlueprint.H \ (S44.line h).finiteTrace) A → Bornology.IsBounded A

theorem ae_bdd (h3 : Q13_trunk) : ∀ᵐ h ∂zeroLaw, Bdd h := by
  filter_upwards [h3.2.2.2] with h hh A hA
  obtain ⟨p, hp, rfl⟩ := hh.2.1.pocket A hA
  exact ((hh.2.1.many p.side (by norm_num [avoid])).2.1 p hp rfl).2.2.1

theorem trunk_closed (h : HField) : IsClosed (S44.line h).finiteTrace :=
  (IGBlueprint.Lib.N37_3.isCompact_trace _).isClosed.preimage OnePoint.continuous_coe

/-- A point of the trunk is on the path. -/
theorem trunk_on (G : Good h g) {w : ℂ} (hw : w ∈ (S44.line h).finiteTrace) : ∃ t, g.full t = w := by
  obtain ⟨r, hr, e⟩ := hw
  have h1 : r < 1 := by
    refine hr.2.lt_of_ne ?_
    rintro rfl
    exact OnePoint.coe_ne_infty w (e.symm.trans G.nice.fin)
  obtain ⟨t, ht, ec⟩ := P465.clock_onto G.nice G.tour (P465.inv r)
  refine ⟨t, OnePoint.coe_injective ?_⟩
  rw [(G.tour.off t ht).1, G.tour.trunk, ec]
  refine (G.nice.pt_trunk _).trans ?_
  rw [P465.inv_spec hr.1 h1]; exact e

theorem cut_late (G : Good h g) (hB : Bdd h) (hd : GoodMarks x y) {z : ℂ} (hz : z ∈ IGBlueprint.D) :
    ∃ T, ∀ t, T ≤ t → z ∉ targetComponent (geometricMarks x y) g t := by
  have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
  have hm1 := P101.mid_norm x y
  set m := P101.mid x y with hmd
  have hy : x * m ^ 2 = y := P101.mid_sq hd.1 hd.2.1
  have hM := P465.marks hd
  have tr : ∀ s, parentTrace (geometricMarks x y) g s = P110.Mo x m (g.full s) := P465.trace_mo hd G.tame
  obtain ⟨w, hw, rfl⟩ := (P110.mo_bij hd.1 hm1 hm).surjOn hz
  by_cases ht : w ∈ (S44.line h).finiteTrace
  · obtain ⟨s, rfl⟩ := trunk_on G ht
    refine ⟨s, fun t hst hn => (P212.target_off hM G.tame t hn).2 ⟨s, ⟨zero_le, hst⟩, tr s⟩⟩
  set A := connectedComponentIn (IGBlueprint.H \ (S44.line h).finiteTrace) w with hA
  have hHo : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have ho : IsOpen (IGBlueprint.H \ (S44.line h).finiteTrace) := hHo.sdiff (trunk_closed h)
  have hAo : IsOpen A := ho.connectedComponentIn
  have hAs : A ⊆ IGBlueprint.H := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hK : IsCompact (closure A) := (hB A ⟨w, ⟨hw, ht⟩, rfl⟩).isCompact_closure
  have hKH : ∀ v ∈ closure A, 0 ≤ v.im := fun v hv =>
    closure_minimal (s := A) (t := {v : ℂ | 0 ≤ v.im}) (fun v hv => (show 0 < v.im from hAs hv).le) (isClosed_le continuous_const Complex.continuous_im) hv
  have hKc : IsCompact (P110.Mo x m '' closure A) :=
    hK.image_of_continuousOn fun v hv => (P110.mo_cont hm (hKH v hv)).continuousAt.continuousWithinAt
  have hyK : y ∉ P110.Mo x m '' closure A := by
    rintro ⟨v, hv, e⟩; exact P110.mo_ne hd.1 hm1 hm (hKH v hv) (e.trans hy.symm)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl y hyK
  have hfar : Tendsto (fun s => P110.Mo x m (g.full s)) atTop (𝓝 y) := by
    have h6 : Tendsto g.full atTop (Bornology.cobounded ℂ) := by
      rw [← P466.comap_pole]; exact tendsto_comap_iff.2 G.tour.far
    have := (P110.mo_infty (x := x) (m := m)).comp h6
    rwa [hy] at this
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hfar.eventually (Metric.ball_mem_nhds y hr))
  refine ⟨T, fun t hTt hn => ?_⟩
  have hVo : IsOpen (P110.Mo x m '' A) := by
    refine QuantumZipper.CA.isOpen_image_of_injOn hHo ?_ ?_ ?_ ?_
    · exact fun v hv => (P110.mo_cont hm (show 0 < v.im from hv).le).differentiableWithinAt
    · exact (P110.mo_inj hd.1 hm1 hm).mono fun v (hv : 0 < v.im) => (show 0 ≤ v.im from hv.le)
    · exact hAo
    · exact hAs
  obtain ⟨e, he, hey⟩ := P212.target_close hM G.tame t hr
  obtain ⟨p, hp, hpf⟩ := P211.meets_frontier (P112.comp_conn (P112.target_spec hM G.tame t).1) hVo
    ⟨_, hn, ⟨w, mem_connectedComponentIn ⟨hw, ht⟩, rfl⟩⟩ ⟨e, he, fun k => hb hey (image_mono subset_closure k)⟩
  have hpK : p ∈ P110.Mo x m '' closure A :=
    closure_minimal (image_mono subset_closure) hKc.isClosed (frontier_subset_closure hpf)
  have hpV : p ∉ P110.Mo x m '' A := fun k => by
    rw [hVo.frontier_eq] at hpf; exact hpf.2 k
  obtain ⟨q, hq, rfl⟩ := hpK
  have hpD := (P212.target_off hM G.tame t hp).1
  have hqH : q ∈ IGBlueprint.H := by
    refine lt_of_le_of_ne (hKH q hq) fun k => ?_
    exact (mem_ball_zero_iff.1 hpD).ne (P110.mo_real hd.1 hm1 hm k.symm)
  have hqt : q ∈ (S44.line h).finiteTrace := by
    by_contra k
    refine hpV ⟨q, ?_, rfl⟩
    have h1 : q ∈ connectedComponentIn (IGBlueprint.H \ (S44.line h).finiteTrace) q := mem_connectedComponentIn ⟨hqH, k⟩
    obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 hq _ ho.connectedComponentIn h1
    rw [hA, connectedComponentIn_eq hv', ← connectedComponentIn_eq hv]; exact h1
  obtain ⟨s, rfl⟩ := trunk_on G hqt
  rcases le_total s t with k | k
  · exact (P212.target_off hM G.tame t hp).2 ⟨s, ⟨zero_le, k⟩, tr s⟩
  · exact hb (hT s (hTt.trans k)) ⟨_, hq, rfl⟩

end CriticalFK.P475

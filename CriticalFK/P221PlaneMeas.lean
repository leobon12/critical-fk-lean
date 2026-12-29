import CriticalFK.P221PlaneContact

/-! Local exhaustion removes boundedness from the Borel rim/contact tests. -/
noncomputable section
open Set Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 P211

theorem closure_sub_iff_local (A B : Window) :
    closure (points A) ⊆ points B ↔
      ∀ n, closure (points (A ⊓ P201.bl n)) ⊆ points B := by
  constructor
  · exact fun h n => (closure_mono inter_subset_left).trans h
  · intro h z hz
    obtain ⟨n, hn, _⟩ := P201.exists_bl isOpen_univ (mem_univ z)
    apply h n
    exact (P201.bl n).isOpen.closure_inter ⟨hz, hn⟩

theorem measurable_closure_sub {Ω : Type*} [MeasurableSpace Ω]
    {f g : Ω → Window} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {ω | closure (points (f ω)) ⊆ points (g ω)} := by
  have he : {ω | closure (points (f ω)) ⊆ points (g ω)} =
      ⋂ n, {ω | closure (points (f ω ⊓ P201.bl n)) ⊆ points (g ω)} := by
    ext ω
    simpa only [mem_ofPred_eq, mem_iInter] using closure_sub_iff_local (f ω) (g ω)
  rw [he]
  refine .iInter fun n => P212.meas_closure_sub
    (P201.meas_inf.comp (hf.prodMk (measurable_const (a := P201.bl n)))) hg fun ω => ?_
  have hb : Bornology.IsBounded (points (P201.bl n)) := by
    unfold P201.bl
    exact Metric.isBounded_ball
  exact hb.subset inter_subset_right

section
variable {Ω : Type} [MeasurableSpace Ω] {V : Window}
  {h : Ω → Fld V} {N : Ω → HalfNode}
  (hs : TwoValuedFamilySpec twoValuedFamily) (hh : Measurable h) (hN : P212.MNode h N)
include hs hh hN

theorem meas_plane_rim : MeasurableSet {ω | Rim (N ω)} := by
  unfold Rim
  simp only [ofPred_forall]
  exact .iInter fun n => P212.meas_imp (P212.meas_index hs hh hN n)
    (measurable_closure_sub (P212.meas_fcell hs hh hN n) hN.dom)

theorem meas_plane_reach : MeasurableSet {ω | Reach (N ω)} := by
  unfold Reach
  simp only [ofPred_forall]
  exact .iInter fun n => P212.meas_imp (meas_index' hs hh hN n)
    (measurable_closure_sub (mnode_ch hs hh hN n).dom hN.dom).compl

theorem meas_plane_link : MeasurableSet {ω | Link (N ω)} := by
  have hcl : ∀ i k, MeasurableSet {ω | ¬ closure (points ((ch (N ω) i).domain ⊓ P201.bl k)) ⊆
      points (N ω).domain} := fun i k =>
    (measurable_closure_sub (P201.meas_inf.comp ((mnode_ch hs hh hN i).dom.prodMk
      (measurable_const (a := P201.bl k)))) hN.dom).compl
  exact all_m fun b => all_m fun n => P212.meas_imp ((P201.meas_sub (P201.bl n).isOpen).preimage hN.dom)
    (P212.meas_imp (meas_hit (hN.layer hs hh) n) (ex_m fun i => ex_m fun k => ex_m fun l =>
      and_m (meas_index' hs hh hN i) (and_m (measurableSet_eq_fun (mnode_ch hs hh hN i).mean
        (hN.mean.add_const _)) (and_m (ex_m fun m => and_m ((P201.meas_mem _).preimage (mnode_ch hs hh hN i).dom)
          (.const _)) (and_m (.const _) (and_m (hcl i k) (hcl i l)))))))
end

end CriticalFK.P221

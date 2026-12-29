import CriticalFK.P738Touch
import CriticalFK.P738Reads
import CriticalFK.P221PlaneContact
import CriticalFK.P221RawRim
import CriticalFK.P221WallRegularity
import CriticalFK.P221BoundedNice
import CriticalFK.P221Plan

/-! The facts about one node which survive on an exterior side, at every raw
descendant of every side of every wall. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P738
open S10 S11 P221

structure PNice (N : HalfNode) : Prop where
  dir : IsDirichletDomain N.domain
  two : PlaneTwo N
  rim : P211.Rim N
  touch : Touch N.domain (P211.HL N) (N.mean * heightGap)
  comp : P211.Comp2 N
  sel : P211.Sel N
  inv : P211.Inv N
  read : P211.Reads N.domain (N.mean * heightGap) N.field

def RawPNice (R : HalfNode) : Prop :=
  ∀ a : List ℕ, (points (sweepNode R.domain R.mean R.field a).domain).Nonempty →
    PNice (sweepNode R.domain R.mean R.field a)

/-- A property which is measurable along measurable nodes is a scalar property. -/
theorem scalar_meas_of {q : HalfNode → Prop}
    (hq : ∀ (Ω : Type) [MeasurableSpace Ω] (V : Window) (h : Ω → Fld V) (N : Ω → HalfNode),
      Measurable h → P212.MNode h N → MeasurableSet {ω | q (N ω)}) :
    ScalarPropertyMeas (fun E m h => q (rootNode E m h)) := by
  intro U
  let N : Window × ℝ × Fld U → HalfNode := fun y =>
    rootNode (y.1 ⊓ U) y.2.1 (restrictField (y.1 ⊓ U) y.2.2)
  have hN : P212.MNode (fun y : Window × ℝ × Fld U => y.2.2) N :=
    ⟨P201.meas_inf.comp (measurable_fst.prodMk measurable_const),
      measurable_fst.comp measurable_snd, measurable_const, measurable_const,
      fun _ => inf_le_right, fun _ => rfl⟩
  convert (measurable_fst (Lib.N25_1.measurableSet_le_window U)).inter
    (hq _ U _ N (measurable_snd.comp measurable_snd) hN) using 1
  ext y
  refine and_congr_right fun hle => ?_
  have he : y.1 ⊓ U = y.1 := inf_eq_left.mpr hle
  change q (rootNode y.1 y.2.1 (restrictField y.1 y.2.2)) ↔
    q (rootNode (y.1 ⊓ U) y.2.1 (restrictField (y.1 ⊓ U) y.2.2))
  rw [he]

theorem meas_touch {Ω : Type} [MeasurableSpace Ω] {V : Window} {h : Ω → Fld V}
    {N : Ω → HalfNode} (hh : Measurable h) (hN : P212.MNode h N) :
    MeasurableSet {ω | Touch (N ω).domain (P211.HL (N ω)) ((N ω).mean * heightGap)} := by
  have hs := P201.U6_1a_new.1
  simp only [← touchB_iff]
  have hc := fun i => (P211.mnode_ch hs hh hN i).dom
  exact P211.all_m fun b => P211.all_m fun n =>
    P212.meas_imp ((P201.meas_sub (P201.bl n).isOpen).preimage hN.dom)
      (P212.meas_imp (P211.meas_hit (hN.layer hs hh) n) (P211.ex_m fun i =>
        P211.and_m (P211.meas_index' hs hh hN i) (P211.and_m
          (measurableSet_eq_fun ((P202.measurable_label_apply i).comp (hN.layer hs hh))
            ((hN.mean.mul_const _).add_const _))
          (P211.and_m (P211.ex_m fun m => P211.and_m ((P201.meas_mem _).preimage (hc i))
            (.const _)) (measurable_closure_sub (hc i) hN.dom).compl))))

theorem inv_ae {E : Window} (hE : IsDirichletDomain E) (m : ℝ) :
    ∀ᵐ k ∂gffLaw E (fun _ => m * heightGap), P211.Inv (rootNode E m k) := by
  filter_upwards [ae_all_iff.mpr fun z : ℤ => Bounded.fullLayer_shift hE m (4 * z)] with k hk z n
  have := hk z
  unfold P211.Hit
  show ((fullLayer E (m + 4 * z) (IGBlueprint.shift k (4 * z * heightGap))).trace ∩ _).Nonempty ↔ _
  rw [this]; rfl

/-- Every raw node of every side of every wall, given the composition identities. -/
theorem wall_raw_pnice (hcomp : AllSideComposition) (hb : U6_1b) (hh : U6_1h) (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → ∀ s : Side,
      RawPNice (P211.sideNode J W s) := by
  have hs := P201.U6_1a_new.1
  filter_upwards [wall_rawProperty_new hb hh scalar_dirichlet_meas scalar_dirichlet_ae p,
    wall_rawProperty_new hb hh scalar_planeTwo_meas scalar_planeTwo_ae p,
    wall_rawProperty_new hb hh scalar_rim_meas scalar_rim_ae p,
    wall_rawProperty_new hb hh (scalar_meas_of (q := fun N => Touch N.domain (P211.HL N) (N.mean * heightGap))
      fun _ _ _ _ _ h hN => meas_touch h hN)
      (fun E hE m => touch_ae hE m) p,
    wall_rawProperty_new hb hh (scalar_meas_of (q := P211.Comp2) fun _ _ _ _ _ h hN => P211.meas_comp hs h hN)
      (fun E hE m => (hcomp E hE m).mono fun _ h => h.1) p,
    wall_rawProperty_new hb hh (scalar_meas_of (q := P211.Sel) fun _ _ _ _ _ h hN => P211.meas_sel hs h hN)
      (fun E hE m => (hcomp E hE m).mono fun _ h => h.2) p,
    wall_rawProperty_new hb hh (scalar_meas_of (q := P211.Inv) fun _ _ _ _ _ h hN => P211.meas_inv hs h hN)
      (fun E hE m => inv_ae hE m) p,
    wall_rawProperty_new hb hh scalar_reads_meas scalar_reads_ae p]
    with J h1 h2 h3 h4 h5 h6 h7 h8 W hW s a ha
  exact ⟨h1 W hW s a ha, ⟨(h2 W hW s a ha).A, (h2 W hW s a ha).F⟩, h3 W hW s a ha,
    h4 W hW s a ha, h5 W hW s a ha, h6 W hW s a ha, h7 W hW s a ha, h8 W hW s a ha⟩

theorem RawPNice.geometry {R : HalfNode} (h : RawPNice R) : RawPlaneGeometry R :=
  fun a ha => ⟨(h a ha).two, (h a ha).comp, (h a ha).rim⟩

theorem RawPNice.readers {R : HalfNode} (h : RawPNice R) : RawDirichletReads R :=
  fun a ha => ⟨(h a ha).dir, (h a ha).two.A, (h a ha).read⟩

theorem pnice_ch {c : ℝ} {N : HalfNode} {i : ℕ} (h : PNice (nextHalf c N i)) :
    PNice (P211.ch N i) :=
  ⟨h.dir, ⟨h.two.A, h.two.F⟩, h.rim, h.touch, h.comp, h.sel, h.inv, h.read⟩

/-- Two lifts of one field give the same full layer. -/
theorem same_layer {H H' : HalfNode} (hH : PNice H) (hH' : PNice H') (hd : H'.domain = H.domain)
    {T : PlaneField} {z : ℤ} (h1 : H.field = restrictField H.domain T)
    (h2 : H'.field = restrictField H'.domain (IGBlueprint.shift T ((z : ℝ) * commonPeriod))) :
    (P211.FF H').trace = (P211.FF H).trace := by
  have h0 := heightGap_pos
  have r1 := hH.read
  have r2 := hH'.read
  have i1 := hH.inv z
  have hD := hH.dir
  obtain ⟨D, m, k, a, b⟩ := H
  obtain ⟨D', m', k', a', b'⟩ := H'
  dsimp only at hd h1 h2 hD r1 r2 i1
  subst hd
  have e : (z : ℝ) * commonPeriod = 4 * z * heightGap := by unfold commonPeriod; ring
  rw [Lib.N21_2.restrict_shift le_top, ← h1, e] at h2
  subst h2
  have h3 := reads_unique_dirichlet hD r1 r2
  have h4 : m' = m + 4 * z := by
    have : (m' - (m + 4 * z)) * heightGap = 0 := by rw [sub_mul, h3]; ring
    linarith [(mul_eq_zero.1 this).resolve_right h0.ne']
  subst h4
  exact Subset.antisymm (P211.sub_of_hit fun n => (i1 n).1) (P211.sub_of_hit fun n => (i1 n).2)

end CriticalFK.P738

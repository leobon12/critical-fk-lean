import CriticalFK.P1205Defs
import CriticalFK.P1224Main

/-! P1205: the normalized lift is measurable, is a real lift, and its trace on a side without the
pole can only be the datum. No measurable choice of the side chart is used. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1205
open S10 P38 P203 P1065 P1167

theorem measurableSet_readsAt (U : Window) (k : ℤ) :
    MeasurableSet {p : S10.Wall × Fld U | ReadsAt U p.1 p.2 k} := by
  have hm : Measurable fun p : S10.Wall × Fld U =>
      (inner p.1, innerDatum p.1 - k * commonPeriod, p.2) :=
    (measurable_inner.comp measurable_fst).prodMk
      (((measurable_innerDatum.comp measurable_fst).sub_const _).prodMk measurable_snd)
  exact hm (measurableLocal_level P1223.measurable_good U)

theorem measurable_turns (U : Window) :
    Measurable fun p : S10.Wall × Fld U => turns U p.1 p.2 := by
  refine (measurable_of_countable dec).comp
    (measurable_find (fun p : S10.Wall × Fld U => turns_ex U p.1 p.2) fun m =>
      (measurableSet_readsAt U _).union ?_)
  have he : {p : S10.Wall × Fld U | ∀ j, ¬ ReadsAt U p.1 p.2 (dec j)} =
      ⋂ j, {p | ReadsAt U p.1 p.2 (dec j)}ᶜ := by ext p; simp
  change MeasurableSet {p : S10.Wall × Fld U | ∀ j, ¬ ReadsAt U p.1 p.2 (dec j)}
  rw [he]
  exact MeasurableSet.iInter fun j => (measurableSet_readsAt U _).compl

theorem measurable_normal (U : Window) :
    Measurable fun p : S10.Wall × Fld U => normal U p.1 p.2 := by
  have h1 : Measurable fun p : S10.Wall × Fld U => ((turns U p.1 p.2 : ℤ) : ℝ) :=
    (measurable_of_countable _).comp (measurable_turns U)
  have h3 : Measurable fun p : S10.Wall × Fld U =>
      (-(((turns U p.1 p.2 : ℤ) : ℝ) * commonPeriod), p.2) :=
    (h1.mul_const commonPeriod).neg.prodMk measurable_snd
  have h2 := (measurable_heightShift U).comp h3
  convert h2 using 1
  funext p
  show _ = fieldHeightEquiv U (-(-(((turns U p.1 p.2 : ℤ) : ℝ) * commonPeriod))) p.2
  rw [neg_neg]
  rfl

theorem measurable_auxRep : Measurable fun J : AuxiliaryField => J.rep :=
  Lib.N21_2Fin.measurable_rep commonPeriod_pos

theorem measurable_wallRep : Measurable fun x : PalmSample => (x.2, x.1.1.rep) :=
  Measurable.prodMk measurable_snd (measurable_auxRep.comp measurable_fst.fst)

theorem measurable_normal_comp {X : Type} [MeasurableSpace X] {W : X → S10.Wall}
    {h : X → PlaneField} (hp : Measurable fun x => (W x, h x)) :
    Measurable fun x => normal ⊤ (W x) (h x) := by
  intro E hE
  have h1 : MeasurableSet {p : S10.Wall × PlaneField | normal ⊤ p.1 p.2 ∈ E} :=
    measurable_normal ⊤ hE
  exact hp h1

theorem measurable_sphereLift : Measurable sphereLift :=
  measurable_normal_comp (W := fun x : PalmSample => x.2) (h := fun x => x.1.1.rep)
    measurable_wallRep

theorem sphereLift_real (x : PalmSample) : IsRealLift x.1.1 (sphereLift x) := by
  have h : reduceField commonPeriod x.1.1.rep = reduceField commonPeriod (sphereLift x) :=
    Lib.N21_2Fin.reduce_eq_iff.2 ⟨turns ⊤ x.2 x.1.1.rep, rfl⟩
  exact h.symm.trans (Lib.N21_2Fin.reduce_rep commonPeriod_pos _)

/-- Off the loop, the side without the pole is the bounded side. -/
theorem eq_innerSide {W : S10.Wall} (hp : pole ∉ W.loop.trace) {s : Side}
    (hs : pole ∉ W.side s) : s = innerSide W := by
  unfold innerSide
  split_ifs with h
  · cases s with
    | left => exact (hs h).elim
    | right => rfl
  · cases s with
    | left => rfl
    | right => exact ((mem_some_side hp).elim h hs).elim

theorem innerSide_noPole (W : S10.Wall) : pole ∉ W.side (innerSide W) := by
  unfold innerSide
  split_ifs with h
  · exact fun h' => (sides_disjoint W).le_bot ⟨h, h'⟩
  · exact h

/-- The trace can only be the datum. -/
theorem trace_datum {W : S10.Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) {h : PlaneField}
    (hl : Level P1223.good (inner W) (innerDatum W) (restrictField (inner W) h)) {c : ℝ}
    (hc : AngularTrace h (sideChart W (innerSide W)) c) : c = innerDatum W := by
  have hB := boundedDisk_inner hW hp
  obtain ⟨x, z, hz, -⟩ := (isConnected_onSphere hB).nonempty
  obtain ⟨q, hq⟩ := P202.denseRange_rationalPoint.exists_mem_open (inner W).isOpen ⟨z, hz⟩
  have hf := (P205.sideChart_spec hW (innerSide W)).1
  rw [← onSphere_inner hW] at hf
  have hT : ThinTrace := P1224.Gap2_of
  obtain ⟨θ, χ, hχ, hne, ht⟩ := hT (inner W) hB _ hq _ hf h _
    (P1223.thinBound_good (hl.2 q (boundedDisk_disky hB hq)))
  exact (mul_right_cancel₀ hne (tendsto_nhds_unique ht (hc θ χ hχ))).symm

end CriticalFK.P1205

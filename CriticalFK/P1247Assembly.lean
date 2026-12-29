import CriticalFK.P1247Transfer
import CriticalFK.P1247Match
import CriticalFK.P1225Plan

/-! P1247: from the conditional product over the whole field to the pair law, both orders. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1247
open S10 P801 P1018 P1065 P1225

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : StandardBorelSpace ChartField := chartField_standardBorel
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
local instance : Nonempty AuxiliaryField := ⟨reduceField commonPeriod 0⟩

/-- The pair law is the image of the conditional product over the whole field. -/
theorem pairLaw_map (Q : ProbabilityMeasure WallSample)
    (hQ : (Q : Measure WallSample).map Prod.fst = auxiliaryLaw) (g : Generator)
    [IsProbabilityMeasure (movedLaw Q g)] :
    pairLaw Q g = (fullPair (Q : Measure WallSample) (movedLaw Q g)).map
      (fun y => (chartPart y.1, y.2)) := by
  have : IsProbabilityMeasure (leftLaw Q) :=
    inferInstanceAs (IsProbabilityMeasure ((Q : Measure WallSample).map _))
  have : IsProbabilityMeasure (rightLaw Q g) :=
    inferInstanceAs (IsProbabilityMeasure ((Q : Measure WallSample).map _))
  have : IsProbabilityMeasure ((Q : Measure WallSample).map chartRead) := inferInstance
  have : IsProbabilityMeasure ((movedLaw Q g).map chartRead) := inferInstance
  have h1 := condKernel_chartRead (Q : Measure WallSample) hQ
  have h2 := condKernel_chartRead (movedLaw Q g) (movedLaw_fst _ hQ g)
  have : IsProbabilityMeasure chartLaw :=
    inferInstanceAs (IsProbabilityMeasure (auxiliaryLaw.map chartPart))
  have he : pairLaw Q g = chartLaw.compProd
      (((Q : Measure WallSample).condKernel.prod (movedLaw Q g).condKernel).comap
        full measurable_full) := by
    unfold pairLaw
    apply Measure.compProd_congr
    have hr : (rightLaw Q g).condKernel = ((movedLaw Q g).map chartRead).condKernel :=
      condKernel_congr (movedLaw_chartRead Q hQ g).symm
    have hl : (leftLaw Q).condKernel = ((Q : Measure WallSample).map chartRead).condKernel := rfl
    filter_upwards [h1, h2] with u hu hv
    rw [Kernel.comap_apply, Kernel.prod_apply, Kernel.prod_apply, hr, hv, hl, hu,
      Kernel.comap_apply, Kernel.comap_apply]
  have hc : auxiliaryLaw.compProd (((((Q : Measure WallSample).condKernel.prod
      (movedLaw Q g).condKernel).comap full measurable_full)).comap chartPart
        P1063.measurable_chartPart) = fullPair (Q : Measure WallSample) (movedLaw Q g) := by
    unfold fullPair
    apply Measure.compProd_congr
    filter_upwards [full_chartPart] with J hJ
    rw [Kernel.comap_apply, Kernel.comap_apply, hJ]
  rw [he]
  unfold chartLaw
  rw [← map_compProd_comap P1063.measurable_chartPart, hc]

section one
variable {a b : ST3.Sphere} {h k m : PlaneField} {S T : WallSystem} {d i : ℝ} {J : AuxiliaryField}

theorem trace_of (hS : ValidSystem false S) (hs : RootedSphereHierarchy a h S)
    (hm : OffZero h m i) {W : S10.Wall} (hW : Occurs S W) (s : Side) :
    AngularTrace m (sideChart W s) (realSideMean h W s + i) :=
  trace_offZero (P205.sideChart_spec (P202.valid_of hS hW) s).1 hm ((hs.1 W hW).2 s)

theorem ann_of (D : Data a b h k S T d) (hl : IsRealLift J m) (hm : OffZero h m i)
    (hn : OffZero k m (i - d)) (hA : Everywhere a b Annulus (J, (S, T))) : Ann a b h k S T d := by
  intro P R t r hP hR ha hb hsub hg
  refine hA P R t r m _ _ hP hR ha hb hl (trace_of D.vS D.hS hm hP t)
    (trace_of D.vT D.hT hn hR r) hsub (hg.trans_eq (congrArg abs ?_))
  change _ = (realSideMean k R r + (i - d)) - (realSideMean h P t + i)
  ring

/-- The child with the other label is enclosed. -/
theorem pocket_ne (D : Data a b h k S T d) (hm : OffZero h m i) (hn : OffZero k m (i - d))
    {P R X : S10.Wall} {t r o : Side} {c e f : ℝ}
    (hp : Pocket a b (J, (S, T)) m P R X t r o c e f) (hne : f ≠ e) :
    Enclosed T R r (X.side o) := by
  have h1 := P205.trace_unique hp.trace_base (trace_of D.vS D.hS hm hp.base t)
  have h2 := P205.trace_unique hp.trace_other (trace_of D.vT D.hT hn hp.other r)
  have h3 := P205.trace_unique hp.trace_child (trace_of D.vS D.hS hm hp.child.1 o)
  refine enclosed_of_ne D hp.base hp.other hp.avoidsA hp.avoidsB hp.child hp.inside hp.closed ?_ ?_
  · rw [← hp.step, h1, h2]; congr 1; ring
  · intro he
    exact hne (by rw [h3, h2, he]; ring)

theorem enc_of (D : Data a b h k S T d) (hab : a = pole ∨ b = pole) (hl : IsRealLift J m)
    (hm : OffZero h m i) (hn : OffZero k m (i - d))
    (H : ∀ P R X t r o c e f, Pocket a b (J, (S, T)) m P R X t r o c e f →
      Enclosed T R r (X.side o)) : Enc a b h k S T d := by
  intro P R X t r o hP hR ha hb hX ho hc hg
  have hXP : closure (X.side o) ⊆ P.side t :=
    P1119.closure_of_inn D.vS hP (P209.inn_of_child D.vS hP hX ho)
  refine H P R X t r o _ _ _ ⟨hP, hR, ha, hb, hX, ho, hc, ?_, hl, trace_of D.vS D.hS hm hP t,
    trace_of D.vT D.hT hn hR r, trace_of D.vS D.hS hm hX.1 o, ?_, ?_⟩
  · rcases hab with rfl | rfl
    · exact fun h' => ha (hXP h')
    · exact fun h' => hb (hc h')
  · rw [← hg]; congr 1; ring
  · have := heightGap_pos
    rcases child_mean D.vS D.hS hP ha hX ho with h1 | h1
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith

end one

/-- Two aligned lifts with all one-rooted and comparison facts. -/
def Al (a b : ST3.Sphere) (y : AuxiliaryField × (WallSystem × WallSystem)) : Prop :=
  ∃ h k d, Data a b h k y.2.1 y.2.2 d ∧ ∀ m, IsRealLift y.1 m →
    ∃ i, OffZero h m i ∧ OffZero k m (i - d)

theorem Al.symm {a b : ST3.Sphere} {y : AuxiliaryField × (WallSystem × WallSystem)}
    (hy : Al a b y) : Al b a (y.1, (y.2.2, y.2.1)) := by
  obtain ⟨h, k, d, D, H⟩ := hy
  refine ⟨k, h, -d, D.symm, fun m hm => ?_⟩
  obtain ⟨i, h1, h2⟩ := H m hm
  exact ⟨i - d, h2, by rwa [sub_neg_eq_add, sub_add_cancel]⟩

theorem Al.other {a b : ST3.Sphere} {y : AuxiliaryField × (WallSystem × WallSystem)}
    (hy : Al a b y) : ∀ m P R X t r o c e f, Pocket a b y m P R X t r o c e f → f ≠ e →
      Enclosed y.2.2 R r (X.side o) := by
  obtain ⟨h, k, d, D, H⟩ := hy
  intro m P R X t r o c e f hp hne
  obtain ⟨i, h1, h2⟩ := H m hp.lift
  exact pocket_ne D h1 h2 hp hne

/-- Lifts of the chart field are aligned with the lifts of the whole field. -/
theorem offZero_of {J : AuxiliaryField} {u : ChartField} (hJ : chartPart J = u)
    {h k m : PlaneField} {j : ℤ} (hh : ChartLift u h) (hhk : ChartAligned h k j)
    (hm : IsRealLift J m) :
    ∃ i : ℝ, OffZero h m i ∧ OffZero k m (i - (j : ℝ) * commonPeriod) := by
  have hl : IsRealLift J J.rep := Lib.N21_2.reduce_rep commonPeriod_pos J
  obtain ⟨i, hi⟩ := chart_aligned_of_lifts hh (k := J.rep) hJ
  obtain ⟨l, rfl⟩ := lifts_shift hm hl
  refine ⟨(i : ℝ) * commonPeriod + (l : ℝ) * commonPeriod, fun φ hφ => ?_, fun φ hφ => ?_⟩
  · rw [Lib.N21_2.shift_apply, aligned_apply hi φ hφ]; ring
  · rw [Lib.N21_2.shift_apply, aligned_apply hi φ hφ, aligned_apply hhk φ hφ]; ring

/-- **Assembly.** -/
theorem near_ae (Q : ProbabilityMeasure WallSample)
    (hg : P203.SphereGeometry false (Q : Measure WallSample))
    (hr : RootedLifts Q .inversion) (hc : Comparisons Q .inversion)
    (hA : ∀ᵐ y ∂fullPair (Q : Measure WallSample) (movedLaw Q .inversion),
      Everywhere pole (Generator.inversion.homeo pole) Annulus y)
    (hA' : ∀ᵐ y ∂fullPair (movedLaw (Q : Measure WallSample) .inversion) Q,
      Everywhere (Generator.inversion.homeo pole) pole Annulus y)
    (h1 : Transfer pole (Generator.inversion.homeo pole) (Q : Measure WallSample)
      (movedLaw Q .inversion))
    (h2 : Transfer (Generator.inversion.homeo pole) pole
      (movedLaw (Q : Measure WallSample) .inversion) Q) :
    ∀ᵐ x ∂pairLaw Q .inversion, ∀ (h k : PlaneField) (j : ℤ),
      ChartLift x.1 h → ChartLift x.1 k → ChartAligned h k j →
      RootedSphereHierarchy pole h x.2.1 →
      RootedSphereHierarchy (Generator.inversion.homeo pole) k x.2.2 →
      NearSeparator pole (Generator.inversion.homeo pole) h k x.2.1 x.2.2
        ((j : ℝ) * commonPeriod) ∧
      NearSeparator (Generator.inversion.homeo pole) pole k h x.2.2 x.2.1
        (-((j : ℝ) * commonPeriod)) := by
  have hv := (P1063.Gap1_of Q hg .inversion).2.2.2
  have hdata : ∀ᵐ x ∂pairLaw Q .inversion, ∀ (h k : PlaneField) (j : ℤ),
      ChartLift x.1 h → ChartLift x.1 k → ChartAligned h k j →
      RootedSphereHierarchy pole h x.2.1 →
      RootedSphereHierarchy (Generator.inversion.homeo pole) k x.2.2 →
      Data pole (Generator.inversion.homeo pole) h k x.2.1 x.2.2 ((j : ℝ) * commonPeriod) := by
    filter_upwards [hr, hc, hv] with x hx hy hz h k j hh hk hj hs ht
    obtain ⟨-, -, -, -, e1, e2, -, -⟩ := hx
    obtain ⟨c1, c2⟩ := hy h k j hh hk hj hs ht
    exact ⟨hz.1, hz.2, e1, e2, hs, ht, c1, c2⟩
  have hal : ∀ᵐ y ∂fullPair (Q : Measure WallSample) (movedLaw Q .inversion),
      Al pole (Generator.inversion.homeo pole) y := by
    have hx := hr.and hdata
    rw [pairLaw_map Q hg.field] at hx
    filter_upwards [ae_of_ae_map ((P1063.measurable_chartPart.comp measurable_fst).prodMk
      measurable_snd).aemeasurable hx] with y hy
    obtain ⟨⟨h, k, hh, hk, -, -, hs, ht⟩, hD⟩ := hy
    obtain ⟨j, hj⟩ := chart_aligned_of_lifts hh hk
    exact ⟨h, k, _, hD h k j hh hk hj hs ht, fun m hm => offZero_of rfl hh hj hm⟩
  have hal' := ae_fullPair_swap (movedLaw (Q : Measure WallSample) .inversion) Q
    (hal.mono fun y hy => hy.symm)
  have k1 := h1 (hal.mono fun y hy => hy.other)
  have k2 := ae_fullPair_swap (Q : Measure WallSample) (movedLaw Q .inversion)
    (h2 (hal'.mono fun y hy => hy.other))
  have k3 := ae_fullPair_swap (Q : Measure WallSample) (movedLaw Q .inversion) hA'
  filter_upwards [ae_pairLaw_of Q hg.field .inversion ((k1.and k2).and (hA.and k3)), hdata]
    with x hx hD h k j hh hk hj hs ht
  obtain ⟨J, hJ, ⟨p1, p2⟩, p3, p4⟩ := hx
  have D := hD h k j hh hk hj hs ht
  have hl : IsRealLift J J.rep := Lib.N21_2.reduce_rep commonPeriod_pos J
  obtain ⟨i, o1, o2⟩ := offZero_of hJ hh hj hl
  have o3 : OffZero h J.rep (i - (j : ℝ) * commonPeriod - -((j : ℝ) * commonPeriod)) := by
    rwa [sub_neg_eq_add, sub_add_cancel]
  have e1 := enc_of D (.inl rfl) hl o1 o2 (p1 J.rep)
  have e2 := enc_of D.symm (.inr rfl) hl o2 o3 (p2 J.rep)
  refine ⟨near_of rfl D (ann_of D hl o1 o2 p3) e1 e2,
    near_of (j := -j) (by push_cast; ring) D.symm (ann_of D.symm hl o2 o3 p4) e2 ?_⟩
  rw [neg_neg]; exact e1

end CriticalFK.P1247

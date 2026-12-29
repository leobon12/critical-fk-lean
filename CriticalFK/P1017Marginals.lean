import CriticalFK.P1017Geometry
import CriticalFK.P208Resampling

/-! Marginal geometry and one common lift on the prescribed exterior pair. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
namespace CriticalFK.P1017
open S10 P801

/-- Full Gibbs geometry transfers through determination, without selecting
an enumeration or imposing measurability of the geometry predicate. -/
theorem selected_hierarchy_exists (hb : S10.U6_1b) (hh : S10.U6_1h)
    (hg : UniversalGibbs) (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∃ h : PlaneField,
      IsRealLift J h ∧ SphericalHierarchy h (walls p J) := by
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
  have hs : ∀ᵐ x ∂preliminaryLaw p, ∃ h : PlaneField,
      IsRealLift x.1 h ∧ SphericalHierarchy h (walls p x.1) := by
    filter_upwards [(hg p _ (hb p).1).1, (hh p).1.2.1] with x hx he
    obtain ⟨h, hl, hd⟩ := hx
    exact ⟨h, hl, sphericalHierarchy_sameSystem he hd⟩
  rw [← (hb p).1.2.1]
  exact Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_fst hs

/-- Both parity hierarchies can use the same canonical real lift. -/
theorem selected_hierarchy_rep (hb : S10.U6_1b) (hh : S10.U6_1h)
    (hg : UniversalGibbs) (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, SphericalHierarchy J.rep (walls p J) := by
  filter_upwards [selected_hierarchy_exists hb hh hg p,
    (hh p).1.2.2, P208.selected_liftAtWall_of hb hh p] with J hx hv hl
  obtain ⟨h, hr, hd⟩ := hx
  exact sphericalHierarchy_change_lift hv hr
    (Lib.N21_2.reduce_rep commonPeriod_pos J) hl hd

/-- Arbitrary marginal conull predicates hold on both coordinates of
this exact conditional-product law. -/
theorem exteriorPair_marginals (U : Window) {R : AuxiliaryField → Prop}
    (hR : ∀ᵐ J ∂auxiliaryLaw, R J) :
    ∀ᵐ x ∂exteriorPairLaw U, R x.2.1 ∧ R x.2.2 := by
  let := P206.auxiliary_standardBorel
  let := P208.localAuxiliary_standardBorel U
  have hK : IsExteriorKernel U (exteriorKernel U) :=
    Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  let : IsMarkovKernel (exteriorKernel U) := hK.1
  have hs : ∀ᵐ x ∂(auxiliaryLaw.map (localField U)).compProd (exteriorKernel U),
      R x.2 := by
    rw [← hK.2]
    exact Lib.N22_1.ae_map_pred_source_sigmaFinite
      ((P203.measurable_localField U).prodMk measurable_id) hR
  exact (P206.ae_conditional_product_left (η := exteriorKernel U) hs).and
    (P206.ae_conditional_product_right (κ := exteriorKernel U) hs)

/-- The retained quotient field agrees on both conditional extensions. -/
theorem exteriorPair_localField (U : Window) :
    ∀ᵐ x ∂exteriorPairLaw U, localField U x.2.1 = localField U x.2.2 := by
  let := P208.localAuxiliary_standardBorel U
  have hK : IsExteriorKernel U (exteriorKernel U) :=
    Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  let : IsMarkovKernel (exteriorKernel U) := hK.1
  apply (Measure.ae_compProd_iff
    (measurableSet_eq_fun ((P203.measurable_localField U).comp measurable_snd.fst)
      ((P203.measurable_localField U).comp measurable_snd.snd))).mpr
  filter_upwards [P208.exteriorKernel_fiber U] with j hj
  rw [Kernel.prod_apply]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hj,
    Measure.quasiMeasurePreserving_snd.ae hj] with x hx hy
  exact hx.trans hy.symm

/-- Quotient equality uses one integer period on the whole window, also
when the window is empty or disconnected. -/
theorem aligned_reps {U : Window} {J K : AuxiliaryField}
    (he : localField U J = localField U K) : FieldAlignedOn (onSphere U) J.rep K.rep := by
  have hU : win (pt ⁻¹' onSphere U) = U := by
    apply TopologicalSpace.Opens.ext
    change interior (pt ⁻¹' (pt '' points U)) = points U
    have hinj : Function.Injective pt := OnePoint.coe_injective
    rw [Set.preimage_image_eq _ hinj]
    exact U.isOpen.interior_eq
  unfold FieldAlignedOn
  rw [hU]
  obtain ⟨j, hj⟩ := Lib.N21_2.reduce_eq_iff_window.mp he
  exact ⟨j, hj⟩

/-- The geometric and aligned-lift part of the local certificate is
already supplied by marginal Gibbs geometry and the exact exterior kernel. -/
theorem exteriorPair_geometry (hb : S10.U6_1b) (hh : S10.U6_1h)
    (hg : UniversalGibbs) (U : Window) (p : Bool) :
    ∀ᵐ x ∂exteriorPairLaw U,
      SphericalHierarchy x.2.1.rep (walls p x.2.1) ∧
      SphericalHierarchy x.2.2.rep (walls p x.2.2) ∧
      FieldAlignedOn (onSphere U) x.2.1.rep x.2.2.rep := by
  filter_upwards [exteriorPair_marginals U (selected_hierarchy_rep hb hh hg p),
    exteriorPair_localField U] with x hx he
  exact ⟨hx.1, hx.2, aligned_reps he⟩

/-- Opposite parities obey the exact normalization identity in both
orders, simultaneously for all selected physical walls. -/
theorem selected_normalization (hb : S10.U6_1b) (hh : S10.U6_1h) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ p q : Bool, ∀ W V,
      Occurs (walls p J) W → Occurs (walls q J) V →
        actualLevel (liftAtWall J V) W - V.datum Side.left =
          actualLevel J.rep W - realSideMean J.rep V Side.left := by
  have hl := ae_all_iff.2 (P208.selected_liftAtWall_of hb hh)
  have hv := P208.P6_1_validity_of hh
  filter_upwards [hl, hv] with J hl hv
  intro p q W V hW hV
  exact actualLevel_normalization (Lib.N21_2.reduce_rep commonPeriod_pos J)
    ((hv p).1 W hW).1 ((hv q).1 V hV).1 (hl p W hW) (hl q V hV)

end CriticalFK.P1017

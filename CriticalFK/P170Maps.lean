import CriticalFK.P170Geom
import CriticalFK.P39S08
import SupercriticalConformalCovariance.Reversal.Inverse

/-! P170: the normalized Riemann map, the logarithmic conformal radius, the span and the
next drop of `S08DefsChain` are measurable on ALL loops, simple or not. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical ComplexOrder
namespace CriticalFK.P170
open S08 ST3 SupercriticalConformalCovariance

/-- The component of zero in the complement of the trace. -/
def cell0 (η : Loop) : Set ℂ := IGBlueprint.points (P39.componentWindow η 0)

theorem cell0_eq (η : Loop) : cell0 η = connectedComponentIn (P39.planeTrace η)ᶜ 0 := rfl

/-- The inside is connected exactly when it is the component of zero. -/
def FullCell (η : Loop) : Prop :=
  surroundsZero η ∧ ∀ n, (OnePoint.some (TopologicalSpace.denseSeq ℂ n) : Sph) ∈ loopInterior η → TopologicalSpace.denseSeq ℂ n ∈ cell0 η

theorem measurableSet_surrounds : MeasurableSet {η : Loop | surroundsZero η} :=
  (measurable_id.prodMk measurable_const) measurableSet_inner

theorem measurableSet_fullCell : MeasurableSet {η : Loop | FullCell η} := by
  have e0 : {η : Loop | FullCell η} = {η | surroundsZero η} ∩ ⋂ n, {η : Loop |
      (OnePoint.some (TopologicalSpace.denseSeq ℂ n) : Sph) ∈ loopInterior η →
        TopologicalSpace.denseSeq ℂ n ∈ cell0 η} := by
    ext η
    simp only [FullCell, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [e0]
  refine measurableSet_surrounds.inter ?_
  refine MeasurableSet.iInter fun n => ?_
  have h1 : MeasurableSet {η : Loop | (OnePoint.some (TopologicalSpace.denseSeq ℂ n) : Sph) ∈ loopInterior η} :=
    (measurable_id.prodMk measurable_const) measurableSet_inner
  have h2 : MeasurableSet {η : Loop | TopologicalSpace.denseSeq ℂ n ∈ cell0 η} :=
    (measurable_id.prodMk (measurable_const (a := ((0 : ℂ), TopologicalSpace.denseSeq ℂ n))))
      P39.component_membership_measurable
  have e : {η : Loop | (OnePoint.some (TopologicalSpace.denseSeq ℂ n) : Sph) ∈ loopInterior η → TopologicalSpace.denseSeq ℂ n ∈ cell0 η} =
      {η : Loop | (OnePoint.some (TopologicalSpace.denseSeq ℂ n) : Sph) ∈ loopInterior η}ᶜ ∪ {η | TopologicalSpace.denseSeq ℂ n ∈ cell0 η} := by
    ext η
    exact imp_iff_not_or
  rw [e]
  exact h1.compl.union h2

theorem inner_ne_infty (η : Loop) : (OnePoint.infty : Sph) ∉ loopInterior η := by
  intro h
  by_cases h1 : (OnePoint.infty : Sph) ∈ η.trace
  · exact h (Or.inl h1)
  · exact h (Or.inr (mem_connectedComponentIn h1))

/-- The component of zero lies inside the loop. -/
theorem cell0_subset {η : Loop} (h : surroundsZero η) {z : ℂ} (hz : z ∈ cell0 η) :
    (OnePoint.some z : Sph) ∈ loopInterior η := by
  have h0 : (0 : ℂ) ∈ (P39.planeTrace η)ᶜ := fun h0 => h (Or.inl h0)
  have hsub : (OnePoint.some '' cell0 η : Set Sph) ⊆ η.traceᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ht
    exact connectedComponentIn_subset _ _ hw ht
  have hconn : IsPreconnected (OnePoint.some '' cell0 η : Set Sph) :=
    isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
  rintro (ht | ho)
  · exact hsub ⟨z, hz, rfl⟩ ht
  · refine h (Or.inr ?_)
    have ho : (OnePoint.some z : Sph) ∈ outer η := ho
    have e : outer η = connectedComponentIn η.traceᶜ (OnePoint.some z) := connectedComponentIn_eq ho
    change _ ∈ outer η
    rw [e]
    exact hconn.subset_connectedComponentIn ⟨z, hz, rfl⟩ hsub ⟨0, mem_connectedComponentIn h0, rfl⟩

theorem isOpen_inner (η : Loop) : IsOpen (loopInterior η) := by
  rw [← isClosed_compl_iff, show (loopInterior η)ᶜ = η.trace ∪ outer η from compl_compl _]
  have h1 : IsClosed (outer η ∪ η.trace) := by
    refine isClosed_of_closure_subset ?_
    rw [closure_union, (trace_isClosed η).closure_eq]
    refine union_subset (fun x hx => ?_) subset_union_right
    by_cases hn : x ∈ η.trace
    · exact Or.inr hn
    · left
      have ho : IsOpen (connectedComponentIn η.traceᶜ x) :=
        (trace_isClosed η).isOpen_compl.connectedComponentIn
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hx _ ho (mem_connectedComponentIn hn)
      have e1 := connectedComponentIn_eq hy1
      have e2 : outer η = connectedComponentIn η.traceᶜ y := connectedComponentIn_eq hy2
      rw [e2, ← e1]
      exact mem_connectedComponentIn hn
  rwa [union_comm]

theorem fullCell_iff {η : Loop} (h : surroundsZero η) :
    FullCell η ↔ OnePoint.some '' cell0 η = loopInterior η := by
  constructor
  · intro hF
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact cell0_subset h hz
    · intro x hx
      induction x using OnePoint.rec with
      | infty => exact absurd hx (inner_ne_infty η)
      | coe z =>
        refine ⟨z, ?_, rfl⟩
        have hzt : z ∈ (P39.planeTrace η)ᶜ := fun h1 => hx (Or.inl h1)
        have ho : IsOpen (connectedComponentIn (P39.planeTrace η)ᶜ z ∩
            {w : ℂ | (OnePoint.some w : Sph) ∈ loopInterior η}) :=
          (P39.complementWindow η).isOpen.connectedComponentIn.inter
            ((isOpen_inner η).preimage OnePoint.continuous_coe)
        obtain ⟨n, hn1, hn2⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open ho
          ⟨z, mem_connectedComponentIn hzt, hx⟩
        have h3 := hF.2 n hn2
        rw [cell0_eq] at h3 ⊢
        rw [connectedComponentIn_eq h3, ← connectedComponentIn_eq hn1]
        exact mem_connectedComponentIn hzt
  · intro e
    refine ⟨h, fun n hn => ?_⟩
    rw [← e] at hn
    exact OnePoint.coe_injective.mem_set_image.1 hn

theorem ball_ne_univ {f : ℂ → ℂ} {V : Set ℂ} (hf : IsConformalBijection f (ball 0 1) V) :
    V ≠ univ := by
  rintro rfl
  let U : TopologicalSpace.Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
  have h : IsConformalBijection (Function.invFunOn f U) (⊤ : TopologicalSpace.Opens ℂ) U :=
    Reversal.inverse_conformal (U := U) (V := ⊤) hf
  have h1 : Differentiable ℂ (Function.invFunOn f U) := differentiableOn_univ.1 h.1
  have h2 : Bornology.IsBounded (range (Function.invFunOn f U)) :=
    isBounded_ball.subset (by rintro _ ⟨z, rfl⟩; exact h.2.mapsTo (mem_univ z))
  have h3 := h1.apply_eq_apply_of_bounded h2 0 1
  exact zero_ne_one (h.2.injOn (mem_univ _) (mem_univ _) h3)

/-- The chosen map of a loop is the measurable map of P39 on a measurable set, and zero elsewhere. -/
theorem interiorMap_formula (η : Loop) :
    S08.interiorMap η = if FullCell η then P39.interiorMap η 0 else 0 := by
  have key : ∀ f, RiemannMapAtZero η f → FullCell η ∧ f = P39.interiorMap η 0 := by
    rintro f ⟨hd, hinj, hran, hf0, him, hre⟩
    have he (w : OpenDisk) : openExtension f w = f w := by
      dsimp only [openExtension]
      rw [dite_eq_left w.property]
    have h0 : surroundsZero η := by
      change _ ∈ loopInterior η
      rw [← hran]
      exact ⟨0, ⟨⟨0, by simp⟩, by rw [← he]; exact hf0⟩, rfl⟩
    have hconf : IsConformalBijection (openExtension f) (ball 0 1) (range f) := by
      refine ⟨hd, fun w hw => ⟨⟨w, hw⟩, (he ⟨w, hw⟩).symm⟩, fun x hx y hy h => ?_, ?_⟩
      · have h' : f ⟨x, hx⟩ = f ⟨y, hy⟩ := by
          rw [← he ⟨x, hx⟩, ← he ⟨y, hy⟩]; exact h
        exact congrArg Subtype.val (hinj h')
      · rintro _ ⟨v, rfl⟩
        exact ⟨v, v.property, he v⟩
    have hrc : range f = cell0 η := by
      apply Subset.antisymm
      · have hp : IsPreconnected (range f) := by
          have : PreconnectedSpace OpenDisk :=
            isPreconnected_iff_preconnectedSpace.1 (convex_ball (0 : ℂ) 1).isPreconnected
          exact isPreconnected_range f.continuous
        refine hp.subset_connectedComponentIn (x := (0 : ℂ))
          ⟨⟨0, by simp⟩, by rw [← he]; exact hf0⟩ ?_
        intro z hz ht
        have : (OnePoint.some z : Sph) ∈ loopInterior η := hran ▸ ⟨z, hz, rfl⟩
        exact this (Or.inl ht)
      · intro z hz
        have := cell0_subset h0 hz
        rw [← hran] at this
        exact OnePoint.coe_injective.mem_set_image.1 this
    have hF : FullCell η := (fullCell_iff h0).2 (by rw [← hrc]; exact hran)
    refine ⟨hF, ?_⟩
    rw [hrc] at hconf
    have hD : MoT.S05M2.Disky (P39.complementWindow η) 0 :=
      ⟨fun h1 => h0 (Or.inl h1), InteractingSLE.isSimplyConnected_of_isConformalBijection
        isOpen_ball hconf (InteractingSLE.isSimplyConnected_ball 0 one_pos), ball_ne_univ hconf⟩
    have hu := MoT.S05M2.rmap_unique hD (f := openExtension f)
      ⟨hconf, hf0, Complex.pos_iff.2 ⟨hre, him.symm⟩⟩
    ext w
    exact (he w).symm.trans (hu w.property)
  by_cases hex : ∃ f, RiemannMapAtZero η f
  · have h := key _ hex.choose_spec
    rw [ite_eq_left h.1, S08.interiorMap, dite_eq_left hex]
    exact h.2
  · rw [S08.interiorMap, dite_eq_right hex]
    split_ifs with hF
    · have hD : ¬ MoT.S05M2.Disky (P39.complementWindow η) 0 := by
        intro hD
        apply hex
        obtain ⟨hf, hf0, hfd⟩ := MoT.S05M2.rmap_isNorm hD
        have hr : range (P39.interiorMap η 0) = cell0 η := by
          change _ = IGBlueprint.points (MoT.S05M2.cpt (P39.complementWindow η) 0)
          rw [← hf.2.image_eq]
          ext w
          simp only [mem_range, mem_image, P39.interiorMap]
          exact ⟨fun ⟨x, hx⟩ => ⟨x, x.property, hx⟩, fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, he⟩⟩
        refine ⟨P39.interiorMap η 0, ?_⟩
        unfold RiemannMapAtZero
        rw [P39.openExtension_interiorMap]
        refine ⟨hf.1, ?_, by rw [hr]; exact (fullCell_iff hF.1).1 hF, hf0,
          (Complex.pos_iff.mp hfd).2.symm, (Complex.pos_iff.mp hfd).1⟩
        intro x y h
        exact Subtype.ext (hf.2.injOn x.property y.property h)
      ext w
      change (0 : ℂ) = MoT.S05M2.rmap (P39.complementWindow η) 0 w
      rw [MoT.S05M2.rmap, ite_eq_right hD]
      rfl
    · rfl

theorem measurable_interiorMap : Measurable S08.interiorMap := by
  have e : S08.interiorMap = fun η => if FullCell η then P39.interiorMap η 0 else 0 :=
    funext interiorMap_formula
  have h := P39.interiorMap_measurable.comp (measurable_id.prodMk (measurable_const (a := (0 : ℂ))))
  change Measurable (fun η : Loop => P39.interiorMap η 0) at h
  rw [e]
  exact Measurable.ite measurableSet_fullCell h measurable_const

theorem measurable_conformalRadius : Measurable S08.conformalRadius := by
  have e : S08.conformalRadius = fun η => if FullCell η then P39.conformalRadius η 0 else 0 := by
    funext η
    unfold S08.conformalRadius
    rw [interiorMap_formula]
    split_ifs with h
    · rw [P39.openExtension_interiorMap]; rfl
    · have hf : openExtension (0 : S08.InteriorMap) = 0 := by
        funext z; simp [openExtension]
      simp [hf]
  have h := P39.conformalRadius_measurable.comp (measurable_id.prodMk (measurable_const (a := (0 : ℂ))))
  change Measurable (fun η : Loop => P39.conformalRadius η 0) at h
  rw [e]
  exact Measurable.ite measurableSet_fullCell h measurable_const

theorem measurable_logRadius : Measurable S08.logRadius := measurable_conformalRadius.log

theorem measurable_normalizedMap : Measurable S08.normalizedMap := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro w
  exact measurable_conformalRadius.inv.smul (ContinuousMap.measurable_iff_eval.mp measurable_interiorMap w)

end CriticalFK.P170

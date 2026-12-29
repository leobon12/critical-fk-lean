import CriticalFK.P208MarkedIntensity

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

theorem exists_mem_of_ae_of_measure_ne_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {A : Set X} {R : X → Prop}
    (hA : μ A ≠ 0) (hR : ∀ᵐ x ∂μ, R x) : ∃ x ∈ A, R x := by
  by_contra h
  apply hA
  apply measure_mono_null _ (ae_iff.mp hR)
  intro x hx
  exact fun hr => h ⟨x, hx, hr⟩

/-- A double Campbell assertion applies to every selected physical wall and
every counted directed component. Auxiliary roots need not be atoms. -/
theorem ae_doubleLaw_all_of (hb : S10.U6_1b) (hh : S10.U6_1h) (hl : S10.L6_2)
    (p q : Bool) (B : Window) (hB : CoordinateBall B)
    (R : AuxiliaryField → Wall → Wall → ArcData → Prop)
    (hR : ∀ J W W' V V' a, SameWall W W' → SameWall V V' →
      (R J W V a ↔ R J W' V' a))
    (h : ∀ᵐ x ∂doubleLaw p q B, R x.1 x.outer x.inner x.observed) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W V, Occurs (walls p J) W → Occurs (walls q J) V →
      ∀ a : ArcData, ProperArc B V a.arc → a.level = V.level → R J W V a := by
  let := P12.loop_secondCountable
  let := P206.arc_standardBorel
  let : IsSFiniteKernel (loopIntensity p) := (hb p).2.2.2.1.1
  let : IsSFiniteKernel (markedArcIntensity q B) := (hl.1 q B hB).2.2.2.1.1
  have hc := Measure.ae_ae_of_ae_compProd h
  filter_upwards [hc, loopCodeIntensity_positive hb hh p,
    markedArcCodeIntensity_positive hb hh hl q B hB,
    loopIntensity_matches_of hb hh p,
    markedArcIntensity_matches_of hb hh hl q B hB,
    (hh p).1.2.2, (hh q).1.2.2] with J hJ houter hinner hmatchW hmatchV hvalidW hvalidV
  intro W V hW hV a ha hlevel
  have hA : loopIntensity p J (Wall.loop ⁻¹' {W.loop}) ≠ 0 := by
    have hpos := houter W hW
    rwa [loopCodeIntensity, Kernel.map_apply _ measurable_wallLoop,
      Measure.map_apply measurable_wallLoop (measurableSet_singleton _)] at hpos
  have hD : markedArcIntensity q B J (markedArcCode ⁻¹' {(V.loop, a)}) ≠ 0 := by
    have hpos := hinner V hV a ha hlevel
    rwa [markedArcCodeIntensity, Kernel.map_apply _ measurable_markedArcCode,
      Measure.map_apply measurable_markedArcCode (measurableSet_singleton _)] at hpos
  have hprod : ((loopIntensity p J).prod (markedArcIntensity q B J))
      ((Wall.loop ⁻¹' {W.loop}) ×ˢ (markedArcCode ⁻¹' {(V.loop, a)})) ≠ 0 := by
    rw [Measure.prod_prod]
    exact mul_ne_zero hA hD
  have hgood : ∀ᵐ y ∂(loopIntensity p J).prod (markedArcIntensity q B J),
      R J y.1 y.2.1 y.2.2 ∧
      (∃ W', Occurs (walls p J) W' ∧ SameWall y.1 W') ∧
      (∃ V', Occurs (walls q J) V' ∧ SameWall y.2.1 V') := by
    rw [Kernel.prod_apply] at hJ
    filter_upwards [hJ, Measure.quasiMeasurePreserving_fst.ae hmatchW,
      Measure.quasiMeasurePreserving_snd.ae hmatchV] with y hy hWy hVy
    obtain ⟨V', hV', hsame, _, _⟩ := hVy
    exact ⟨hy, hWy, V', hV', hsame⟩
  obtain ⟨⟨W₀, V₀, a₀⟩, hmem, hr, ⟨W', hW', hsW⟩, ⟨V', hV', hsV⟩⟩ :=
    exists_mem_of_ae_of_measure_ne_zero hprod hgood
  have hloopW : W₀.loop = W.loop := hmem.1
  have hcodeV : (V₀.loop, a₀) = (V.loop, a) := hmem.2
  have hloopV : V₀.loop = V.loop := congrArg Prod.fst hcodeV
  have harc : a₀ = a := congrArg Prod.snd hcodeV
  subst a₀
  have hsW' := sameSystem_consistent hvalidW (sameSystem_refl _) hW' hW
    (hsW.1.symm.trans hloopW)
  have hsV' := sameSystem_consistent hvalidV (sameSystem_refl _) hV' hV
    (hsV.1.symm.trans hloopV)
  exact (hR J W₀ W V₀ V a (sameWall_trans hsW hsW') (sameWall_trans hsV hsV')).mp hr

end CriticalFK.P208

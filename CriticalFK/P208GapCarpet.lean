import CriticalFK.P208SideGap
import CriticalFK.P208MarkedCarpet
import CriticalFK.P208AvoidedDomain

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10 P202 P209

/-- Collar versions of a marked count are the disjoint-domain versions
needed for Gaussian count rigidity and compact-noise disintegration. -/
theorem marked_collar_local_versions {H U : Window} (hHU : H ≤ U)
    (μ : Measure (Fld U)) (K : Kernel (Fld U) (Wall × ℝ))
    (hc : ∀ F : Finset (ℕ × ℕ), ∃ L : Kernel (Fld (H ⊓ oc F)) (Wall × ℝ),
      IsSFiniteKernel L ∧ ∀ᵐ T ∂μ,
        (K.restrict (measurable_fst (measurableSet_inside (oc F)))) T =
          L (restrictField (H ⊓ oc F) T)) :
    ∀ F : Finset (ℕ × ℕ), ∃ C : Window, C ≤ U ∧
      Disjoint (points C) (points (fb F)) ∧
      ∃ L : Kernel (Fld C) (Wall × ℝ), IsSFiniteKernel L ∧ ∀ᵐ T ∂μ,
        (K.restrict (measurable_fst (measurableSet_inside (oc F)))) T =
          L (restrictField C T) := by
  intro F
  obtain ⟨L, hL, he⟩ := hc F
  exact ⟨H ⊓ oc F, inf_le_left.trans hHU,
    (fb_oc F).symm.mono inf_le_right subset_closure, L, hL, he⟩

/-- Revealing a parent's child carpet preserves the marked loop count
in the original Gaussian field fibre. The retained real mark is the
relative lift measured in the original counted experiment. -/
theorem side_gap_carpet_count_constant (hb : S10.U6_1b) (hl : S10.L6_2)
    (p q : Bool) {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' E) < ⊤) [IsFiniteMeasure (jl p E)]
    (H : Window) {B : Set Wall} (hB : MeasurableSet B)
    (hin : ∀ W ∈ B, W.loop.trace ⊆ onSphere H)
    [IsFiniteMeasure (auxiliaryLaw.compProd ((loopIntensity q).restrict hB))] :
    ∃ K : Kernel (LocalAuxiliaryField H) Wall,
      (∀ᵐ J ∂auxiliaryLaw, (loopIntensity q).restrict hB J = K (localField H J)) ∧
      ∀ᵐ W ∂(jl p E).fst, ∀ (s : Side) (hHU : H ≤ sideWindow W s),
        ∃ G : Fld (sideWindow W s) × Wall → ℝ, ∃ hG : Measurable G,
          (∀ᵐ x ∂(lk p E W).compProd (realLiftCount q hB),
            G (restrictField (sideWindow W s) x.1, x.2) = realWallGap x.1 x.2) ∧
          ∀ (a b : ℝ) (P : Measure (Fld (sideWindow W s) × Layer))
            [IsProbabilityMeasure P],
            TwoValuedCoupling (sideWindow W s) (W.datum s) a b P →
            ∀ᵐ A ∂P.map Prod.snd, ∃ ν : Measure (Wall × ℝ), IsFiniteMeasure ν ∧
              ∀ᵐ T ∂fibre (sideWindow W s) P A,
                ((markCount (finitePart (realLocalCount hHU K)) hG).restrict
                  (measurableSet_markedCarpetEvent (sideWindow W s) A)) T = ν := by
  obtain ⟨K, hK, hc⟩ := side_gap_count_collars hb hl p q hE hfin H hB hin
  refine ⟨K, hK, ?_⟩
  filter_upwards [hc, ae_fst_valid hb p E] with W hW hv
  intro s hHU
  obtain ⟨G, hG, hg, hloc⟩ := hW s hHU
  refine ⟨G, hG, hg, ?_⟩
  intro a b P _ hP
  apply fibre_marked_carpet_count_constant (sideWindow_adm hv s)
    (sideWindow_nonempty hv s) hP (markCount (finitePart (realLocalCount hHU K)) hG)
  · exact ae_of_all _ fun T => measure_lt_top _ _
  · intro F
    obtain ⟨C, hCU, hCF, L, _, he⟩ := marked_collar_local_versions hHU _ _ hloc F
    refine ⟨C, hCU, hCF, L, ?_⟩
    rwa [hP.2.1]

/-- The same marked count has the uncut-disk avoidance law. Its original
Gaussian marginal is deliberately checked before restricting to avoidance. -/
theorem side_gap_counted_avoidance (hb : S10.U6_1b) (hl : S10.L6_2)
    (p q : Bool) {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' E) < ⊤) [IsFiniteMeasure (jl p E)]
    (H V : Window) (hV : IsCompact (closure (points V)))
    (hHV : closure (points H) ⊆ points V)
    {B : Set Wall} (hB : MeasurableSet B)
    (hin : ∀ W ∈ B, W.loop.trace ⊆ onSphere H)
    [IsFiniteMeasure (auxiliaryLaw.compProd ((loopIntensity q).restrict hB))] :
    ∃ K : Kernel (LocalAuxiliaryField H) Wall,
      (∀ᵐ J ∂auxiliaryLaw, (loopIntensity q).restrict hB J = K (localField H J)) ∧
      ∀ᵐ W ∂(jl p E).fst, ∀ (s : Side) (hHU : H ≤ sideWindow W s),
        closure (points V) ⊆ points (sideWindow W s) →
        ∃ G : Fld (sideWindow W s) × Wall → ℝ, ∃ hG : Measurable G,
          (∀ᵐ x ∂(lk p E W).compProd (realLiftCount q hB),
            G (restrictField (sideWindow W s) x.1, x.2) = realWallGap x.1 x.2) ∧
          ∀ (a b : ℝ) (P : Measure (Fld (sideWindow W s) × Layer))
            [IsProbabilityMeasure P],
            TwoValuedCoupling (sideWindow W s) (W.datum s) a b P →
            letI := P223.layer_standardBorel
            let M := layerCountJoint P (markCount (finitePart (realLocalCount hHU K)) hG)
            ∃ hM : IsFiniteMeasure M, letI := hM
            ∀ᵐ Z ∂M.fst, ∀ D : Window, ZBAdmissible D → D ≤ sideWindow W s →
              (points D).Nonempty →
              (∀ F, kb F ⊆ points D → Z.1.loop.trace ⊆ onSphere (oc F)) →
              ∀ (κ : Measure (Fld D)), IsProbabilityMeasure κ →
              ∀ m : ℂ → ℝ, LocallyIntegrableOn m (points D) →
              InnerProductSpace.HarmonicOnNhd m (points D) → P201.Chars κ m D →
              ((M.condKernel Z).map (fun x => restrictField D x.2) ≪ κ) →
              let μ := (M.condKernel Z).map (fun x => (restrictField D x.2, x.1))
              let ν := μ.restrict (Prod.snd ⁻¹' {A | D ≤ P201.off (sideWindow W s) A})
              ν = κ.prod ν.snd := by
  let := P223.layer_standardBorel
  let : IsSFiniteKernel (loopIntensity q) := (hb q).2.2.2.1.1
  obtain ⟨K, hK, hc⟩ := side_gap_count_collars hb hl p q hE hfin H hB hin
  refine ⟨K, hK, ?_⟩
  filter_upwards [hc, ae_fst_valid hb p E] with W hW hv
  intro s hHU hVU
  obtain ⟨G, hG, hg, hloc⟩ := hW s hHU
  refine ⟨G, hG, hg, ?_⟩
  intro a b P _ hP
  have hU := sideWindow_adm hv s
  have : IsFiniteMeasure ((P.map Prod.fst).compProd
      (finitePart (realLocalCount hHU K))) := by
    rw [hP.2.1]
    exact interior_count_finite hU hV hVU hHV hHU
      ((loopIntensity q).restrict hB) K hK (W.datum s)
  have := markCount_finite_expected (P.map Prod.fst)
    (finitePart (realLocalCount hHU K)) hG
  have hM := layerCountJoint_finite_expected P
    (markCount (finitePart (realLocalCount hHU K)) hG)
  refine ⟨hM, ?_⟩
  apply counted_avoided_domain_product hU hP
    (markCount (finitePart (realLocalCount hHU K)) hG)
    (fun F => {Z : Wall × ℝ | Z.1.loop.trace ⊆ onSphere (oc F)})
    (fun F => measurable_fst (measurableSet_inside (oc F)))
  rw [hP.2.1]
  exact marked_collar_local_versions hHU _ _ hloc

end CriticalFK.P208

import CriticalFK.P46ChartPatches
import CriticalFK.P46SeparatedComparison
import CriticalFK.P46TranslatedSamples

/-! Joint absolute continuity gives metric domination on each separated chart patch. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open P02 S01 ST2

def TranslatedDomination {k : ℕ} (M : MetricRule) (a b : Fin 3 → Fin k)
    (U V : Window) (xp : (ShapeSample × ℝ) × (Fin k → ℂ)) : Prop :=
  ∀ x y : V, ∀ hx : planeMap (finiteTransition a b xp.2) x ∈ points U,
    ∀ hy : planeMap (finiteTransition a b xp.2) y ∈ points U,
    M U (restrictField U (localField 2 (translatedMarkedField a xp)))
      (⟨planeMap (finiteTransition a b xp.2) x, hx⟩,
       ⟨planeMap (finiteTransition a b xp.2) y, hy⟩) ≤
    M V (restrictField V (localField 2 (translatedMarkedField b xp))) (x, y)

theorem translated_round_rep (h6 : S01.P2_6)
    {q : ℝ → ℝ} (hq : SmoothTranslationDensity q) (k : ℕ) :
    ∀ᵐ xp ∂translatedFiniteLaw q k,
      RoundCylinderRep 2 (criticalCylinderField xp.1.1) (criticalCylinderState xp.1.1).1 := by
  have hr : ∀ᵐ xp ∂rawSampleLaw k,
      RoundCylinderRep 2 (criticalCylinderField xp.1) (criticalCylinderState xp.1).1 := by
    have h : ∀ᵐ ω ∂(rawSampleLaw k).map Prod.fst,
        RoundCylinderRep 2 (criticalCylinderField ω) (criticalCylinderState ω).1 := by
      rw [rawSampleLaw_fst]
      exact P54.critical_round_rep
    exact ae_of_ae_map measurable_fst.aemeasurable h
  exact translatedFiniteLaw_ae_raw h6 hq k
    (E := fun xp => RoundCylinderRep 2 (criticalCylinderField xp.1)
      (criticalCylinderState xp.1).1) hr

theorem translated_chg {k : ℕ} (t : Fin 3 → Fin k)
    (xp : (ShapeSample × ℝ) × (Fin k → ℂ))
    (hr : RoundCylinderRep 2 (criticalCylinderField xp.1.1) (criticalCylinderState xp.1.1).1)
    {U W : Window} (hW : W ≤ deletedPlane)
    (hm : MapsTo (finiteChart t xp.2 ∘ pt) (points U) (pt '' points W)) :
    restrictField U (localField 2 (translatedMarkedField t xp)) =
      MoT.chg 2 U (planeMap (finiteChart t xp.2))
        (restrictField W (chargedCylinder 2 (translatedCriticalField xp.1))) := by
  have hc := planeMap_conf _ (normalizingMap_mobius _) hm
  have he (z : ℂ) (hz : z ∈ points U) :
      finiteChart t xp.2 (pt z) = pt (planeMap (finiteChart t xp.2) z) := by
    obtain ⟨w, _, hw⟩ := hm hz
    apply (planeMap_pt _ ?_).symm
    change pt w = finiteChart t xp.2 (pt z) at hw
    rw [← hw]
    exact OnePoint.coe_ne_infty _
  change restrictField U (localField 2 (recoordinate 2 _ (finiteChart t xp.2))) = _
  have hc' : MoT.Conf (planeMap (finiteChart t xp.2)) U W := hc
  rw [recoordinate_chg _ (finiteChart t xp.2) (normalizingMap_mobius _) hc' he]
  congr 1
  rw [← restrictField_restrict hW le_top, translatedRound_charged hr]
  rfl

theorem patch_chart_domination (h6 : S01.P2_6) (h28 : S01.L2_8)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (M : MetricRule)
    (hM : LocalMetricSystem ξ D M) (hcov : FixedConformalCovariance M)
    (q : ℝ → ℝ) (hq : SmoothTranslationDensity q)
    {k : ℕ} (hk : 1 ≤ k) (a b : Fin 3 → Fin k)
    (A B : Fin k → Window) (U V W : Window)
    (hne : (Set.pi univ (fun i => closure (points (A i)))).Nonempty)
    (hsep : SeparatedPatches (fun i => closure (points (A i))) B (fun _ : Fin 1 => W))
    (hm : ∀ p, (∀ i, p i ∈ closure (points (A i))) →
      MapsTo (finiteChart a p ∘ pt) (points U) (pt '' points W) ∧
      MapsTo (finiteChart b p ∘ pt) (points V) (pt '' points W) ∧
      MapsTo (finiteTransition a b p ∘ pt) (points V) (pt '' points U)) :
    ∀ᵐ xp ∂translatedFiniteLaw q k,
      (∀ i, xp.2 i ∈ points (A i)) → TranslatedDomination M a b U V xp := by
  by_cases hV : (points V).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hp₀' : ∀ i, p₀ i ∈ closure (points (A i)) := fun i => hp₀ i (mem_univ i)
    have hWn : (points W).Nonempty := by
      obtain ⟨z, hz⟩ := hV
      obtain ⟨w, hw, _⟩ := (hm p₀ hp₀').2.1 hz
      exact ⟨w, hw⟩
    obtain ⟨ρ, hρ⟩ := P40.exists_pin W hWn
    let S : Set (Fin k → ℂ) := pi univ (fun i => closure (points (A i)))
    have hS : MeasurableSet S := MeasurableSet.pi (to_countable univ)
      (fun i _ => isClosed_closure.measurableSet)
    have hc (p : Fin k → ℂ) (hp : p ∈ S) := hm p (fun i => hp i (mem_univ i))
    have H := separated_chart_domination_on h28 ξ D M hM hcov q hq k hk
      (fun i => closure (points (A i))) B U V W ρ hsep hρ S hS ⟨p₀, hp₀⟩
      (fun p hp i _ => hp i)
      (fun p => planeMap (finiteChart a p)) (fun p => planeMap (finiteChart b p))
      (fun p => planeMap (finiteTransition a b p))
      (fun p hp => planeMap_conf _ (normalizingMap_mobius _) (hc p hp).1)
      (fun p hp => planeMap_conf _ (normalizingMap_mobius _) (hc p hp).2.1)
      (fun p hp => planeMap_conf _ (finiteTransition_mobius a b p) (hc p hp).2.2)
      (fun p hp z hz => planeTransition_relation a b p (by
        obtain ⟨w, _, hw⟩ := (hc p hp).2.2 hz
        change pt w = finiteTransition a b p (pt z) at hw
        rw [← hw]; exact OnePoint.coe_ne_infty _))
      (fun z _ => measurable_planeChart a z) (fun z _ => measurable_planeChart b z)
      (fun z _ => measurable_planeTransition a b z)
    filter_upwards [H, translated_round_rep h6 hq k] with xp hxp hr hp x y hx hy
    have hp' : ∀ i, xp.2 i ∈ closure (points (A i)) := fun i => subset_closure (hp i)
    have hW : W ≤ deletedPlane := subset_closure.trans (hsep.2.2.1 0).2
    rw [translated_chg a xp hr hW (hm xp.2 hp').1,
      translated_chg b xp hr hW (hm xp.2 hp').2.1]
    exact hxp hp' x y
  · exact ae_of_all _ fun _ _ x => (hV ⟨x, x.2⟩).elim

end CriticalFK.P46

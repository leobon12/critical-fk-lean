import CriticalFK.P262Homotopy
import CriticalFK.P260Address
import CriticalFK.F06Sequential

/-! P262: the sequential and the uniform lifting property agree (page 81), and the promotion of
nearby homeomorphisms to positive placements (page 81). Both without hypotheses. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P262
open CriticalFK.S09

/-- (5.3) and (5.2) are equivalent on a compact target. -/
theorem LiftEquivalence_of : CriticalFK.S09.LiftEquivalence := by
  intro X _ Y _ _ G
  exact (F06.uniform_lifts_iff_sequential G).symm

variable {x : ℕ → FiniteSample} {p : ComparisonPresentation x}

/-- Homeomorphisms near the comparison maps follow the limiting quotient; the fallback value
of `comparisonMaps` (a constant) is excluded because homeomorphisms are onto. -/
theorem near_quotient {H : ∀ n, Source (x n) ≃ₜ ST3.Sphere}
    (hH : F06.UniformlyNear (fun n a => H n a) (comparisonMaps p)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ u, dist (H n (p.source n u)) (p.quotient u) < ε := by
  intro ε hε
  by_cases hex : ∃ G : ∀ n, Source (x n) → ST3.Sphere, (∀ n, Continuous (G n)) ∧
      F06.UniformlyNear (fun n u => G n (p.source n u)) (fun _ u => p.quotient u)
  · have hG : F06.UniformlyNear (fun n u => comparisonMaps p n (p.source n u))
        (fun _ u => p.quotient u) := by
      rw [comparisonMaps, dite_eq_left hex]
      exact hex.choose_spec.2
    obtain ⟨N, hN⟩ := hH (ε / 2) (by positivity)
    obtain ⟨M, hM⟩ := hG (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop M] with n h1 h2 u
    have h3 := hN n h1 (p.source n u)
    have h4 := hM n h2 u
    have h5 := dist_triangle (H n (p.source n u)) (comparisonMaps p n (p.source n u)) (p.quotient u)
    linarith
  · exfalso
    have hne : (((0 : ℂ) : ST3.Sphere)) ≠ OnePoint.infty := OnePoint.coe_ne_infty 0
    obtain ⟨N, hN⟩ := hH _ (dist_pos.2 hne)
    have h1 := hN N le_rfl ((H N).symm ((0 : ℂ) : ST3.Sphere))
    simp [comparisonMaps, hex] at h1

/-- Every family which follows the quotient has the whole spatial comparison. -/
theorem spatial_of_near (hp : PresentationInput p) {F : ∀ n, Source (x n) → ST3.Sphere}
    (hF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u, dist (F n (p.source n u)) (p.quotient u) < ε) :
    SpatialComparison p.data F := by
  obtain ⟨-, hmesh⟩ := P260.U5_16a_of x p hp
  obtain ⟨-, -, -, hs, -, hass, -, -, -, -, -, hcell, hobs⟩ := hp
  refine ⟨fun ε hε => ?_, fun a ε hε => ?_, fun j ε hε => ?_⟩
  · filter_upwards [hF (ε / 3) (by positivity), hmesh (ε / 3) (by positivity)] with n h1 h2 f a b ha hb
    obtain ⟨u, rfl⟩ := hs n a
    obtain ⟨v, rfl⟩ := hs n b
    have h3 := h2 f _ _ ha hb (p.quotient u) (by rw [hass]; exact ⟨u, rfl, rfl⟩)
      (p.quotient v) (by rw [hass]; exact ⟨v, rfl, rfl⟩)
    have h4 := dist_triangle4_right (F n (p.source n u)) (F n (p.source n v))
      (p.quotient u) (p.quotient v)
    linarith [h1 u, h1 v]
  · filter_upwards [hF (ε / 2) (by positivity), hcell a (ε / 2) (by positivity)] with n h1 h2 y hy
    obtain ⟨u, rfl⟩ := hs n y
    obtain ⟨z, hz, hd⟩ := h2 u hy
    refine ⟨z, hz, ?_⟩
    have := dist_triangle (F n (p.source n u)) (p.quotient u) z
    linarith [h1 u]
  · filter_upwards [hF (ε / 2) (by positivity), hobs j (ε / 2) (by positivity)] with n h1 h2 t
    obtain ⟨u, hu⟩ := hs n (p.data.observation n j t)
    rw [← hu]
    have := dist_triangle (F n (p.source n u)) (p.quotient u) (p.data.limitObservation j t)
    linarith [h1 u, h2 t u hu]

/-- A placement which is close enough to the quotient is positive. -/
theorem positive_of_near (hp : PresentationInput p) :
    ∃ δ > 0, ∀ n, ∀ H : Source (x n) ≃ₜ ST3.Sphere,
      (∀ u, dist (H (p.source n u)) (p.quotient u) < δ) → PositivePlacement (x n) H := by
  obtain ⟨-, -, hq, -, hdeg, -⟩ := hp
  obtain ⟨δ, hδ, hom⟩ := homotopic_of_near
  refine ⟨δ, hδ, fun n H hH => ?_⟩
  obtain ⟨e, ⟨f, hf, hfe⟩, hs⟩ := hdeg n
  refine ⟨f, hf, hfe.trans ?_⟩
  let H' : C(Source (x n), ST3.Sphere) := ⟨H, H.continuous⟩
  let e' : C(Source (x n), ST3.Sphere) := ⟨e, e.continuous⟩
  let i : C(ST3.Sphere, Source (x n)) := ⟨e.symm, e.symm.continuous⟩
  have h1 : ContinuousMap.Homotopic (H'.comp (p.source n)) p.quotient := hom _ _ _ hH
  have h2 : ContinuousMap.Homotopic (H'.comp (p.source n)) (H'.comp i) :=
    (ContinuousMap.Homotopic.refl H').comp hs
  have h3 : ContinuousMap.Homotopic (ContinuousMap.id ST3.Sphere) (H'.comp i) :=
    hq.trans (h1.symm.trans h2)
  have h4 := h3.comp (ContinuousMap.Homotopic.refl e')
  have h5 : (H'.comp i).comp e' = H' :=
    ContinuousMap.ext fun a => congrArg H (e.symm_apply_apply a)
  rwa [h5, ContinuousMap.id_comp] at h4

/-- Finitely many placements are replaced by the positive ones of the presentation; all later
ones are positive already, since they are close to a map of the class of the identity. -/
theorem PlacementPromotion_of : CriticalFK.S09.PlacementPromotion := by
  intro x p hp H hH
  have hnear := near_quotient hH
  obtain ⟨δ, hδ, hpos⟩ := positive_of_near hp
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hnear δ hδ)
  choose e he using fun n => hp.2.2.2.2.1 n
  let K : ∀ n, Source (x n) ≃ₜ ST3.Sphere := fun n => if N ≤ n then H n else e n
  have hK : ∀ n, N ≤ n → K n = H n := fun n hn => ite_eq_left hn
  have hKs : SpatialComparison p.data (fun n a => K n a) := by
    refine spatial_of_near hp fun ε hε => ?_
    filter_upwards [hnear ε hε, eventually_ge_atTop N] with n h1 h2 u
    rw [hK n h2]
    exact h1 u
  refine ⟨K, fun n => ?_, fun ε hε => ?_, fun ε hε => ?_, hKs⟩
  · by_cases hn : N ≤ n
    · rw [hK n hn]
      exact hpos n (H n) (hN n hn)
    · rw [show K n = e n from ite_eq_right hn]
      exact (he n).1
  · obtain ⟨M, hM⟩ := hH ε hε
    refine ⟨max N M, fun n hn a => ?_⟩
    change dist (K n a) _ < ε
    rw [hK n (le_of_max_le_left hn)]
    exact hM n (le_of_max_le_right hn) a
  · filter_upwards [hKs.1 ε hε] with n hn t a b
    obtain ⟨f, hf⟩ := hp.2.2.2.2.2.2.2.1 n t
    exact hn f _ _ (hf ⟨a, rfl⟩) (hf ⟨b, rfl⟩)

end CriticalFK.P262

import CriticalFK.P02Definitions
import SupercriticalConformalCovariance.Root.AllXi
import SupercriticalConformalCovariance.Rotation.Affine

noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

/-- The reference-law part of P2.14, directly from the all-ξ library theorem.
The existential extension and the uniqueness over EVERY realization are retained. -/
theorem reference_conformal_covariance
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (U V : Window) (hU : IsConnected (U : Set ℂ)) (hV : IsConnected (V : Set ℂ))
    (hGU : SupercriticalConformalCovariance.IsGreenian U)
    (hGV : SupercriticalConformalCovariance.IsGreenian V)
    (φ : ℂ → ℂ) (hφ : SupercriticalConformalCovariance.IsConformalBijection φ U V)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld V) (h₀ : Ω → LQGMetric.DistC) (f : Ω → C(V, ℝ))
    (hR : SupercriticalConformalCovariance.IsDomainRealization V P h h₀ f) :
    (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
      (g₀ : Ω' → LQGMetric.DistC) (k : Ω' → C(U, ℝ)), MeasurePreserving π P' P ∧
        SupercriticalConformalCovariance.IsDomainRealization U P'
          (fun ω' => SupercriticalConformalCovariance.confPullbackField 2 hφ (h (π ω'))) g₀ k) ∧
    ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') (π : Ω' → Ω),
      MeasurePreserving π P' P → ∀ (g₀ : Ω' → LQGMetric.DistC) (k : Ω' → C(U, ℝ)),
        SupercriticalConformalCovariance.IsDomainRealization U P'
          (fun ω' => SupercriticalConformalCovariance.confPullbackField 2 hφ (h (π ω'))) g₀ k →
        ∀ᵐ ω' ∂P', ∀ u v : U,
          SupercriticalConformalCovariance.domainMetric (ξ : ℝ) D V (h₀ (π ω')) (f (π ω'))
            (⟨φ u, hφ.2.mapsTo u.2⟩, ⟨φ v, hφ.2.mapsTo v.2⟩) =
          SupercriticalConformalCovariance.domainMetric (ξ : ℝ) D U (g₀ ω') (k ω') (u, v) := by
  exact SupercriticalConformalCovariance.Root.conformal_covariance_all_xi
    ξ 2 hD.1 D hD.2 U V hU hV hGU hGV φ hφ P h h₀ f hR


/-- U2.6: each fixed similarity, including its rotation, at charge two. -/
theorem reference_similarity (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : LQGMetric.IsGFFPlusCont h P)
    (a : ℂ) (ha : a ≠ 0) (b : ℂ) :
    ∀ᵐ ω ∂P, ∀ x y : ℂ,
      (D (h ω)).1 (a * x + b, a * y + b) =
        (D (LQGMetric.addConst
          (GaussianLQG.rotDist (a / (‖a‖ : ℂ)) (LQGMetric.affineComp ‖a‖ b (h ω)))
          (2 * Real.log ‖a‖))).1 (x, y) := by
  exact SupercriticalConformalCovariance.Rotation.ae_complex_affine_covariance
    ξ 2 hD.1 D hD.2 P h hh a ha b

end CriticalFK.P02

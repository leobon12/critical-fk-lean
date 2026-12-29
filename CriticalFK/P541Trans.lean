import CriticalFK.P541Mobius
import CriticalFK.P46CoordinateGroup
import CriticalFK.P46PlanarCharts
import CriticalFK.P541Defs

/-! P541: a Möbius change of the target does not change the readings of a chart, also when the picture passes
through the point at infinity (the curves omit the picture of the source point at infinity). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P541
open CriticalFK.S15 CriticalFK.P30

/-- A Möbius map which sends infinity to a given point. -/
theorem exists_mobius_pole (p : ST2.Sphere) : ∃ N : ST2.Sphere ≃ₜ ST2.Sphere, ST2.IsMobius N ∧ N pole = p := by
  induction p using OnePoint.rec with
  | infty =>
    obtain ⟨N, hN⟩ := P10.exists_frac 1 0 0 1 (by norm_num)
    exact ⟨N, ⟨1, 0, 0, 1, by norm_num, hN⟩, by rw [hN, P10.frac_pole]; simp; rfl⟩
  | coe z =>
    obtain ⟨N, hN⟩ := P10.exists_frac z 1 1 0 (by norm_num)
    exact ⟨N, ⟨z, 1, 1, 0, by norm_num, hN⟩, by rw [hN, P10.frac_pole]; simp; rfl⟩

/-- **The readings do not see a Möbius map of the target.** -/
theorem imageEL_trans (f : ST2.Sphere ≃ₜ ST2.Sphere) {μ : ST2.Sphere ≃ₜ ST2.Sphere} (hμ : ST2.IsMobius μ)
    (U E F : Set ℂ) :
    S16.imageEL (f.trans μ) (crossingFamily (X := ST2.Sphere) (pt '' U) (pt '' E) (pt '' F)) =
      S16.imageEL f (crossingFamily (X := ST2.Sphere) (pt '' U) (pt '' E) (pt '' F)) := by
  obtain ⟨N, hN, hNp⟩ := exists_mobius_pole (f pole)
  -- the curves of the plane read in the chart N
  have hne : ∀ z : ℂ, N.symm (f (pt z)) ≠ pole := fun z e => by
    rw [Homeomorph.symm_apply_eq, hNp] at e
    exact OnePoint.coe_ne_infty z (f.injective e)
  let k : C(ℂ, ℂ) := ⟨fun z => val (N.symm (f (pt z))), continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (g := val) (f := fun z : ℂ => N.symm (f (pt z))) (continuousAt_val (hne z))
      (N.symm.continuous.comp (f.continuous.comp isOpenEmbedding_pt.continuous)).continuousAt⟩
  have hk : ∀ z : ℂ, N (pt (k z)) = f (pt z) := fun z => by
    have : (pt (k z) : ST2.Sphere) = N.symm (f (pt z)) := pt_val (hne z)
    rw [this, Homeomorph.apply_symm_apply]
  have key : ∀ (g M : ST2.Sphere ≃ₜ ST2.Sphere), ST2.IsMobius M → (∀ z : ℂ, M (pt (k z)) = g (pt z)) →
      S16.imageEL g (crossingFamily (X := ST2.Sphere) (pt '' U) (pt '' E) (pt '' F)) =
        extremalLength volume ((fun γ : Curve ℂ => k.comp γ) '' crossingFamily U E F) := by
    intro g M hM hg
    rw [← EL_mobius hM, crossing_lift, S16.imageEL, S16.mappedFamily, image_image, image_image]
    refine (P703.EL_metric _ _).trans (congrArg _ (image_congr fun γ _ => ContinuousMap.ext fun t => ?_))
    exact (hg _).symm
  rw [key f N hN hk, key (f.trans μ) (N.trans μ) (P46.isMobius_trans μ N hμ hN) fun z => congrArg μ (hk z)]

/-- The budgets on the plane are kept. -/
theorem PlaneBudgets.rings_trans {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} (h : PlaneBudgets f)
    {μ : ST2.Sphere ≃ₜ ST2.Sphere} (hμ : ST2.IsMobius μ) (K : Set ℂ) (hK : IsCompact K) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ x r, 0 < r → Metric.closedBall x (2 * r) ⊆ K →
      ∀ᶠ n in atTop, c ≤ S16.imageEL ((f n).trans μ) (S16.planarRing x r (2 * r)) := by
  obtain ⟨c, hc, h1⟩ := h.2 K hK
  refine ⟨c, hc, fun x r hr hx => (h1 x r hr hx).mono fun n hn => hn.trans_eq ?_⟩
  exact (imageEL_trans (f n) hμ _ _ _).symm

end CriticalFK.P541

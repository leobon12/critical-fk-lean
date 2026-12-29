import QLE.StatementCheckC1

/-!
# Finite exceptional sets are removable

These facts apply after a cone coordinate has turned a vertex into an isolated
point of a complex chart. They do not construct the cone coordinate or a global
uniformization.
-/

noncomputable section
open Set
open IGBlueprint (Sph pt pole)

namespace CriticalFK.F01

/-- Finite singularities are removable for continuous complex-valued maps;
injectivity is unnecessary for this analytic conclusion. -/
theorem holomorphic_across_finite_of_continuous {U K : Set ℂ} (hK : K.Finite)
    {f : ℂ → ℂ} (hU : IsOpen U) (hc : ContinuousOn f U)
    (hd : DifferentiableOn ℂ f (U \ K)) : DifferentiableOn ℂ f U := by
  induction K, hK using Set.Finite.induction_on generalizing U with
  | empty => simpa using hd
  | @insert p K hp hK ih =>
      have hrest : DifferentiableOn ℂ f ((U \ {p}) \ K) := by
        apply hd.mono
        intro z hz
        exact ⟨hz.1.1, by simpa only [Set.mem_insert_iff, not_or] using ⟨hz.1.2, hz.2⟩⟩
      have hpunct := ih (hU.sdiff isClosed_singleton) (hc.mono sdiff_subset) hrest
      by_cases hpU : p ∈ U
      · exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
          (hU.mem_nhds hpU)).mp ⟨hpunct, hc.continuousAt (hU.mem_nhds hpU)⟩
      · simpa [Set.sdiff_singleton_eq_self hpU] using hpunct

theorem finite_locally_removable (Ω : Set ℂ) {K : Set ℂ} (hK : K.Finite) :
    MoT.Anc.LocRem Ω K := by
  induction K, hK using Set.Finite.induction_on with
  | empty => exact MoT.Anc.LocRem.empty Ω
  | @insert p K hp hK ih =>
      rw [Set.insert_eq]
      exact (MoT.Anc.LocRem.point Ω p).union ih hK.isClosed

theorem finite_conformally_removable {K : Set ℂ} (hK : K.Finite) :
    QLE.StatementC.ConformallyRemovable K :=
  QLE.StatementC.Check.conformallyRemovable_of_locRem
    (finite_locally_removable Set.univ hK).homeo

/-- A continuous injective map on an open complex chart extends holomorphically
through finitely many exceptional points of that chart. -/
theorem holomorphic_across_finite {U K : Set ℂ} (hU : IsOpen U) (hK : K.Finite)
    {f : ℂ → ℂ} (hc : ContinuousOn f U) (hi : InjOn f U)
    (hd : DifferentiableOn ℂ f (U \ K)) : DifferentiableOn ℂ f U :=
  (finite_locally_removable univ hK).homeo U (subset_univ U) hU f hc hi hd

/-- Spherical uniqueness once the comparison map is holomorphic off the finite
exceptional set, including at infinity when infinity is not exceptional. -/
theorem mobius_of_holomorphic_off_finite {K : Set ℂ} (hK : K.Finite)
    (f : Sph ≃ₜ Sph)
    (hf : ∀ p : Sph, p ∉ pt '' K → QLE.StatementC.HolomorphicAt f p) :
    QLE.StatementC.IsMobius f := finite_conformally_removable hK f hf

end CriticalFK.F01

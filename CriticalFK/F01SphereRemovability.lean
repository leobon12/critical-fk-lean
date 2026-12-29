import CriticalFK.F01Removability
import CriticalFK.F01Mobius

/-!
# Spherical finite-set removability, allowing infinity in the exceptional set

The affine classification argument is the one of
`QLE.StatementC.Check.conformallyRemovable_of_locRem`. It only uses
holomorphicity at finite source points. Making this explicit permits exceptional
sets containing infinity, as is needed when a vertex is a normalization mark.
-/

noncomputable section
open Set Filter Topology
open IGBlueprint (Sph pt pole value invert)
open IGBlueprint.Lib.SphereTopology
open IGBlueprint.Lib.SphereRiemann
open MoT.S16C7 (pt_value value_cont value_inj toPole_val toPole_ne)
open QLE.StatementC
open QLE.StatementC.Check

namespace CriticalFK.F01

/-- No hypothesis at infinity is needed in the Möbius classification. -/
theorem mobius_of_holomorphic_at_finite_points {K : Set ℂ} (hK : K.Finite)
    (Φ : Sph ≃ₜ Sph)
    (hΦ : ∀ z : ℂ, z ∉ K → HolomorphicAt Φ (pt z)) : IsMobius Φ := by
  have hr := (finite_locally_removable univ hK).homeo
  by_cases hp : Φ pole = pole
  · obtain ⟨a, b, ha, h⟩ := affine_of_fix hr hp fun z hz =>
      (holomorphicAt_finite fun h => OnePoint.coe_ne_infty z (Φ.injective (h.trans hp.symm))).mp
        (hΦ z hz)
    refine ⟨affMat a b ha, fun p => ?_⟩
    induction p using OnePoint.rec with
    | infty => exact hp.trans (affMat_smul_pole a b ha).symm
    | coe z => exact (h z).trans (affMat_smul_pt a b ha z).symm
  · let v := value (Φ pole)
    have hv : Φ pole = pt v := (pt_value hp).symm
    have hne : ∀ z, Φ (pt z) ≠ pt v := fun z h =>
      OnePoint.coe_ne_infty z (Φ.injective (h.trans hv.symm))
    obtain ⟨a, b, ha, h⟩ := affine_of_fix (M := Φ.trans (toPole v)) hr
      (by rw [Homeomorph.trans_apply, hv, toPole_self]) fun z hz => by
        have h1 := hΦ z hz
        by_cases hz' : Φ (pt z) = pole
        · rw [holomorphicAt_pole hz'] at h1
          have h0 : value (invert (Φ (pt z))) = 0 := by rw [hz']; rfl
          have h2 : DifferentiableAt ℂ
              (fun ζ => value (invert (Φ (pt ζ))) /
                (1 - v * value (invert (Φ (pt ζ))))) z :=
            h1.div (by fun_prop) (by rw [h0]; simp)
          refine h2.congr_of_eventuallyEq ?_
          have h3 : ∀ᶠ ζ in 𝓝 z, Φ (pt ζ) ≠ pt 0 :=
            (Φ.continuous.comp OnePoint.continuous_coe).continuousAt.eventually_ne
              (by
                show Φ (pt z) ≠ pt 0
                rw [hz']
                exact (OnePoint.coe_ne_infty (0 : ℂ)).symm)
          filter_upwards [h3] with ζ h4
          show value (toPole v (Φ (pt ζ))) = _
          by_cases h5 : Φ (pt ζ) = pole
          · rw [h5, toPole_pole]; simp [invert, pole, value, pt]
          · obtain ⟨w, hw⟩ : ∃ w, Φ (pt ζ) = pt w := ⟨_, (pt_value h5).symm⟩
            have hw0 : w ≠ 0 := fun h => h4 (by rw [hw, h])
            have hwv : w ≠ v := fun h => hne ζ (by rw [hw, h])
            rw [hw, toPole_val hwv, invert_pt_of_ne hw0]
            show (w - v)⁻¹ = w⁻¹ / (1 - v * w⁻¹)
            have : w - v ≠ 0 := sub_ne_zero.mpr hwv
            field_simp
        · rw [holomorphicAt_finite hz'] at h1
          have hzv : value (Φ (pt z)) - v ≠ 0 := fun h =>
            hne z (by rw [← sub_eq_zero.mp h, pt_value hz'])
          refine ((h1.sub_const v).inv hzv).congr_of_eventuallyEq ?_
          filter_upwards [(Φ.continuous.comp OnePoint.continuous_coe).continuousAt.eventually_ne hz']
            with ζ h5
          have h6 : Φ (pt ζ) = pt (value (Φ (pt ζ))) := (pt_value h5).symm
          have h7 : value (Φ (pt ζ)) ≠ v := fun h => hne ζ (by rw [h6, h])
          show value (toPole v (Φ (pt ζ))) = _
          rw [h6, toPole_val h7]; rfl
    refine ⟨(poleMat v)⁻¹ * affMat a b ha, fun p => ?_⟩
    rw [mul_smul, eq_inv_smul_iff, poleMat_smul]
    induction p using OnePoint.rec with
    | infty =>
        exact (by rw [hv, toPole_self] : toPole v (Φ pole) = pole).trans
          (affMat_smul_pole a b ha).symm
    | coe z => exact (h z).trans (affMat_smul_pt a b ha z).symm

/-- A finite exceptional set anywhere on the sphere is removable for a
homeomorphism. Infinity is allowed to be exceptional. -/
theorem mobius_of_holomorphic_off_finite_sphere {K : Set Sph} (hK : K.Finite)
    (f : Sph ≃ₜ Sph) (hf : ∀ p ∉ K, HolomorphicAt f p) : IsMobius f := by
  apply mobius_of_holomorphic_at_finite_points
    (K := pt ⁻¹' K) (hK.preimage OnePoint.coe_injective.injOn) f
  exact fun z hz => hf (pt z) hz

/-- A sphere homeomorphism conformal off finitely many points and fixing the
three standard marks is the identity. -/
theorem normalized_rigidity_off_finite {K : Set Sph} (hK : K.Finite)
    (f : Sph ≃ₜ Sph) (hf : ∀ p ∉ K, HolomorphicAt f p)
    (h₀ : f (pt 0) = pt 0) (h₁ : f (pt 1) = pt 1) (hInf : f pole = pole) :
    (f : Sph → Sph) = id :=
  mobius_eq_id_of_fixed (mobius_of_holomorphic_off_finite_sphere hK f hf) h₀ h₁ hInf

end CriticalFK.F01

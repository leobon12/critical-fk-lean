import QLE.StatementCheckC1

/-! Three-point normalization on the Riemann sphere, independently of uniformization. -/

noncomputable section
open IGBlueprint (Sph pt pole)
open IGBlueprint.Lib.SphereTopology (toPole toPole_self)
open IGBlueprint.Lib.SphereRiemann (shiftH shiftH_pt shiftH_pole)
open IGBlueprint.Lib.HydroBdry (mulH mulH_pt)
open QLE.StatementC (IsMobius)
open QLE.StatementC.Check (affMat affMat_smul_pt affMat_smul_pole poleMat poleMat_smul)

namespace CriticalFK.F01

theorem mobius_id : IsMobius (id : Sph → Sph) := ⟨1, by simp⟩

theorem mobius_comp {f g : Sph → Sph} (hf : IsMobius f) (hg : IsMobius g) :
    IsMobius (g ∘ f) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨b * a, fun z => by simp only [Function.comp_apply, ha, hb, mul_smul]⟩

theorem mobius_symm {f : Sph ≃ₜ Sph} (hf : IsMobius f) : IsMobius f.symm := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a⁻¹, fun z => ?_⟩
  rw [eq_inv_smul_iff, ← ha, f.apply_symm_apply]

/-- A fractional linear transformation fixing `0`, `1`, and `∞` is the identity. -/
theorem mobius_eq_id_of_fixed {f : Sph → Sph} (hf : IsMobius f)
    (h₀ : f (pt 0) = pt 0) (h₁ : f (pt 1) = pt 1) (hInf : f pole = pole) : f = id := by
  obtain ⟨a, ha⟩ := hf
  have hc : a 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.mp ((ha pole).symm.trans hInf)
  have hd : a 1 1 ≠ 0 := by
    intro h
    apply a.det_ne_zero
    simp [Matrix.det_fin_two, hc, h]
  have hb : a 0 1 = 0 := by
    have h := (ha (pt 0)).symm.trans h₀
    change a • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) at h
    rw [OnePoint.smul_some_eq_ite] at h
    simp only [hc, zero_add, mul_zero, ite_eq_right hd] at h
    have h' : a 0 1 / a 1 1 = 0 := OnePoint.coe_injective h
    exact (div_eq_zero_iff.mp h').resolve_right hd
  have haa : a 0 0 = a 1 1 := by
    have h := (ha (pt 1)).symm.trans h₁
    change a • ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) at h
    rw [OnePoint.smul_some_eq_ite] at h
    simp only [hc, hb, zero_add, mul_one, add_zero, ite_eq_right hd] at h
    exact (div_eq_one_iff_eq hd).mp (OnePoint.coe_injective h)
  funext z
  rw [ha]
  induction z using OnePoint.rec with
  | infty => simpa only [id_eq] using (OnePoint.smul_infty_eq_self_iff.mpr hc)
  | coe z =>
      rw [OnePoint.smul_some_eq_ite]
      simp [hc, hb, haa, hd, mul_div_cancel_left₀, id]

/-- A nondegenerate affine map as a spherical homeomorphism. -/
def affineHomeomorph (a b : ℂ) (ha : a ≠ 0) : Sph ≃ₜ Sph :=
  (mulH a ha).trans (shiftH b)

theorem affineHomeomorph_pt (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    affineHomeomorph a b ha (pt z) = pt (a * z + b) := rfl

theorem affineHomeomorph_pole (a b : ℂ) (ha : a ≠ 0) :
    affineHomeomorph a b ha pole = pole := rfl

theorem affineHomeomorph_mobius (a b : ℂ) (ha : a ≠ 0) :
    IsMobius (affineHomeomorph a b ha) := by
  refine ⟨affMat a b ha, fun z => ?_⟩
  induction z using OnePoint.rec with
  | infty => exact (affMat_smul_pole a b ha).symm
  | coe z => exact (affMat_smul_pt a b ha z).symm

theorem exists_mobius_to_pole (p : Sph) :
    ∃ f : Sph ≃ₜ Sph, IsMobius f ∧ f p = pole := by
  induction p using OnePoint.rec with
  | infty => exact ⟨Homeomorph.refl Sph, mobius_id, rfl⟩
  | coe p => exact ⟨toPole p, ⟨poleMat p, fun z => (poleMat_smul p z).symm⟩, toPole_self p⟩

/-- Any three distinct spherical points can be sent in order to `0,1,∞` by a
Möbius homeomorphism. -/
theorem exists_normalizing_mobius (p₀ p₁ pInf : Sph)
    (h₀₁ : p₀ ≠ p₁) (h0Inf : p₀ ≠ pInf) (h1Inf : p₁ ≠ pInf) :
    ∃ f : Sph ≃ₜ Sph, IsMobius f ∧
      f p₀ = pt 0 ∧ f p₁ = pt 1 ∧ f pInf = pole := by
  obtain ⟨g, hg, hgInf⟩ := exists_mobius_to_pole pInf
  have h₀ : g p₀ ≠ pole := fun h => h0Inf (g.injective (h.trans hgInf.symm))
  have h₁ : g p₁ ≠ pole := fun h => h1Inf (g.injective (h.trans hgInf.symm))
  obtain ⟨a, ha⟩ : ∃ a : ℂ, g p₀ = pt a := ⟨_, (MoT.S16C7.pt_value h₀).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ, g p₁ = pt b := ⟨_, (MoT.S16C7.pt_value h₁).symm⟩
  have hba : b - a ≠ 0 := by
    intro h
    apply h₀₁
    apply g.injective
    rw [ha, hb, sub_eq_zero.mp h]
  let A := affineHomeomorph (b - a)⁻¹ (-(b - a)⁻¹ * a) (inv_ne_zero hba)
  refine ⟨g.trans A, ?_, ?_, ?_, ?_⟩
  · exact mobius_comp (f := g) (g := A) hg (affineHomeomorph_mobius _ _ _)
  · change A (g p₀) = _
    rw [ha, affineHomeomorph_pt]
    congr 1
    ring
  · change A (g p₁) = _
    rw [hb, affineHomeomorph_pt]
    congr 1
    field_simp
    ring
  · change A (g pInf) = _
    rw [hgInf]
    rfl

/-- Three-point normalization removes a Möbius ambiguity between arbitrary
homeomorphisms, without any assumptions on how those homeomorphisms were found. -/
theorem eq_of_mobius_comparison {X : Type*} [TopologicalSpace X]
    (f g : X ≃ₜ Sph) (x₀ x₁ xInf : X)
    (hf₀ : f x₀ = pt 0) (hf₁ : f x₁ = pt 1) (hfInf : f xInf = pole)
    (hg₀ : g x₀ = pt 0) (hg₁ : g x₁ = pt 1) (hgInf : g xInf = pole)
    (h : IsMobius (fun z => g (f.symm z))) : f = g := by
  have he := mobius_eq_id_of_fixed h
    (by rw [← hf₀, f.symm_apply_apply, hg₀, hf₀])
    (by rw [← hf₁, f.symm_apply_apply, hg₁, hf₁])
    (by rw [← hfInf, f.symm_apply_apply, hgInf, hfInf])
  ext x
  have hx := congrFun he (f x)
  simpa only [f.symm_apply_apply, id_eq] using hx.symm

end CriticalFK.F01

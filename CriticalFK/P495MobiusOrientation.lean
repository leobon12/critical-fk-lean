import CriticalFK.P181Triple
import CriticalFK.P38Mobius
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! P495: Möbius changes of chart preserve the orientation class. -/
noncomputable section
open Set Filter Topology Matrix
open scoped Classical unitInterval
namespace CriticalFK.P495
open ST3 IGBlueprint.Lib.SphereTopology

abbrev PositiveSphere (H : Sphere ≃ₜ Sphere) : Prop :=
  ContinuousMap.Homotopic (ContinuousMap.id Sphere) ⟨H, H.continuous⟩

theorem PositiveSphere.trans {F G : Sphere ≃ₜ Sphere} (hF : PositiveSphere F)
    (hG : PositiveSphere G) : PositiveSphere (F.trans G) := hG.comp hF

theorem matrix_path_positive (M : I → P181.Mat) (hc : Continuous M)
    (hd : ∀ t, (M t).det ≠ 0) (h0 : M 0 = 1) :
    PositiveSphere (P181.mobius (M 1) (hd 1)) := by
  refine ⟨⟨⟨fun p => P181.act (M p.1) p.2, ?_⟩, fun z => ?_, fun z => rfl⟩⟩
  · exact continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (f := fun q : I × Sphere => (M q.1, q.2)) (x := p)
        (P181.act_continuousAt (hd p.1) p.2)
        ((hc.comp continuous_fst).prodMk continuous_snd).continuousAt
  · change P181.act (M 0) z = z
    rw [h0, P181.act_one]

theorem act_affine (a b : ℂ) (ha : a ≠ 0) (z : Sphere) :
    P181.act !![a, b; 0, 1] z = P38.affineSphere a b ha z := by
  induction z using OnePoint.rec with
  | infty =>
    have hv : (![1, 0] : P181.Vec) ≠ 0 := by simp
    have he : P181.toS (![1, 0] : P181.Vec) = OnePoint.infty := by simp [P181.toS]
    rw [← he, P181.act_toS _ hv]
    simp [P181.toS, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  | coe z =>
    have hv : (![z, 1] : P181.Vec) ≠ 0 := by simp
    have he : P181.toS (![z, 1] : P181.Vec) = OnePoint.some z := by simp [P181.toS]
    rw [← he, P181.act_toS _ hv]
    simp [P181.toS, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem affine_positive (a b : ℂ) (ha : a ≠ 0) : PositiveSphere (P38.affineSphere a b ha) := by
  let M : I → P181.Mat := fun t => !![Complex.exp ((t : ℂ) * Complex.log a), (t : ℂ) * b; 0, 1]
  have hc : Continuous M := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    fin_cases i <;> fin_cases j <;> dsimp [M] <;> fun_prop
  have hd (t : I) : (M t).det ≠ 0 := by
    simpa [M, Matrix.det_fin_two] using Complex.exp_ne_zero ((t : ℂ) * Complex.log a)
  have h0 : M 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have h1 : P181.mobius (M 1) (hd 1) = P38.affineSphere a b ha := by
    ext z
    change P181.act (M 1) z = _
    simpa [M, Complex.exp_log ha] using
      act_affine a b ha z
  rw [← h1]
  exact matrix_path_positive M hc hd h0

theorem negative_inversion_positive :
    PositiveSphere (invertHomeo.trans (P38.affineSphere (-1) 0 (by norm_num))) := by
  let M : P181.Mat := !![0, -1; 1, 0]
  have hM : M.det ≠ 0 := by norm_num [M, Matrix.det_fin_two]
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, (P181.seg M t).det ≠ 0 := by
    intro t ht
    have he : (P181.seg M t).det = ((1 - t) ^ 2 + t ^ 2 : ℝ) := by
      simp [P181.seg, M, Matrix.det_fin_two]; push_cast; ring
    rw [he, Complex.ofReal_ne_zero]
    nlinarith [sq_nonneg (t - 1 / 2)]
  have he : P181.mobius M hM = invertHomeo.trans (P38.affineSphere (-1) 0 (by norm_num)) := by
    ext z
    change P181.act M z = _
    induction z using OnePoint.rec with
    | infty =>
      have hv : (![1, 0] : P181.Vec) ≠ 0 := by simp
      have he : P181.toS (![1, 0] : P181.Vec) = OnePoint.infty := by simp [P181.toS]
      rw [← he, P181.act_toS _ hv]
      simp [M, P181.toS, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change OnePoint.some (0 : ℂ) = P38.affineSphere (-1) 0 _ (IGBlueprint.invert OnePoint.infty)
      simp [IGBlueprint.invert, IGBlueprint.pt]
    | coe z =>
      have hv : (![z, 1] : P181.Vec) ≠ 0 := by simp
      have he : P181.toS (![z, 1] : P181.Vec) = OnePoint.some z := by simp [P181.toS]
      rw [← he, P181.act_toS _ hv]
      by_cases hz : z = 0
      · simp [M, P181.toS, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz]
        change OnePoint.infty = P38.affineSphere (-1) 0 _ (IGBlueprint.invert (OnePoint.some 0))
        simp [IGBlueprint.invert, IGBlueprint.pt, IGBlueprint.pole]
      · simp [M, P181.toS, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz,
          invert_pt_of_ne hz]
        change OnePoint.some (-z⁻¹) = P38.affineSphere (-1) 0 _ (IGBlueprint.invert (OnePoint.some z))
        simp [IGBlueprint.invert, IGBlueprint.pt, hz]
  rw [← he]
  exact P181.homotopic_mobius hs hM

theorem inversion_positive : PositiveSphere invertHomeo := by
  have h := negative_inversion_positive.trans (affine_positive (-1) 0 (by norm_num))
  convert h using 1
  ext z
  change invertHomeo z = P38.affineSphere (-1) 0 _ (P38.affineSphere (-1) 0 _ (invertHomeo z))
  induction invertHomeo z using OnePoint.rec with
  | infty => rfl
  | coe w => simp

theorem mobius_positive {M : Sphere ≃ₜ Sphere} (h : ST2.IsMobius M) : PositiveSphere M := by
  obtain ⟨a, b, c, d, hdet, hm⟩ := h
  let m : Mobius := ⟨a, b, c, d, hdet⟩
  have he : M = P38.mobiusHomeomorph m := by
    ext z
    rw [P38.mobiusHomeomorph_spec]
    exact hm z
  rw [he]
  rcases P38.mobiusHomeomorph_form m with ⟨a, b, ha, h⟩ | ⟨a, b, c, ha, h⟩
  · rw [h]; exact affine_positive a b ha
  · rw [h]; exact ((affine_positive 1 c one_ne_zero).trans inversion_positive).trans
      (affine_positive a b ha)

#print axioms mobius_positive
end CriticalFK.P495

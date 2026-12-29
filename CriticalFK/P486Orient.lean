import CriticalFK.P486Local
import CriticalFK.P181Triple
import CriticalFK.F01Postcompose
import IGBlueprint.Lib.N79_1RingUnique

/-! P486: a homeomorphism of the sphere which carries one injective holomorphic germ to another one is homotopic to the identity. -/
noncomputable section
open Set Filter Topology Metric
open IGBlueprint (Sph pt pole value)
namespace CriticalFK.P486
open QLE.StatementC (coordNear IsMobius)

/-- Holomorphic into the sphere at every point of `U`, in the coordinate near the value. -/
def HolAt (ψ : ℂ → ST3.Sphere) (z : ℂ) : Prop :=
  DifferentiableAt ℂ (fun w => coordNear (ψ z) (ψ w)) z

theorem exists_turn {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ c * a ∈ Complex.slitPlane ∧ c * b ∈ Complex.slitPlane := by
  by_cases h : b / a ∈ Complex.slitPlane
  · exact ⟨a⁻¹, inv_ne_zero ha, by rw [inv_mul_cancel₀ ha]; exact Complex.one_mem_slitPlane, by rwa [inv_mul_eq_div]⟩
  · have h1 : (b / a).re ≤ 0 ∧ (b / a).im = 0 := by
      rw [Complex.mem_slitPlane_iff] at h; push Not at h; exact h
    have h2 : (b / a).re ≠ 0 := fun h3 => div_ne_zero hb ha (Complex.ext h3 h1.2)
    refine ⟨Complex.I * a⁻¹, mul_ne_zero Complex.I_ne_zero (inv_ne_zero ha), ?_, ?_⟩
    · rw [mul_assoc, inv_mul_cancel₀ ha, mul_one, Complex.mem_slitPlane_iff]; right; simp
    · rw [mul_assoc, inv_mul_eq_div, Complex.mem_slitPlane_iff]; right
      rw [Complex.I_mul_im]; exact h2

theorem seg_ne {z : ℂ} (hz : z ∈ Complex.slitPlane) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 - t : ℂ) + t * z ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hr
  simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    zero_mul, sub_zero, add_zero, zero_add, Complex.zero_im] at hi
  rcases Complex.mem_slitPlane_iff.1 hz with h2 | h2
  · rcases h0.eq_or_lt with rfl | h3
    · linarith
    · have := mul_pos h3 h2; linarith
  · rcases mul_eq_zero.1 hi with h3 | h3
    · rw [h3] at hr; linarith
    · exact h2 h3

/-- Moebius maps are homotopic to the identity (their matrices are joined through invertible ones). -/
theorem mobius_homotopic (A : ST3.Sphere ≃ₜ ST3.Sphere) (hA : IsMobius A) :
    ContinuousMap.Homotopic (ContinuousMap.id ST3.Sphere) ⟨A, A.continuous⟩ := by
  obtain ⟨g, hg⟩ := hA
  set M : P181.Mat := g.1 with hM
  have hd : M.det ≠ 0 := g.det_ne_zero
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s * s = M.trace ^ 2 - 4 * M.det := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (M.trace ^ 2 - 4 * M.det) (n := 2) (by norm_num)
    exact ⟨s, by rw [← hs, sq]⟩
  set a := (M.trace + s) / 2 with ha
  set b := (M.trace - s) / 2 with hb
  have hab : a * b = M.det := by rw [ha, hb]; linear_combination (-1/4 : ℂ) * hs
  have hs2 : a + b = M.trace := by rw [ha, hb]; ring
  have ha0 : a ≠ 0 := fun h => hd (by rw [← hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hd (by rw [← hab, h, mul_zero])
  obtain ⟨c, hc, h1, h2⟩ := exists_turn ha0 hb0
  have hcd : (c • M).det ≠ 0 := by
    rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hc) hd
  have key := P181.homotopic_mobius (M := c • M) (fun t ht => by
    have e : (P181.seg (c • M) t).det = ((1 - t : ℂ) + t * (c * a)) * ((1 - t : ℂ) + t * (c * b)) := by
      rw [Matrix.det_fin_two] at hab
      rw [Matrix.trace_fin_two] at hs2
      rw [Matrix.det_fin_two]
      simp only [P181.seg, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
      linear_combination (-(t:ℂ)^2 * c^2) * hab - ((1-t:ℂ) * t * c) * hs2
    rw [e]
    exact mul_ne_zero (seg_ne h1 ht.1 ht.2) (seg_ne h2 ht.1 ht.2)) hcd
  have e : (⟨P181.mobius (c • M) hcd, (P181.mobius (c • M) hcd).continuous⟩ : C(ST3.Sphere, ST3.Sphere)) =
      ⟨A, A.continuous⟩ := by
    ext x
    change P181.act (c • M) x = A x
    rw [hg]
    have hv : ∀ v : P181.Vec, v ≠ 0 → P181.act (c • M) (P181.toS v) = P181.toS (M.mulVec v) := fun v hv => by
      rw [P181.act_toS _ hv, Matrix.smul_mulVec, P181.toS_smul hc]
    induction x using OnePoint.rec with
    | infty =>
      have h3 := hv ![1, 0] (by simp)
      have h4 : P181.toS ![1, 0] = (OnePoint.infty : OnePoint ℂ) := by simp [P181.toS]
      rw [h4] at h3
      rw [h3, OnePoint.smul_infty_eq_ite]
      simp [P181.toS, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul, hM]
    | coe z =>
      have h3 := hv ![z, 1] (by simp)
      have h4 : P181.toS ![z, 1] = ((z : ℂ) : OnePoint ℂ) := by simp [P181.toS]
      rw [h4] at h3
      rw [h3, OnePoint.smul_some_eq_ite]
      simp [P181.toS, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul, hM]
  rwa [e] at key

theorem exists_mobius_pair {p q : Sph} (h : p ≠ q) : ∃ f : Sph ≃ₜ Sph, IsMobius f ∧ f p = pt 0 ∧ f q = pole := by
  obtain ⟨g, hg, hq⟩ := F01.exists_mobius_to_pole q
  have h₀ : g p ≠ pole := fun h' => h (g.injective (h'.trans hq.symm))
  obtain ⟨a, ha⟩ : ∃ a : ℂ, g p = pt a := ⟨_, (MoT.S16C7.pt_value h₀).symm⟩
  refine ⟨g.trans (F01.affineHomeomorph 1 (-a) one_ne_zero), 
    F01.mobius_comp (f := g) (g := F01.affineHomeomorph 1 (-a) one_ne_zero) hg (F01.affineHomeomorph_mobius _ _ _), ?_, ?_⟩
  · change F01.affineHomeomorph 1 (-a) one_ne_zero (g p) = _
    rw [ha, F01.affineHomeomorph_pt]; congr 1; ring
  · change F01.affineHomeomorph 1 (-a) one_ne_zero (g q) = _
    rw [hq, F01.affineHomeomorph_pole]

/-- A homeomorphism of the sphere which fixes infinity comes from the plane. -/
theorem exists_plane (Θ : Sph ≃ₜ Sph) (h : Θ pole = pole) : ∃ g : ℂ ≃ₜ ℂ, g.onePointCongr = Θ ∧ ∀ z, Θ (pt z) = pt (g z) := by
  have h' : Θ.symm pole = pole := by rw [Homeomorph.symm_apply_eq, h]
  have k1 : ∀ z, pt (value (Θ (pt z))) = Θ (pt z) := fun z => MoT.S16C7.pt_value fun h1 =>
    OnePoint.coe_ne_infty z (Θ.injective (h1.trans h.symm))
  have k2 : ∀ z, pt (value (Θ.symm (pt z))) = Θ.symm (pt z) := fun z => MoT.S16C7.pt_value fun h1 =>
    OnePoint.coe_ne_infty z (Θ.symm.injective (h1.trans h'.symm))
  let g : ℂ ≃ₜ ℂ :=
    { toFun := fun z => value (Θ (pt z))
      invFun := fun z => value (Θ.symm (pt z))
      left_inv := fun z => by
        change value (Θ.symm (pt (value (Θ (pt z))))) = z
        rw [k1, Θ.symm_apply_apply]; rfl
      right_inv := fun z => by
        change value (Θ (pt (value (Θ.symm (pt z))))) = z
        rw [k2, Θ.apply_symm_apply]; rfl
      continuous_toFun := by
        rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.continuous_iff]
        exact (Θ.continuous.comp OnePoint.continuous_coe).congr fun z => (k1 z).symm
      continuous_invFun := by
        rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.continuous_iff]
        exact (Θ.symm.continuous.comp OnePoint.continuous_coe).congr fun z => (k2 z).symm }
  refine ⟨g, ?_, fun z => (k1 z).symm⟩
  ext x
  induction x using OnePoint.rec with
  | infty => exact h.symm
  | coe z => exact k1 z

theorem homotopic_of_germ (θ : ST3.Sphere ≃ₜ ST3.Sphere) {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hz : z₀ ∈ U)
    {ψ φ : ℂ → ST3.Sphere} (hψc : ContinuousOn ψ U) (hφc : ContinuousOn φ U)
    (hψ : ∀ z ∈ U, HolAt ψ z) (hφ : ∀ z ∈ U, HolAt φ z)
    (hi : InjOn ψ U) (he : ∀ z ∈ U, θ (ψ z) = φ z) :
    ContinuousMap.Homotopic (ContinuousMap.id ST3.Sphere) ⟨θ, θ.continuous⟩ := by
  obtain ⟨p, hp⟩ : ∃ p : Sph, ψ z₀ ≠ p := by
    by_cases h : ψ z₀ = pole
    · exact ⟨pt 0, by rw [h]; exact OnePoint.infty_ne_coe _⟩
    · exact ⟨pole, h⟩
  obtain ⟨A, hA, hA0, hA1⟩ := exists_mobius_pair hp
  have hq : φ z₀ ≠ θ p := by rw [← he _ hz]; exact fun h => hp (θ.injective h)
  obtain ⟨B, hB, hB0, hB1⟩ := exists_mobius_pair hq
  let Θ : Sph ≃ₜ Sph := (A.symm.trans θ).trans B
  have hΘ : ∀ x, Θ (A x) = B (θ x) := fun x => by
    change B (θ (A.symm (A x))) = _; rw [A.symm_apply_apply]
  obtain ⟨g, hg, hg'⟩ := exists_plane Θ (by
    have h := hΘ p
    rwa [hA1, hB1] at h)
  -- the germs in the plane
  let V : Set ℂ := (U ∩ (fun z => A (ψ z)) ⁻¹' {pole}ᶜ) ∩ (U ∩ (fun z => B (φ z)) ⁻¹' {pole}ᶜ)
  have hV : IsOpen V := ((A.continuous.comp_continuousOn hψc).isOpen_inter_preimage hU isOpen_compl_singleton).inter
    ((B.continuous.comp_continuousOn hφc).isOpen_inter_preimage hU isOpen_compl_singleton)
  have hz0 : z₀ ∈ V := ⟨⟨hz, by
    change A (ψ z₀) ≠ pole; rw [hA0]; exact OnePoint.coe_ne_infty _⟩, ⟨hz, by
    change B (φ z₀) ≠ pole; rw [hB0]; exact OnePoint.coe_ne_infty _⟩⟩
  have hol : ∀ (C : Sph ≃ₜ Sph) (_ : IsMobius C) (χ : ℂ → Sph) (_ : ContinuousOn χ U) (_ : ∀ z ∈ U, HolAt χ z), ∀ z ∈ U,
      C (χ z) ≠ pole → DifferentiableAt ℂ (fun w => value (C (χ w))) z := by
    intro C hC χ hc hd z hz h
    have h1 := F01.differentiable_coordNear_postcomp (hc.continuousAt (hU.mem_nhds hz)) (hd z hz) C hC
    simpa only [coordNear, ite_eq_right h] using h1
  let k₁ : ℂ → ℂ := fun z => value (A (ψ z))
  let k₂ : ℂ → ℂ := fun z => value (B (φ z))
  have p1 : ∀ z ∈ V, pt (k₁ z) = A (ψ z) := fun z hz => MoT.S16C7.pt_value hz.1.2
  have p2 : ∀ z ∈ V, pt (k₂ z) = B (φ z) := fun z hz => MoT.S16C7.pt_value hz.2.2
  have d1 : DifferentiableOn ℂ k₁ V := fun z hz => (hol A hA ψ hψc hψ z hz.1.1 hz.1.2).differentiableWithinAt
  have d2 : DifferentiableOn ℂ k₂ V := fun z hz => (hol B hB φ hφc hφ z hz.2.1 hz.2.2).differentiableWithinAt
  have i1 : InjOn k₁ V := fun z hz w hw h => hi hz.1.1 hw.1.1 (A.injective (by rw [← p1 z hz, ← p1 w hw, h]))
  have hgk : ∀ z ∈ V, g (k₁ z) = k₂ z := fun z hz => OnePoint.coe_injective (by
    change pt (g (k₁ z)) = pt (k₂ z)
    rw [← hg', p1 z hz, hΘ, he z hz.1.1, p2 z hz])
  have k0 : k₁ z₀ = 0 := by change value (A (ψ z₀)) = 0; rw [hA0]; rfl
  have k0' : k₂ z₀ = 0 := by change value (B (φ z₀)) = 0; rw [hB0]; rfl
  have hW := IGBlueprint.Lib.N79_1Ring.isOpen_image_of_injOn hV d1 i1 hV Subset.rfl
  have h0W : (0:ℂ) ∈ k₁ '' V := ⟨z₀, hz0, k0⟩
  have dg : DifferentiableOn ℂ g (k₁ '' V) := by
    refine (d2.comp (IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn hV d1 i1) ?_).congr ?_
    · intro w hw; exact Function.invFunOn_mem hw
    · intro w hw
      rw [Function.comp_apply, ← hgk _ (Function.invFunOn_mem hw), Function.invFunOn_eq hw]
  have h1 := homotopic_plane g (a := deriv g 0) (by rw [← k0, hgk z₀ hz0, k0', k0])
    (dg.differentiableAt (hW.mem_nhds h0W)).hasDerivAt
    (IGBlueprint.Lib.N79_1Ring.deriv_ne_zero_of_injOn hW dg g.injective.injOn h0W)
  have h2 := mobius_homotopic A hA
  have h3 := mobius_homotopic B.symm (F01.mobius_symm hB)
  have h4 := (h3.comp h1).comp h2
  have e1 : (ContinuousMap.id ST3.Sphere).comp ((ContinuousMap.id ST3.Sphere).comp (ContinuousMap.id ST3.Sphere)) =
    ContinuousMap.id ST3.Sphere := rfl
  have e2 : (((⟨B.symm, B.symm.continuous⟩ : C(ST3.Sphere, ST3.Sphere)).comp ⟨g.onePointCongr, g.onePointCongr.continuous⟩).comp
      ⟨A, A.continuous⟩) = ⟨θ, θ.continuous⟩ := by
    ext x
    change B.symm (g.onePointCongr (A x)) = θ x
    rw [hg, hΘ, B.symm_apply_apply]
  rw [e2] at h4
  exact h4

#print axioms homotopic_of_germ
end CriticalFK.P486

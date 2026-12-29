import CriticalFK.P486Orient
import CriticalFK.P486Sheet
import CriticalFK.P266Uniform
import CriticalFK.P266Sphere

/-! P486: two placements of finite maps which agree near a point of a flag have the same orientation. -/
noncomputable section
open Set Topology Filter
open scoped Classical
namespace CriticalFK.P486
open ST1 S03 P84
open F01 (omega triangleCoord IsInterior SidePairing)
open P266 (pairing flagIso idx toF ofF)

variable {n n' : ℕ+}

/-- A uniformization in the coordinate of one flag. -/
theorem exists_germ {σ : Rotation n} (S : (pairing σ).Space ≃ₜ IGBlueprint.Sph) (f : FlagSphere σ ≃ₜ ST1.Sphere)
    (hf : IsConformalUniformization σ f) (t : Flag n) : ∃ ψ : ℂ → ST3.Sphere,
      (∀ p, (∀ i, 0 < barycentric p i) → ψ (triangleCoord (toF t.2 p)) = f (flagInclusion σ t p)) ∧
      ∀ p, (∀ i, 0 < barycentric p i) → ContinuousAt ψ (triangleCoord (toF t.2 p)) ∧ HolAt ψ (triangleCoord (toF t.2 p)) := by
  have hu := P266.uniformization_of_conformal S f hf
  let e := (pairing σ).interiorChart (idx t)
  refine ⟨fun z => f ((flagIso σ).symm (e.symm z)), fun p hp => ?_, fun p hp => ?_⟩
  · have hin := (P266.interior_iff t.2 p).2 hp
    have h1 := (pairing σ).interiorChart_apply (idx t) hin
    have h2 := e.left_inv ((pairing σ).face_mem_interiorChart (idx t) hin)
    change f ((flagIso σ).symm (e.symm _)) = _
    rw [← h1, h2, ← P266.flagIso_apply, Homeomorph.symm_apply_apply]
  · have hin := (P266.interior_iff t.2 p).2 hp
    have h1 := (pairing σ).interiorChart_apply (idx t) hin
    have h2 := e.map_source ((pairing σ).face_mem_interiorChart (idx t) hin)
    rw [h1] at h2
    exact ⟨(f.continuous.comp (flagIso σ).symm.continuous).continuousAt.comp (e.continuousAt_symm h2),
      hu e ((pairing σ).interiorChart_flat (idx t)) _ h2⟩

theorem HolAt.affine {ψ : ℂ → ST3.Sphere} {a b z : ℂ} (h : HolAt ψ (a * z + b)) : HolAt (fun z => ψ (a * z + b)) z := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => a * w + b) z := by fun_prop
  exact DifferentiableAt.comp (f := fun w : ℂ => a * w + b) (g := fun w => QLE.StatementC.coordNear (ψ (a * z + b)) (ψ w)) z h h1

/-- The affine coordinates of a plane point. -/
def pY (z : ℂ) : ℝ := z.im * (2 / Real.sqrt 3)
def pX (z : ℂ) : ℝ := z.re - pY z / 2
theorem pXY (z : ℂ) : (pX z : ℂ) + (pY z : ℂ) * omega = z := by
  have h : Real.sqrt 3 ≠ 0 := by positivity
  rw [P266.omega_eq]
  apply Complex.ext
  · simp [pX]; ring
  · simp [pY]; field_simp

/-- **Equal orientation.** `H` and `pl` agree on a small part of the flags `t`, `t'` (in the coordinates of the colour `s`). -/
theorem positive_of_agree {M : Decorated n} {M' : Decorated n'} (s : Bool) (H : FlagSphere M.1.val ≃ₜ ST3.Sphere)
    (pl : FlagSphere M'.1.val ≃ₜ ST3.Sphere) {t : Flag n} {t' : Flag n'} (ht : t.2 = s) (ht' : t'.2 = false)
    (h : ∀ p : Triangle, 2 * p.val.2 ≤ p.val.1 → p.val.2 ≤ 1/9 → H (flagInclusion M.1.val t (sw s p)) = pl (flagInclusion M'.1.val t' p))
    (hp : ∃ f : FlagSphere M'.1.val ≃ₜ ST3.Sphere, IsConformalUniformization M'.1.val f ∧
      ContinuousMap.Homotopic ⟨f, f.continuous⟩ ⟨pl, pl.continuous⟩) :
    ∃ f : FlagSphere M.1.val ≃ₜ ST3.Sphere, IsConformalUniformization M.1.val f ∧
      ContinuousMap.Homotopic ⟨f, f.continuous⟩ ⟨H, H.continuous⟩ := by
  obtain ⟨S⟩ := P266.flagSphere_sphere M.1
  obtain ⟨S'⟩ := P266.flagSphere_sphere M'.1
  obtain ⟨f', hf', hom⟩ := hp
  obtain ⟨g₀, hg₀⟩ := P266.exists_atlas_uniformization ((flagIso M.1.val).symm.trans S)
  have hg := P266.conformal_of_atlas _ g₀ hg₀
  set g := (flagIso M.1.val).trans g₀ with hgd
  obtain ⟨ψ, h1, h2⟩ := exists_germ ((flagIso M'.1.val).symm.trans S') f' hf' t'
  obtain ⟨φ, h3, h4⟩ := exists_germ ((flagIso M.1.val).symm.trans S) g hg t
  obtain ⟨a, b, hab⟩ : ∃ a b : ℂ, ∀ p : Triangle, triangleCoord (toF t.2 (sw s p)) = a * ((p.val.1 : ℂ) + (p.val.2 : ℂ) * omega) + b := by
    cases s
    · exact ⟨1, 0, fun p => by rw [ht, one_mul, add_zero]; rfl⟩
    · refine ⟨omega - 1, 1, fun p => ?_⟩
      rw [ht]
      change ((1 - p.val.1 - p.val.2 : ℝ) : ℂ) + (p.val.1 : ℂ) * omega = _
      have h5 : omega * omega = omega - 1 := by
        rw [P266.omega_eq]
        have h6 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
        push_cast
        linear_combination (1/4 : ℂ) * h6 * Complex.I ^ 2 + (3/4 : ℂ) * Complex.I_sq
      push_cast
      linear_combination -(p.val.2 : ℂ) * h5
  let θ : ST3.Sphere ≃ₜ ST3.Sphere := ((f'.symm.trans pl).trans H.symm).trans g
  let U : Set ℂ := {z | 0 < pY z} ∩ ({z | 2 * pY z < pX z} ∩ ({z | pY z < 1/9} ∩ {z | pX z + pY z < 1}))
  have cY : Continuous pY := by unfold pY; fun_prop
  have cX : Continuous pX := by unfold pX; fun_prop
  have hU : IsOpen U := (isOpen_lt continuous_const cY).inter ((isOpen_lt (by fun_prop) cX).inter
    ((isOpen_lt cY continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)))
  have hz : (((1/2 : ℝ) : ℂ) + ((1/18 : ℝ) : ℂ) * omega) ∈ U := by
    have e2 : pY (((1/2 : ℝ) : ℂ) + ((1/18 : ℝ) : ℂ) * omega) = 1/18 := by
      have h : Real.sqrt 3 ≠ 0 := by positivity
      rw [P266.omega_eq]; simp [pY]; field_simp
    have e1 : pX (((1/2 : ℝ) : ℂ) + ((1/18 : ℝ) : ℂ) * omega) = 1/2 := by
      unfold pX; rw [e2, P266.omega_eq]; simp; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [mem_ofPred_eq, e1, e2] <;> norm_num
  -- the point of the triangle
  have tri : ∀ z ∈ U, ∃ p : Triangle, (p.val.1 : ℂ) + (p.val.2 : ℂ) * omega = z ∧ 2 * p.val.2 ≤ p.val.1 ∧ p.val.2 ≤ 1/9 ∧
      (∀ i, 0 < barycentric p i) ∧ ∀ i, 0 < barycentric (sw s p) i := by
    rintro z ⟨k1, k2, k3, k4⟩
    change 0 < pY z at k1; change 2 * pY z < pX z at k2; change pY z < 1/9 at k3; change pX z + pY z < 1 at k4
    let p : Triangle := ⟨(pX z, pY z), by
      change 0 ≤ pX z ∧ 0 ≤ pY z ∧ pX z + pY z ≤ 1
      exact ⟨by linarith, k1.le, k4.le⟩⟩
    have hb : ∀ i, 0 < barycentric p i := by
      intro i
      fin_cases i
      · change 0 < 1 - pX z - pY z; linarith
      · change 0 < pX z; linarith
      · exact k1
    refine ⟨p, pXY z, k2.le, k3.le, hb, fun i => ?_⟩
    rw [← ro_ro s i, bary_sw]; exact hb _
  have q0 : ∀ p : Triangle, triangleCoord (toF t'.2 p) = (p.val.1 : ℂ) + (p.val.2 : ℂ) * omega := fun p => by rw [ht']; rfl
  have hinj : InjOn ψ U := by
    intro z hz w hw he
    obtain ⟨p, rfl, -, -, hb, -⟩ := tri z hz
    obtain ⟨q, rfl, -, -, hb', -⟩ := tri w hw
    rw [← q0, ← q0, h1 p hb, h1 q hb'] at he
    have h5 := congrArg (flagIso M'.1.val) (f'.injective he)
    rw [P266.flagIso_apply, P266.flagIso_apply] at h5
    have h6 := congrArg ((pairing M'.1.val).interiorChart (idx t')) h5
    rwa [(pairing M'.1.val).interiorChart_apply _ ((P266.interior_iff _ _).2 hb),
      (pairing M'.1.val).interiorChart_apply _ ((P266.interior_iff _ _).2 hb'), q0, q0] at h6
  have key := homotopic_of_germ θ hU hz (ψ := ψ) (φ := fun z => φ (a * z + b))
    (fun z hz => by
      obtain ⟨p, rfl, -, -, hb, -⟩ := tri z hz
      rw [← q0]; exact (h2 p hb).1.continuousWithinAt)
    (fun z hz => by
      obtain ⟨p, rfl, -, -, -, hb⟩ := tri z hz
      have h5 := (h4 _ hb).1
      rw [hab] at h5
      exact (ContinuousAt.comp (f := fun z : ℂ => a * z + b) (g := φ) h5 (by fun_prop)).continuousWithinAt)
    (fun z hz => by
      obtain ⟨p, rfl, -, -, hb, -⟩ := tri z hz
      rw [← q0]; exact (h2 p hb).2)
    (fun z hz => by
      obtain ⟨p, rfl, -, -, -, hb⟩ := tri z hz
      have h5 := (h4 _ hb).2
      rw [hab] at h5
      exact h5.affine) hinj
    (fun z hz => by
      obtain ⟨p, rfl, k1, k2, hb, hb'⟩ := tri z hz
      rw [← hab, h3 _ hb', ← q0, h1 p hb]
      change g (H.symm (pl (f'.symm (f' _)))) = _
      rw [f'.symm_apply_apply, ← h p k1 k2, H.symm_apply_apply])
  refine ⟨g, hg, ?_⟩
  -- `g = θ ∘ f' ∘ pl⁻¹ ∘ H`
  let c : C(FlagSphere M.1.val, FlagSphere M'.1.val) := ⟨H.trans pl.symm, (H.trans pl.symm).continuous⟩
  have k1 := (key.symm.comp hom).comp (ContinuousMap.Homotopic.refl c)
  have e1 : ((⟨θ, θ.continuous⟩ : C(ST3.Sphere, ST3.Sphere)).comp ⟨f', f'.continuous⟩).comp c = ⟨g, g.continuous⟩ := by
    ext1 x
    change g (H.symm (pl (f'.symm (f' (pl.symm (H x)))))) = g x
    rw [f'.symm_apply_apply, pl.apply_symm_apply, H.symm_apply_apply]
  have e2 : ((ContinuousMap.id ST3.Sphere).comp (⟨pl, pl.continuous⟩ : C(FlagSphere M'.1.val, ST3.Sphere))).comp c = ⟨H, H.continuous⟩ := by
    ext1 x
    change pl (pl.symm (H x)) = H x
    rw [pl.apply_symm_apply]
  rw [e1, e2] at k1
  exact k1

#print axioms positive_of_agree
end CriticalFK.P486

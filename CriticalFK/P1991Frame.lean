import CriticalFK.P1991Defs
import CriticalFK.P1386Limit

/-! P1991: cells, trunks and remaining cells of `P1998.reframe z a v` are those of v seen through w ↦ z + a w. Deterministic; the three marks must be distinct. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open CriticalFK.I01
open P1998 (reframe)
open P598 (core trunk rest BornAt kid nodeAt)

/-- The similarity as a homeomorphism of the sphere. -/
def move (z a : ℂ) (ha : a ≠ 0) : Sph ≃ₜ Sph := P38.affineSphere a z ha

theorem move_apply {z a : ℂ} (ha : a ≠ 0) (p : Sph) : move z a ha p = P701.affineSphere z a p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe w => show OnePoint.some (a * w + z) = OnePoint.some (z + a * w); rw [add_comm]

theorem move_coe {z a : ℂ} (ha : a ≠ 0) : ⇑(move z a ha) = P701.affineSphere z a := funext (move_apply ha)

theorem move_mobius {z a : ℂ} (ha : a ≠ 0) : ST2.IsMobius (move z a ha) := by
  refine ⟨a, z, 0, 1, by simpa using ha, fun p => ?_⟩
  induction p using OnePoint.rec with
  | infty => show (OnePoint.infty : Sph) = if (0 : ℂ) = 0 then pole else _; rw [ite_eq_left rfl]; rfl
  | coe w =>
    show OnePoint.some (a * w + z) = if (0 : ℂ) * w + 1 = 0 then pole else pt ((a * w + z) / (0 * w + 1))
    rw [ite_eq_right (by simp), zero_mul, zero_add, div_one]; rfl

/-- **The chart of the moved marks.** -/
theorem gauge_reframe {z a : ℂ} (ha : a ≠ 0) (v : SurfaceInput) (hd : Function.Injective v.2.1.1.1.2) :
    gaugeMap .marks (reframe z a v).2.1.1.1 = (gaugeMap .marks v.2.1.1.1).trans (move z a ha).symm := by
  have e : ∀ s : S09.SphereSample, gaugeMap .marks s = S16.prescribedNormalization s.2 := fun s => by simp [gaugeMap]
  set g := gaugeMap .marks v.2.1.1.1 with hg
  rw [e]
  have hg' : ST2.IsMobius g := by rw [hg, e]; exact P1386.prescribed_mobius _
  have hm : ∀ i, (reframe z a v).2.1.1.1.2 i = g.symm (move z a ha (g (v.2.1.1.1.2 i))) := fun i => by rw [move_apply]; rfl
  refine (P1386.mobius_unique (N := g.trans (move z a ha).symm) (P46.isMobius_trans _ _ (P46.isMobius_symm _ (move_mobius ha)) hg') ?_ fun i => ?_).symm
  · intro i j h
    rw [hm, hm] at h
    exact hd (g.injective ((move z a ha).injective (g.symm.injective h)))
  · rw [hm]
    show (move z a ha).symm (g (g.symm _)) = _
    rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply, hg, e]
    exact P1386.prescribed_marks hd i

section
variable {z a : ℂ} (ha : a ≠ 0) {v : SurfaceInput} (hd : Function.Injective v.2.1.1.1.2)
include ha hd

theorem core_reframe (b : S12.Address) : core .marks (reframe z a v) b = P701.affineSphere z a ⁻¹' core .marks v b := by
  rw [← move_coe ha, ← Homeomorph.image_symm]
  unfold core
  rw [gauge_reframe ha v hd]
  exact image_comp (move z a ha).symm (gaugeMap .marks v.2.1.1.1) _

theorem trunk_reframe (b : S12.Address) (s t : ℝ≥0) : trunk .marks (reframe z a v) b s t = P701.affineSphere z a ⁻¹' trunk .marks v b s t := by
  unfold trunk
  simp only [core_reframe ha hd]
  rw [← move_coe ha]
  simp only [preimage_iInter, Homeomorph.preimage_closure, preimage_iUnion]
  rfl

theorem rest_reframe (b : S12.Address) (s : ℝ≥0) : rest .marks (reframe z a v) b s = P701.affineSphere z a ⁻¹' rest .marks v b s := by
  unfold rest
  simp only [core_reframe ha hd]
  rw [← move_coe ha]
  simp only [Homeomorph.preimage_closure, preimage_iUnion]
  rfl
end

theorem node_reframe (z a : ℂ) (v : SurfaceInput) (b : S12.Address) : nodeAt (reframe z a v) b = nodeAt v b := rfl
theorem born_reframe (z a : ℂ) (v : SurfaceInput) (b : S12.Address) (i : ℕ) (k : Fin 2) (τ : ℝ≥0) : BornAt (reframe z a v) b i k τ ↔ BornAt v b i k τ := Iff.rfl

end CriticalFK.P1991

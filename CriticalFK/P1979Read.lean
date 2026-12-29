import CriticalFK.P1979Fans
import CriticalFK.P1979Law
import CriticalFK.P1979Surface
import CriticalFK.P1947Side

/-! P1979: **the pair of area one reads the scene with the new length** (`reading_unit`): the gluing of P1637 with another length and height (`fits_lift`). The new
length is the length of the central loop in the sphere of area one, the new height is zero (`len_of_fits`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1979
open I01 S48 P1637 P1854

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {ζ : Z → P1854.Seed}

/-- **Another length for the glued sphere.** -/
theorem fits_lift {q : ℝ × (Bool → Z)} {e : Bool → S08.SphereClosureMap} {E : EmbeddedPart} {s : ℝ} (hs : 0 < s) (hq : 0 < q.1) (F : Fits Φ q e E) :
    Fits Φ (s,q.2) e (lift (Real.log s - Real.log q.1) E) := by
  have e1 : Real.exp (E.1.2 + (Real.log s - Real.log q.1)) = Real.exp E.1.2 * (s / q.1) := by
    rw [Real.exp_add, Real.exp_sub, Real.exp_log hs, Real.exp_log hq]
  have e2 : Real.exp (2 * (E.1.2 + (Real.log s - Real.log q.1))) = (s / q.1) ^ 2 * Real.exp (2 * E.1.2) := by
    rw [two_mul, Real.exp_add, e1, two_mul, Real.exp_add]; ring
  have e3 : (s / q.1) ^ 2 * q.1 ^ 2 = s ^ 2 := by rw [← mul_pow, div_mul_cancel₀ _ hq.ne']
  have hp : 0 ≤ (s / q.1) ^ 2 := sq_nonneg _
  refine ⟨?_, ?_, F.flag, F.central, F.sides, ?_, F.simple, ?_, F.cells⟩
  · show ∑ side, s ^ 2 * (rootDisk Φ q side).totalArea = Real.exp (2 * (E.1.2 + (Real.log s - Real.log q.1)))
    rw [e2, ← F.total, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [← mul_assoc, e3]
  · show ENNReal.ofReal (Real.exp (2 * (E.1.2 + (Real.log s - Real.log q.1)))) • (E.1.1.1.1.1.2 : Measure ST1.Sphere) =
      ∑ side, ENNReal.ofReal (s ^ 2) • (rootDisk Φ q side).area.map (S08.closureExtension (e side))
    rw [e2, ENNReal.ofReal_mul hp, mul_smul, F.area, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [smul_smul, ← ENNReal.ofReal_mul hp, e3]
  · show S09.intrinsicLength E.1.1.1.1.1 E.1.1.2.1 * Real.exp (E.1.2 + (Real.log s - Real.log q.1)) = s
    rw [e1, ← mul_assoc, F.length, mul_div_cancel₀ _ hq.ne']
  · obtain ⟨b, hb, hl⟩ := F.loops
    refine ⟨b, hb, fun i => ⟨(hl i).1, ?_⟩⟩
    show S09.intrinsicLength E.1.1.1.1.1 (ST3.occurrenceLoop (b (.inl i))) * Real.exp (E.1.2 + (Real.log s - Real.log q.1)) =
      s * cutLength (rootDisk Φ q i.1).1.1 (ST3.occurrenceLoop i.2)
    have k : ∀ c : ℝ, q.1 * c * (s / q.1) = s * c := fun c => by field_simp
    rw [e1, ← mul_assoc, (hl i).2]
    exact k _

/-- **The length for total area one is that of the central loop in the sphere**, and then the height is zero. -/
theorem len_of_fits {q : ℝ × (Bool → Z)} {e : Bool → S08.SphereClosureMap} {E : EmbeddedPart} (hq : 0 < q.1) (F : Fits Φ q e E) {s : ℝ}
    (hs : s = 1 / Real.sqrt ((rootDisk Φ q false).totalArea + (rootDisk Φ q true).totalArea)) :
    0 < s ∧ s = S09.intrinsicLength E.1.1.1.1.1 E.1.1.2.1 ∧ E.1.2 + (Real.log s - Real.log q.1) = 0 := by
  set A := (rootDisk Φ q false).totalArea + (rootDisk Φ q true).totalArea with hA
  have t : q.1 ^ 2 * A = Real.exp E.1.2 ^ 2 := by
    have := F.total
    rw [Fintype.sum_bool, ← mul_add, add_comm (rootDisk Φ q true).totalArea] at this
    rw [hA, this, two_mul, Real.exp_add, sq]
  have hA0 : 0 < A := by
    have h1 : 0 < q.1 ^ 2 * A := by rw [t]; positivity
    exact (mul_pos_iff_of_pos_left (pow_pos hq 2)).1 h1
  have hs0 : 0 < s := by rw [hs]; positivity
  have h2 : q.1 = s * Real.exp E.1.2 := by
    have h3 : q.1 * Real.sqrt A = Real.exp E.1.2 := by
      rw [← Real.sqrt_sq (Real.exp_pos E.1.2).le, ← t, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq.le]
    rw [hs, ← h3]
    have : Real.sqrt A ≠ 0 := (Real.sqrt_pos.2 hA0).ne'
    field_simp
  refine ⟨hs0, ?_, ?_⟩
  · have := F.length
    rw [h2] at this
    exact (mul_right_cancel₀ (Real.exp_pos E.1.2).ne' this).symm
  · rw [h2, Real.log_mul hs0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring

/-- The areas of the two root disks are those of the scene. -/
theorem root_area {z : Z} {x : P1854.Seed} (h : P1947.SideOK Φ z x) : (Φ.rooted z []).totalArea = (T.disk (Φ.node z [])).totalArea ∧
    (T.disk (Φ.node z [])).totalArea = (x.1.1.1.2.1 univ : ℝ) := by
  refine ⟨by rw [P660.rooted_eq h.start]; rfl, ?_⟩
  show ((T.disk (Φ.node z [])).area univ).toReal = _
  rw [P1947.disk_area h []]; rfl

section
variable {q : Core Z} {E : EmbeddedPart} {S : Scene} (hq : ∀ b, P1947.SideOK Φ (q.2.2 b) (ζ (q.2.2 b))) (R : Reading Φ ζ q E S)
include hq R

theorem scale_eq : P494.scaleOf (P1699.rootsOf Φ q) = unitLen S := by
  unfold P494.scaleOf unitLen
  show 1 / Real.sqrt ((Φ.rooted (q.2.2 false) []).totalArea + (Φ.rooted (q.2.2 true) []).totalArea) = _
  rw [(root_area (hq false)).1, (root_area (hq true)).1, (root_area (hq false)).2, (root_area (hq true)).2, R.germ, R.germ]

theorem weight_eq : coreWeight Φ q = weight S := by
  unfold coreWeight H23.unitWeight weight
  rw [scale_eq hq R]

theorem len_facts (h0 : 0 < S.len) : 0 < unitLen S ∧ unitLen S = S09.intrinsicLength S.face.1.1.1.1 S.face.1.2.1 ∧
    S.face.2 + (Real.log (unitLen S) - Real.log S.len) = 0 := by
  obtain ⟨e, -, F, -⟩ := R.glued
  have h1 := len_of_fits (q := q.2) (by rw [R.len]; exact h0) F (s := unitLen S) (by
    rw [← scale_eq hq R]
    unfold P494.scaleOf rootDisk
    show 1 / Real.sqrt ((Φ.rooted (q.2.2 false) []).totalArea + (Φ.rooted (q.2.2 true) []).totalArea) = _
    rw [(root_area (hq false)).1, (root_area (hq true)).1])
  rw [R.len, R.face] at h1
  exact h1

/-- **The new pair reads the new scene.** -/
theorem reading_unit (h0 : 0 < S.len) : Reading Φ ζ (unitPair Φ (q,E)).1 (unitPair Φ (q,E)).2 (unit S) := by
  have hs := scale_eq hq R
  obtain ⟨k1, -, -⟩ := len_facts hq R h0
  obtain ⟨e, hw, F, he⟩ := R.glued
  refine ⟨R.coin, hs, R.germ, ?_, e, hw, ?_, he⟩
  · show ((E.1.1,E.1.2 + (Real.log (P494.scaleOf (P1699.rootsOf Φ q)) - Real.log q.2.1)) : K13.Sphered) = (S.face.1,S.face.2 + (Real.log (unitLen S) - Real.log S.len))
    rw [hs, R.len, ← R.face]
  · exact fits_lift (by rw [hs]; exact k1) (by rw [R.len]; exact h0) F
end

end CriticalFK.P1979

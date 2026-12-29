import CriticalFK.P48MobiusAlgebra

noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem chartPoint_homogeneous (i : Bool) (z : ℂ) :
    chartPoint i z = homogeneous (if i then 1 else z) (if i then z else 1) := by
  cases i
  · simp [chartPoint, homogeneous, pt]
  · have h : pt z = homogeneous z 1 := by simp [homogeneous, pt]
    simp only [chartPoint, ite_true, h]
    exact inversion_homogeneous z 1 (Or.inr one_ne_zero)

theorem homogeneous_ne_zero (u v : ℂ) (h : u ≠ 0 ∨ v ≠ 0) :
    homogeneous u v ≠ pt 0 ↔ u ≠ 0 := by
  have h0 : pt 0 = homogeneous 0 1 := by simp [homogeneous, pt]
  rw [h0, Ne, homogeneous_eq_iff (u' := 0) (v' := 1) h (Or.inr one_ne_zero)]
  simp

theorem chartPole_homogeneous (j : Bool) (u v : ℂ) (h : u ≠ 0 ∨ v ≠ 0) :
    homogeneous u v ≠ chartPole j ↔ (if j then u else v) ≠ 0 := by
  cases j
  · exact homogeneous_ne_pole u v
  · exact homogeneous_ne_zero u v h

theorem mobius_charts (a b c d : ℂ) (hd : a * d - b * c ≠ 0) (i j : Bool) :
    ∃ A B C D : ℂ, A * D - B * C ≠ 0 ∧
      chartRead (fractional a b c d) i j = mobiusLocal A B C D ∧
      chartDomain (fractional a b c d) i j = {z | C * z + D ≠ 0} := by
  have hp (z : ℂ) : (if i then 1 else z) ≠ 0 ∨ (if i then z else 1) ≠ 0 := by
    cases i <;> simp
  have hr (z : ℂ) : chartRead (fractional a b c d) i j z =
      if j then (c * (if i then 1 else z) + d * (if i then z else 1)) /
          (a * (if i then 1 else z) + b * (if i then z else 1))
      else (a * (if i then 1 else z) + b * (if i then z else 1)) /
          (c * (if i then 1 else z) + d * (if i then z else 1)) := by
    unfold chartRead
    rw [chartPoint_homogeneous, fractional_homogeneous _ _ _ _ _ _ (hp z),
      chartCoordinate_homogeneous _ _ _ (matrix_pair_ne _ _ _ _ _ _ hd (hp z))]
  have hD (z : ℂ) : z ∈ chartDomain (fractional a b c d) i j ↔
      (if j then a * (if i then 1 else z) + b * (if i then z else 1)
      else c * (if i then 1 else z) + d * (if i then z else 1)) ≠ 0 := by
    change fractional a b c d (chartPoint i z) ≠ chartPole j ↔ _
    rw [chartPoint_homogeneous, fractional_homogeneous _ _ _ _ _ _ (hp z),
      chartPole_homogeneous _ _ _ (matrix_pair_ne _ _ _ _ _ _ hd (hp z))]
  cases i <;> cases j
  · exact ⟨a, b, c, d, hd, funext (fun z => by simpa [mobiusLocal] using hr z),
      Set.ext (fun z => by simpa using hD z)⟩
  · refine ⟨c, d, a, b, ?_, funext (fun z => by simpa [mobiusLocal] using hr z),
      Set.ext (fun z => by simpa using hD z)⟩
    intro h; apply hd; linear_combination -h
  · refine ⟨b, a, d, c, ?_, funext (fun z => by simpa [mobiusLocal, add_comm] using hr z),
      Set.ext (fun z => by simpa [add_comm] using hD z)⟩
    intro h; apply hd; linear_combination -h
  · refine ⟨d, c, b, a, ?_, funext (fun z => by simpa [mobiusLocal, add_comm] using hr z),
      Set.ext (fun z => by simpa [add_comm] using hD z)⟩
    convert hd using 1; ring

theorem isMobius_smoothSphereMap (f : Sphere ≃ₜ Sphere) (hf : IsMobius f) :
    SmoothSphereMap f := by
  refine ⟨f.continuous, ?_⟩
  obtain ⟨a, b, c, d, hd, he⟩ := hf
  have he' : (f : Sphere → Sphere) = fractional a b c d := funext he
  intro i j
  rw [he']
  obtain ⟨A, B, C, D, _, hr, hD⟩ := mobius_charts a b c d hd i j
  rw [hr, hD]
  unfold mobiusLocal
  simp only [div_eq_mul_inv]
  exact ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).mul
    (((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).inv (fun _ hz => hz))

end CriticalFK.P48

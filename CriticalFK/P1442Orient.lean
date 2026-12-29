import CriticalFK.S16DefsConformal
import CriticalFK.P181Triple
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! P1442: a Möbius map of the target keeps the positive orientation, by an isotopy through homeomorphisms.
The matrix is joined to 1 on the complex line through 1 and the matrix, off the zeros of the determinant. -/
noncomputable section
open Set Filter Topology Matrix IGBlueprint
open scoped unitInterval
namespace CriticalFK.P1442

/-- The action of a matrix is the fractional map. -/
theorem act_fractional (a b c d : ℂ) (p : ST2.Sphere) :
    P181.act !![a, b; c, d] p = ST2.fractional a b c d p := by
  induction p using OnePoint.rec with
  | infty =>
    have hv : (![1, 0] : P181.Vec) ≠ 0 := by simp
    have he : P181.toS (![1, 0] : P181.Vec) = OnePoint.infty := by simp [P181.toS]
    rw [← he, P181.act_toS _ hv, he]
    by_cases hc : c = 0 <;>
      simp [P181.toS, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ST2.fractional, hc, pole, pt, div_eq_inv_mul]
  | coe z =>
    have hv : (![z, 1] : P181.Vec) ≠ 0 := by simp
    have he : P181.toS (![z, 1] : P181.Vec) = OnePoint.some z := by simp [P181.toS]
    rw [← he, P181.act_toS _ hv, he]
    by_cases hc : c * z + d = 0 <;>
      simp [P181.toS, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ST2.fractional, hc, pole, pt, div_eq_inv_mul]

/-- An invertible matrix is joined to 1 through invertible matrices. -/
theorem exists_path {a b c d : ℂ} (h : a * d - b * c ≠ 0) : ∃ M : I → P181.Mat, Continuous M ∧
    (∀ t, (M t).det ≠ 0) ∧ M 0 = 1 ∧ M 1 = !![a, b; c, d] := by
  let m : ℂ → P181.Mat := fun s => !![1 - s + s * a, s * b; s * c, 1 - s + s * d]
  let P : Polynomial ℂ := (1 - .X + .X * .C a) * (1 - .X + .X * .C d) - (.X * .C b) * (.X * .C c)
  have hP : ∀ s, P.eval s = (m s).det := fun s => by
    simp [P, m, Matrix.det_fin_two]; ring
  have hP0 : P ≠ 0 := fun e => by
    have h1 := hP 0
    rw [e] at h1
    simp [m, Matrix.det_fin_two] at h1
  have hf : {s | P.IsRoot s}.Finite := Polynomial.finite_setOfPred_isRoot hP0
  have hj := (hf.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).joinedIn 0
    (by change ¬ P.eval 0 = 0; rw [hP]; simp [m, Matrix.det_fin_two]) 1
    (by change ¬ P.eval 1 = 0; rw [hP]; simpa [m, Matrix.det_fin_two] using h)
  obtain ⟨γ, hγ⟩ := hj
  have hm : Continuous m := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    fin_cases i <;> fin_cases j <;> dsimp [m] <;> fun_prop
  refine ⟨fun t => m (γ t), hm.comp γ.continuous, fun t => ?_, ?_, ?_⟩
  · rw [← hP]; exact hγ t
  · change m (γ 0) = 1
    rw [γ.source]; ext i j; fin_cases i <;> fin_cases j <;> simp [m]
  · change m (γ 1) = _
    rw [γ.target]; ext i j; fin_cases i <;> fin_cases j <;> simp [m]

theorem positive_trans {f μ : ST2.Sphere ≃ₜ ST2.Sphere} (hf : S16.PositiveOrientation f)
    (hμ : ST2.IsMobius μ) : S16.PositiveOrientation (f.trans μ) := by
  obtain ⟨H, h0, h1, hh⟩ := hf
  obtain ⟨a, b, c, d, hdet, hm⟩ := hμ
  obtain ⟨M, hc, hd, hM0, hM1⟩ := exists_path hdet
  refine ⟨⟨fun p => P181.act (M p.1) (H p), ?_⟩, fun x => ?_, fun x => ?_, fun t => ?_⟩
  · exact continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (f := fun q : I × ST2.Sphere => (M q.1, H q)) (x := p)
        (P181.act_continuousAt (hd p.1) (H p))
        ((hc.comp continuous_fst).prodMk H.continuous).continuousAt
  · change P181.act (M 0) (H (0, x)) = x
    rw [hM0, P181.act_one, h0]
  · change P181.act (M 1) (H (1, x)) = μ (f x)
    rw [hM1, h1, hm, act_fractional]
  · obtain ⟨g, hg⟩ := hh t
    refine ⟨g.trans (P181.mobius (M t) (hd t)), fun x => ?_⟩
    change P181.act (M t) (H (t, x)) = P181.act (M t) (g x)
    rw [hg]

end CriticalFK.P1442
#print axioms CriticalFK.P1442.positive_trans

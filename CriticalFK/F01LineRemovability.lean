import QLE.StatementCheckCLine

/-! Continuous holomorphic functions extend across finitely many straight seams. -/

noncomputable section
open Set Metric Complex Topology

namespace CriticalFK.F01

theorem holomorphic_across_affine_line {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hc : ContinuousOn f U) {a b : ℂ} (ha : a ≠ 0)
    (hd : ∀ z ∈ U, ((z - b) / a).im ≠ 0 → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f U := by
  intro x hx
  by_cases hline : ((x - b) / a).im = 0
  swap
  · exact (hd x hx hline).differentiableWithinAt
  let A : ℂ → ℂ := fun z => a * z + x
  have hAc : Continuous A := by fun_prop
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hU.preimage hAc) 0 (by simpa [A] using hx)
  have hg : DifferentiableOn ℂ (fun z => f (A z)) (ball 0 ε) := by
    apply QLE.StatementC.Check.holomorphic_across_line (x := 0)
      (hc.comp hAc.continuousOn hb)
    intro z hz hzi
    apply (hd (A z) (hb hz) ?_).comp z
    · fun_prop
    · have he : (A z - b) / a = z + (x - b) / a := by dsimp [A]; field_simp; ring
      simpa only [he, Complex.add_im, hline, add_zero] using hzi
  have hg0 : DifferentiableAt ℂ (fun z => f (A z)) 0 :=
    hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hε))
  have hj : DifferentiableAt ℂ (fun z => (z - x) / a) x := by fun_prop
  have hg' : DifferentiableAt ℂ (fun z => f (A z)) ((x - x) / a) := by simpa using hg0
  have hcomp := hg'.comp x hj
  have he : (fun z => f (A ((z - x) / a))) = f := by
    funext z
    congr 1
    dsimp [A]
    field_simp
    ring
  change DifferentiableAt ℂ (fun z => f (A ((z - x) / a))) x at hcomp
  rw [he] at hcomp
  exact hcomp.differentiableWithinAt

theorem isOpen_off_affine_line (a b : ℂ) : IsOpen {z : ℂ | ((z - b) / a).im ≠ 0} := by
  exact isOpen_ne.preimage (show Continuous (fun z : ℂ => ((z - b) / a).im) by fun_prop)

/-- A finite number of straight seams introduces no obstruction to holomorphicity. -/
theorem holomorphic_across_finite_lines {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i, a i ≠ 0) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, (∀ i ∈ s, ((z - b i) / a i).im ≠ 0) → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f U := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
      intro z hz
      exact (hd z hz (by simp)).differentiableWithinAt
  | @insert i s hi ih =>
      apply holomorphic_across_affine_line hU hc (ha i)
      intro z hz hzi
      let V : Set ℂ := U ∩ {w : ℂ | ((w - b i) / a i).im ≠ 0}
      have hV : IsOpen V := hU.inter (isOpen_off_affine_line (a i) (b i))
      have hdf : DifferentiableOn ℂ f V := by
        apply ih hV (hc.mono inter_subset_left)
        intro w hw hws
        apply hd w hw.1
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hw.2
        · exact hws j hj
      exact hdf.differentiableAt (hV.mem_nhds ⟨hz, hzi⟩)

end CriticalFK.F01

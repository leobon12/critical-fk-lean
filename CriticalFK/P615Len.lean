import CriticalFK.S49Defs
import CriticalFK.P625Geometry
import CriticalFK.P129Mass
import CriticalFK.P65Observables

/-! P615: the critical boundary length of a field with a constant added, for every field (also where the limit does not exist). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P615
open S49

theorem one_pos_r : (0 : ℝ) < 1 := one_pos

theorem shift_back {U : Window} (h : Fld U) (c : ℝ) : shift (shift h c) (-c) = h := by
  ext φ; simp only [MoT.S03F1.shift_eval]; ring

theorem edgeLen_shift {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) (γ : ℝ) (h : Fld U) (c : ℝ) :
    edgeLen γ J (shift h c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • edgeLen γ J h := by
  by_cases H : ∃ ν, QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) ν
  · obtain ⟨ν, hν⟩ := H
    have h1 := MoT.S03A1B.edgeLen_eq hν
    refine QuantumZipper.LocalRule.isVagueLimitOnR_unique hJ.1 (MoT.S03A1B.edgeLen_eq (MoT.S03A1B.vague_smul MoT.S03A1B.edgeSeq_shift h1.1 h1.2.1 h1.2.2)) (MoT.S03A1B.vague_smul MoT.S03A1B.edgeSeq_shift h1.1 h1.2.1 h1.2.2)
  · have H' : ¬ ∃ ν, QuantumZipper.IsVagueLimitOnR J (edgeSeq γ (shift h c)) ν := by
      rintro ⟨ν, hν⟩
      have h1 := MoT.S03A1B.vague_smul (k := Real.exp (γ / 2 * -c)) (μs' := edgeSeq γ h) (fun j => ?_) hν.1 hν.2.1 hν.2.2
      · exact H ⟨_, h1⟩
      · rw [← MoT.S03A1B.edgeSeq_shift, shift_back]
    rw [edgeLen, edgeLen, dite_eq_right H, dite_eq_right H', smul_zero]

theorem limit_shift {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} {μ : Measure ℝ}
    (H : S04.BoundarySequenceLimit J (fun n => S01.nearParameter (S04.boundarySubsequence n)) h μ) (c : ℝ) :
    S04.BoundarySequenceLimit J (fun n => S01.nearParameter (S04.boundarySubsequence n)) (shift h c) (ENNReal.ofReal (Real.exp c) • μ) := by
  refine ⟨by simp [H.1], fun K hK hKJ => ?_, fun f hf hfc hfJ => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (H.2.1 K hK hKJ)
  · have ht : Tendsto (fun n => Real.exp (S01.nearParameter (S04.boundarySubsequence n) / 2 * c)) atTop (𝓝 (Real.exp c)) := by
      have := ((P129.par_tendsto.div_const 2).mul_const c).rexp
      have e : Real.exp (2 / 2 * c) = Real.exp c := by norm_num
      rw [e] at this; exact this
    have e : ∀ n, S04.boundaryBelow (S01.nearParameter (S04.boundarySubsequence n)) J (shift h c) =
        ENNReal.ofReal (Real.exp (S01.nearParameter (S04.boundarySubsequence n) / 2 * c)) •
          S04.boundaryBelow (S01.nearParameter (S04.boundarySubsequence n)) J h := fun n => by
      rw [S04.boundaryBelow, edgeLen_shift hJ, smul_comm]; rfl
    simpa only [e, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] using ht.mul (H.2.2 f hf hfc hfJ)

theorem critical_shift {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) (h : Fld U) (c : ℝ) :
    S04.boundaryCritical U J (shift h c) = ENNReal.ofReal (Real.exp c) • S04.boundaryCritical U J h := by
  by_cases H : ∃ μ, S04.BoundarySequenceLimit J (fun n => S01.nearParameter (S04.boundarySubsequence n)) h μ
  · obtain ⟨μ, hμ⟩ := H
    rw [P129.critical_eq hJ hμ, P129.critical_eq hJ (limit_shift hJ hμ c)]
  · have H' : ¬ ∃ μ, S04.BoundarySequenceLimit J (fun n => S01.nearParameter (S04.boundarySubsequence n)) (shift h c) μ := by
      rintro ⟨μ, hμ⟩
      have := limit_shift hJ hμ (-c)
      rw [shift_back] at this
      exact H ⟨_, this⟩
    rw [S04.boundaryCritical, S04.boundaryCritical, dite_eq_right H, dite_eq_right H', smul_zero]

theorem circleLen_shift {r : ℝ} (hr : r < 1) (h : Fld (ringWin r)) (c : ℝ) :
    circleLen 2 (shift h c) = ENNReal.ofReal (Real.exp c) • circleLen 2 h := by
  have hc : chg 2 (slab r) (fun z => Complex.exp (Complex.I * z)) (shift h c) = shift (chg 2 (slab r) (fun z => Complex.exp (Complex.I * z)) h) c :=
    P65.chg_shift 2 (P625.conf_angle r) h c
  simp only [circleLen, S04.boundaryInitial, ite_true]
  have hs := critical_shift (P625.flat_slab hr) (chg 2 (slab r) (fun z => Complex.exp (Complex.I * z)) h) c
  change S04.boundaryCritical (slab r) (Ioo (-Real.pi) Real.pi) _ = _ • S04.boundaryCritical (slab r) (Ioo (-Real.pi) Real.pi) _ at hs
  rw [hc, hs, Measure.map_smul _ (by fun_prop : Measurable fun x : ℝ => Complex.exp (Complex.I * x)).aemeasurable, smul_comm]

end CriticalFK.P615

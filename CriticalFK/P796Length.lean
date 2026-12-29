import CriticalFK.S49DefsCut
import CriticalFK.P625Geometry
import CriticalFK.P129Mass
import CriticalFK.P65Observables
import CriticalFK.P470Fine
import CriticalFK.P53Shift
import CriticalFK.P104Law

/-! P796: critical length, labels and area of a field with a constant added, for every field
(also where the limits do not exist). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P796
open S49

theorem shift_back {U : Window} (h : Fld U) (c : ℝ) : shift (shift h c) (-c) = h := by
  ext φ; simp only [MoT.S03F1.shift_eval]; ring

theorem edgeLen_shift {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) (γ : ℝ) (h : Fld U) (c : ℝ) :
    edgeLen γ J (shift h c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • edgeLen γ J h := by
  by_cases H : ∃ ν, QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) ν
  · obtain ⟨ν, hν⟩ := H
    have h1 := MoT.S03A1B.edgeLen_eq hν
    have h2 := MoT.S03A1B.vague_smul (MoT.S03A1B.edgeSeq_shift (c := c)) h1.1 h1.2.1 h1.2.2
    exact QuantumZipper.LocalRule.isVagueLimitOnR_unique hJ.1 (MoT.S03A1B.edgeLen_eq h2) h2
  · have H' : ¬ ∃ ν, QuantumZipper.IsVagueLimitOnR J (edgeSeq γ (shift h c)) ν := by
      rintro ⟨ν, hν⟩
      refine H ⟨_, MoT.S03A1B.vague_smul (k := Real.exp (γ / 2 * -c)) (μs' := edgeSeq γ h)
        (fun j => ?_) hν.1 hν.2.1 hν.2.2⟩
      rw [← MoT.S03A1B.edgeSeq_shift, shift_back]
    rw [edgeLen, edgeLen, dite_eq_right H, dite_eq_right H', smul_zero]

theorem limit_shift {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} {μ : Measure ℝ}
    (H : S04.BoundarySequenceLimit J
      (fun n => S01.nearParameter (S04.boundarySubsequence n)) h μ) (c : ℝ) :
    S04.BoundarySequenceLimit J (fun n => S01.nearParameter (S04.boundarySubsequence n))
      (shift h c) (ENNReal.ofReal (Real.exp c) • μ) := by
  refine ⟨by simp [H.1], fun K hK hKJ => ?_, fun f hf hfc hfJ => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (H.2.1 K hK hKJ)
  · have ht : Tendsto (fun n => Real.exp (S01.nearParameter (S04.boundarySubsequence n) / 2 * c))
        atTop (𝓝 (Real.exp c)) := by
      have h2 : Tendsto (fun n => Real.exp
          (S01.nearParameter (S04.boundarySubsequence n) / 2 * c)) atTop (𝓝 (Real.exp (2 / 2 * c))) :=
        ((P129.par_tendsto.div_const 2).mul_const c).rexp
      rwa [div_self two_ne_zero, one_mul] at h2
    have e : ∀ n, S04.boundaryBelow (S01.nearParameter (S04.boundarySubsequence n)) J (shift h c) =
        ENNReal.ofReal (Real.exp (S01.nearParameter (S04.boundarySubsequence n) / 2 * c)) •
          S04.boundaryBelow (S01.nearParameter (S04.boundarySubsequence n)) J h := fun n => by
      rw [S04.boundaryBelow, edgeLen_shift hJ, smul_comm]; rfl
    simpa only [e, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      smul_eq_mul] using ht.mul (H.2.2 f hf hfc hfJ)

theorem critical_shift {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) (h : Fld U) (c : ℝ) :
    S04.boundaryCritical U J (shift h c) =
      ENNReal.ofReal (Real.exp c) • S04.boundaryCritical U J h := by
  by_cases H : ∃ μ, S04.BoundarySequenceLimit J
      (fun n => S01.nearParameter (S04.boundarySubsequence n)) h μ
  · obtain ⟨μ, hμ⟩ := H
    rw [P129.critical_eq hJ hμ, P129.critical_eq hJ (limit_shift hJ hμ c)]
  · have H' : ¬ ∃ μ, S04.BoundarySequenceLimit J
        (fun n => S01.nearParameter (S04.boundarySubsequence n)) (shift h c) μ := by
      rintro ⟨μ, hμ⟩
      have := limit_shift hJ hμ (-c)
      rw [shift_back] at this
      exact H ⟨_, this⟩
    rw [S04.boundaryCritical, S04.boundaryCritical, dite_eq_right H, dite_eq_right H', smul_zero]

theorem circleLen_shift {r : ℝ} (hr : r < 1) (h : Fld (ringWin r)) (c : ℝ) :
    circleLen 2 (shift h c) = ENNReal.ofReal (Real.exp c) • circleLen 2 h := by
  have hc : chg 2 (slab r) (fun z => Complex.exp (Complex.I * z)) (shift h c) =
      shift (chg 2 (slab r) (fun z => Complex.exp (Complex.I * z)) h) c :=
    P65.chg_shift 2 (P625.conf_angle r) h c
  have hs := critical_shift (P625.flat_slab hr)
    (chg 2 (slab r) (fun z => Complex.exp (Complex.I * z)) h) c
  have hm : Measurable (fun x : ℝ => Complex.exp (Complex.I * x)) := by fun_prop
  simp only [circleLen, S04.boundaryInitial, ite_true]
  rw [hc]
  refine (congrArg (fun μ : Measure ℝ => ENNReal.ofReal (S04.boundaryScale 2) •
    μ.map (fun x : ℝ => Complex.exp (Complex.I * x))) hs).trans ?_
  rw [Measure.map_smul _ hm.aemeasurable, smul_comm]
  rfl

theorem perim_shift {r : ℝ} (hr : r < 1) (h : Fld (ringWin r)) (c : ℝ) :
    perim 2 (shift h c) = ENNReal.ofReal (Real.exp c) * perim 2 h := by
  rw [perim, circleLen_shift hr]; rfl

theorem label_shift {r : ℝ} (hr : r < 1) (h : Fld (ringWin r)) (c t : ℝ) :
    label 2 (shift h c) t = label 2 h t := by
  rw [label, circleLen_shift hr]
  exact P104.label_smul (ENNReal.ofReal_pos.2 (Real.exp_pos c)).ne' ENNReal.ofReal_ne_top _ _ _

theorem area_shift {U : Window} (h : Fld U) (c : ℝ) :
    S41.area 2 (shift h c) = ENNReal.ofReal (Real.exp (2 * c)) • S41.area 2 h := by
  simp only [S41.area, ite_true]; exact P53.criticalChaos_shift h c

theorem mass_shift {U : Window} (h : Fld U) (c : ℝ) :
    S49.mass 2 (shift h c) = ENNReal.ofReal (Real.exp (2 * c)) * S49.mass 2 h := by
  rw [S49.mass, area_shift]; rfl

end CriticalFK.P796

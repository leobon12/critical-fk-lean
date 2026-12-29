import CriticalFK.P890Outline
import CriticalFK.P230Law

/-! Finite-depth and area exhaustion, followed by constant-shift transport. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P890
open S49 ST3 P719

def Good (P : PField → Loop → Prop) (y : Core) : Prop :=
  ∀ i : Occurrence y.2, Eligible y i → P y.1 (occurrenceLoop i)

theorem window_parameters (k j : ℕ) :
    0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) < (j : ℝ) + 2 := by
  have h : 1 / ((k : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact ⟨by positivity, h.trans_lt (by linarith [Nat.cast_nonneg (α := ℝ) j])⟩

theorem good_of_windows (marks : E1_marks) (geo : CoreGeometry)
    (P : PField → Loop → Prop) {l : ℝ} (hl : 0 < l)
    (hz : ∀ n k j : ℕ, badMass P n (1 / ((k : ℝ) + 1)) ((j : ℝ) + 2) l = 0) :
    ∀ᵐ y ∂coreLaw l, Good P y := by
  haveI := (marks l hl).1
  have hbad : ∀ᵐ y ∂coreLaw l, ∀ n k j : ℕ,
      y ∉ failure P n (1 / ((k : ℝ) + 1)) ((j : ℝ) + 2) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun k => ae_all_iff.2 fun j =>
      measure_eq_zero_iff_ae_notMem.1 (hz n k j)
  have hm : ∀ᵐ y ∂coreLaw l, mass 2 y.1 < ⊤ :=
    Measure.quasiMeasurePreserving_fst.ae ((marks l hl).2.1.mono fun _ h => h.2.2)
  filter_upwards [hbad, hm, geo l hl] with y hy hmass hgeo
  intro i hi
  by_contra hp
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hgeo i hi).1
  have hf : loopArea y (occurrenceLoop i) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (subset_univ _)) hmass).ne
  have ha : 0 < (loopArea y (occurrenceLoop i)).toReal :=
    ENNReal.toReal_pos (hgeo i hi).2.ne' hf
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt ha
  obtain ⟨j, hj⟩ := exists_nat_gt (mass 2 y.1).toReal
  apply hy n k j
  refine ⟨?_, i, hi, ?_, ?_, hp⟩
  · rw [← ENNReal.ofReal_toReal hmass.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · exact hn.ge
  · rw [← ENNReal.ofReal_toReal hf]
    exact ENNReal.ofReal_le_ofReal hk.le

def shiftEquiv (c : ℝ) : Core ≃ᵐ Core where
  toFun y := (IGBlueprint.shift y.1 c, y.2)
  invFun y := (IGBlueprint.shift y.1 (-c), y.2)
  left_inv y := Prod.ext (P603.shift_back y.1 c) rfl
  right_inv y := Prod.ext (by simpa only [neg_neg] using P603.shift_back y.1 (-c)) rfl
  measurable_toFun := ((P230.measurable_shift_const c).comp measurable_fst).prodMk measurable_snd
  measurable_invFun := ((P230.measurable_shift_const (-c)).comp measurable_fst).prodMk measurable_snd

theorem core_scale (marks : E1_marks) {l s : ℝ} (hl : 0 < l) (hs : 0 < s) :
    coreLaw (s * l) = ENNReal.ofReal (s ^ 2) •
      (coreLaw l).map (shiftEquiv (Real.log s)) := by
  haveI := (marks l hl).1
  have e : (coreLaw l).map (shiftEquiv (Real.log s)) =
      ((discLaw 2 l).map fun h => IGBlueprint.shift h (Real.log s)).prod nest := by
    have hm := Measure.map_prod_map (discLaw 2 l) nest
      (P230.measurable_shift_const (U := pWin) (Real.log s)) measurable_id
    rw [Measure.map_id] at hm
    rw [hm]
    rfl
  rw [e, coreLaw, (marks l hl).2.2.2.2.1 s hs, Measure.prod_smul_left]

theorem good_shift {P : PField → Loop → Prop} (reg : FailureRegular P)
    {y : Core} (hy : Good P y) (c : ℝ) : Good P (shiftEquiv c y) := by
  intro i hi
  exact (reg.shift y.1 (occurrenceLoop i) hi.1 hi.2.1 hi.2.2 c).2 (hy i hi)

theorem all_perimeters (marks : E1_marks) (P : PField → Loop → Prop)
    (reg : FailureRegular P) {l₀ : ℝ} (hl₀ : 0 < l₀)
    (hgood : ∀ᵐ y ∂coreLaw l₀, Good P y) : P626.DiskAE P := by
  intro l hl
  have hs : 0 < l / l₀ := div_pos hl hl₀
  have he := core_scale marks hl₀ hs
  rw [div_mul_cancel₀ l hl₀.ne'] at he
  change ∀ᵐ y ∂coreLaw l, ∀ i : Occurrence y.2,
    (occurrenceLoop i).IsSimple → (occurrenceLoop i).trace ⊆ pt '' points pWin →
      S08.surroundsZero (occurrenceLoop i) → P y.1 (occurrenceLoop i)
  have hh : ∀ᵐ y ∂coreLaw l, Good P y := by
    rw [he]
    apply Measure.ae_smul_measure
    exact (shiftEquiv (Real.log (l / l₀))).measurableEmbedding.ae_map_iff.2
      (hgood.mono fun y hy => good_shift reg hy _)
  exact hh.mono fun y hy i hs hsub h0 => hy i ⟨hs, hsub, h0⟩

theorem exhaustion_of : Exhaustion := by
  intro marks geo P reg hz
  have hall : ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), ∀ n k j : ℕ,
      badMass P n (1 / ((k : ℝ) + 1)) ((j : ℝ) + 2) l = 0 :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun k => ae_all_iff.2 fun j =>
      hz n _ _ (window_parameters k j).1 (window_parameters k j).2
  obtain ⟨l, hl, hzero⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioi (0 : ℝ)) ≠ 0 by simp) hall
  exact all_perimeters marks P reg hl (good_of_windows marks geo P hl hzero)

end CriticalFK.P890

#print axioms CriticalFK.P890.exhaustion_of

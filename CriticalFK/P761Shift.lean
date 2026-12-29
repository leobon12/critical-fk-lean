import CriticalFK.P621PairDefs
import CriticalFK.P601Reroot
import CriticalFK.P601Scaling
import CriticalFK.P129Mass
import CriticalFK.P65Observables
import CriticalFK.P53Shift
import CriticalFK.P104Law

/-! P761: a constant added to the field of a core and to its disk keeps the relation `SideOf 1`.
The lemmas on the critical boundary length hold for every field, also where the limit does not exist. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P761
open S49 P621
open ST3 (LoopCollection)

theorem shift_back {U : Window} (h : Fld U) (c : ℝ) : shift (shift h c) (-c) = h := by
  rw [P130.shift_shift, add_neg_cancel, P130.shift_zero]

theorem edgeLen_shift {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) (γ : ℝ) (h : Fld U) (c : ℝ) :
    edgeLen γ J (shift h c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • edgeLen γ J h := by
  by_cases H : ∃ ν, QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) ν
  · obtain ⟨ν, hν⟩ := H
    have h1 := S03A1B.edgeLen_eq hν
    refine QuantumZipper.LocalRule.isVagueLimitOnR_unique hJ.1
      (S03A1B.edgeLen_eq (S03A1B.vague_smul S03A1B.edgeSeq_shift h1.1 h1.2.1 h1.2.2))
      (S03A1B.vague_smul S03A1B.edgeSeq_shift h1.1 h1.2.1 h1.2.2)
  · have H' : ¬ ∃ ν, QuantumZipper.IsVagueLimitOnR J (edgeSeq γ (shift h c)) ν := by
      rintro ⟨ν, hν⟩
      have h1 := S03A1B.vague_smul (k := Real.exp (γ / 2 * -c)) (μs' := edgeSeq γ h)
        (fun j => ?_) hν.1 hν.2.1 hν.2.2
      · exact H ⟨_, h1⟩
      · rw [← S03A1B.edgeSeq_shift, shift_back]
    rw [edgeLen, edgeLen, dite_eq_right H, dite_eq_right H', smul_zero]

theorem limit_shift {U : Window} {J : Set ℝ} (hJ : FlatEdge U J) {h : Fld U} {μ : Measure ℝ}
    (H : S04.BoundarySequenceLimit J (fun n => S01.nearParameter (S04.boundarySubsequence n)) h μ)
    (c : ℝ) : S04.BoundarySequenceLimit J (fun n => S01.nearParameter (S04.boundarySubsequence n))
      (shift h c) (ENNReal.ofReal (Real.exp c) • μ) := by
  refine ⟨by simp [H.1], fun K hK hKJ => ?_, fun f hf hfc hfJ => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (H.2.1 K hK hKJ)
  · have ht : Tendsto (fun n => Real.exp (S01.nearParameter (S04.boundarySubsequence n) / 2 * c))
        atTop (𝓝 (Real.exp c)) := by
      have := ((P129.par_tendsto.div_const 2).mul_const c).rexp
      have e : Real.exp (2 / 2 * c) = Real.exp c := by norm_num
      rwa [e] at this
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

theorem circleLen_shift (h : PField) (c : ℝ) :
    circleLen 2 (shift h c) = ENNReal.ofReal (Real.exp c) • circleLen 2 h := by
  have hc : chg 2 (slab 0) (fun z => Complex.exp (Complex.I * z)) (shift h c) =
      shift (chg 2 (slab 0) (fun z => Complex.exp (Complex.I * z)) h) c :=
    P65.chg_shift 2 (P625.conf_angle 0) h c
  have hs := critical_shift (P625.flat_slab zero_lt_one)
    (chg 2 (slab 0) (fun z => Complex.exp (Complex.I * z)) h) c
  have hm : Measurable fun x : ℝ => Complex.exp (Complex.I * x) := by fun_prop
  simp only [circleLen, S04.boundaryInitial, ite_true]
  change S04.boundaryCritical (slab 0) (Ioo (-Real.pi) Real.pi) _ =
    _ • S04.boundaryCritical (slab 0) (Ioo (-Real.pi) Real.pi) _ at hs
  rw [hc, hs, Measure.map_smul _ hm.aemeasurable, smul_comm]

theorem label_shift (h : PField) (c t : ℝ) : label 2 (shift h c) t = label 2 h t := by
  rw [label, circleLen_shift]
  exact P104.label_smul (ENNReal.ofReal_pos.2 (Real.exp_pos c)).ne' ENNReal.ofReal_ne_top _ _ _

theorem area_shift (h : PField) (c : ℝ) :
    S41.area 2 (shift h c) = ENNReal.ofReal (Real.exp (2 * c)) • S41.area 2 h := by
  simp only [S41.area, ite_true]; exact P53.criticalChaos_shift h c

theorem label_unit (h : PField) (t : ℝ) : ‖label 2 h t‖ = 1 :=
  P91.label_mem _ (x := 1) (show ‖(1 : ℂ)‖ = 1 from norm_one) t

theorem moveRoot_shift (h : PField) (c t : ℝ) :
    moveRoot 2 t (shift h c) = shift (moveRoot 2 t h) c := by
  unfold moveRoot
  simp only [label_shift]
  exact S08J.chg_shift (P603.conf_rot (label_unit h t)) h c

theorem discOf_resc (d : S04.DiskState) {z : ℂ} (hz : ‖z‖ < 1) (c : ℝ) :
    discOf 2 (P230.resc c d, z) = shift (discOf 2 (d, z)) c :=
  S08J.chg_shift (P601.conf_discChart ⟨z, hz⟩) d.1 c

/-- A core with a constant added. -/
def up (c : ℝ) (I : Core) : Core := (shift I.1 c, I.2)

theorem up_up (a b : ℝ) (I : Core) : up a (up b I) = up (b + a) I :=
  Prod.ext (P130.shift_shift _ _ _) rfl

theorem up_zero (I : Core) : up 0 I = I := Prod.ext (P130.shift_zero _) rfl

theorem resc_area (c : ℝ) (d : S04.DiskState) : ((P230.resc c d).2.1 : Measure ℂ) =
    ENNReal.ofReal (Real.exp (2 * c)) • (d.2.1 : Measure ℂ) := FiniteMeasure.toMeasure_smul _ _

theorem resc_len (c : ℝ) (d : S04.DiskState) : ((P230.resc c d).2.2 : Measure ℂ) =
    ENNReal.ofReal (Real.exp c) • (d.2.2 : Measure ℂ) := FiniteMeasure.toMeasure_smul _ _

theorem diskArea_resc (c : ℝ) (d : S04.DiskState) :
    S08.diskArea (P230.resc c d) = Real.exp (2 * c) * S08.diskArea d := by
  rw [S08.diskArea, resc_area, measureReal_def, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rfl

theorem measurable_sideMap (z w : ℂ) : Measurable fun v : ℂ => rootMap z (v / w) :=
  P601.measurable_rootMap.comp (measurable_const.prodMk (measurable_id.div_const w))

/-- The relation between a side and its disk does not see a common constant. -/
theorem side_up {I : Core} {d : S04.DiskState} {Δ : LoopCollection} {z : ℂ} {u : ℝ}
    (H : SideOf 1 I d Δ z u) (c : ℝ) : SideOf 1 (up c I) (P230.resc c d) Δ z u where
  mem := H.mem
  state := by
    change P230.resc c d = S04.diskState 2 (shift d.1 c)
    rw [P230.diskState_shift, ← H.state]
  field := by
    change discOf 2 (P230.resc c d, z) = shift (moveRoot 2 u (shift I.1 c)) _
    rw [discOf_resc d H.mem, H.field, moveRoot_shift, P130.shift_shift, P130.shift_shift, add_comm]
  area := by
    change _ = _ • (S41.area 2 (shift I.1 c)).map
      (fun v => rootMap z (v / label 2 (shift I.1 c) u))
    rw [resc_area, H.area, area_shift, label_shift,
      Measure.map_smul _ (measurable_sideMap _ _).aemeasurable, smul_comm]
  len := by
    change _ = _ • (circleLen 2 (shift I.1 c)).map
      (fun v => rootMap z (v / label 2 (shift I.1 c) u))
    rw [resc_len, H.len, circleLen_shift, label_shift,
      Measure.map_smul _ (measurable_sideMap _ _).aemeasurable, smul_comm]
  loops := by
    change LoopsThrough (fun v => rootMap z (v / label 2 (shift I.1 c) u)) _ _ _ _
    rw [label_shift]
    exact H.loops

theorem side_mass {I : Core} {d : S04.DiskState} {Δ : LoopCollection} {z : ℂ} {u : ℝ}
    (H : SideOf 1 I d Δ z u) : S08.diskArea d = (mass 2 I.1).toReal := by
  rw [S08.diskArea, H.area, measureReal_def, inv_one, ENNReal.ofReal_one, one_smul,
    Measure.map_apply (measurable_sideMap _ _) MeasurableSet.univ, preimage_univ]
  rfl

#print axioms side_up
end CriticalFK.P761

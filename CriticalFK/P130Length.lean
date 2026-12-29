import CriticalFK.P130Field
import CriticalFK.P130Geom
import CriticalFK.P91Marking
import CriticalFK.S04StatementsBulk

/-! P130: the length of the strip under constant shifts, for every field; the length of the disk
field is finite and charges every interval of both sides, for a random perimeter. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P130
open CriticalFK.S04

theorem shift_shift {U : Window} (h : Fld U) (a b : ℝ) :
    IGBlueprint.shift (IGBlueprint.shift h a) b = IGBlueprint.shift h (a + b) :=
  Lib.N25_2.fld_ext fun φ => by rw [S03F1.shift_eval, S03F1.shift_eval, S03F1.shift_eval]; ring

theorem shift_zero {U : Window} (h : Fld U) : IGBlueprint.shift h 0 = h :=
  Lib.N25_2.fld_ext fun φ => by rw [S03F1.shift_eval]; ring

theorem below_shift (γ : ℝ) (h : HField) (c : ℝ) : boundaryBelow γ {0}ᶜ (IGBlueprint.shift h c) =
    ENNReal.ofReal (Real.exp (γ / 2 * c)) • boundaryBelow γ {0}ᶜ h := by
  have e : ∀ g : HField, edgeLen γ {0}ᶜ g = qLen γ g := fun g => edgeLen_half _ _ _
  unfold boundaryBelow
  rw [e, e, smul_comm]
  congr 1
  ext A _
  rw [S15A4.qLen_shift]; rfl

theorem limit_shift {h : HField} {μ : Measure ℝ} (c : ℝ)
    (H : BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (boundarySubsequence n)) h μ)
    (ha : Tendsto (fun n => S01.nearParameter (boundarySubsequence n)) atTop (𝓝 2)) :
    BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (boundarySubsequence n)) (IGBlueprint.shift h c)
      (ENNReal.ofReal (Real.exp c) • μ) := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨by rw [Measure.smul_apply, h1, smul_zero], fun K hK hKI => ?_, fun f hf hc hs => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h2 K hK hKI)
  · simp only [below_shift, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    refine Tendsto.mul ?_ (h3 f hf hc hs)
    refine (Real.continuous_exp.tendsto _).comp ?_
    have := (ha.div_const 2).mul_const c
    simpa using this

theorem sub_tendsto : Tendsto (fun n => S01.nearParameter (boundarySubsequence n)) atTop (𝓝 2) := by
  have h1 : StrictMono boundarySubsequence := by
    unfold boundarySubsequence
    split_ifs with h
    · exact h.choose_spec.1
    · exact strictMono_id
  have h2 : Tendsto S01.nearParameter atTop (𝓝 2) := by
    unfold S01.nearParameter
    have := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h3 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat 2).2 this
      simpa using this
    simpa using h3.const_sub 2
  exact h2.comp h1.tendsto_atTop

theorem critical_eq {h : HField} {μ : Measure ℝ}
    (H : BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (boundarySubsequence n)) h μ) :
    boundaryCritical hWin {0}ᶜ h = μ := by
  have hex : ∃ μ, BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (boundarySubsequence n)) h μ := ⟨μ, H⟩
  unfold boundaryCritical
  rw [dite_eq_left hex]
  exact QuantumZipper.LocalRule.isVagueLimitOnR_unique isOpen_compl_singleton hex.choose_spec H

theorem critical_shift (h : HField) (c : ℝ) : boundaryCritical hWin {0}ᶜ (IGBlueprint.shift h c) =
    ENNReal.ofReal (Real.exp c) • boundaryCritical hWin {0}ᶜ h := by
  by_cases H : ∃ μ, BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (boundarySubsequence n)) h μ
  · obtain ⟨μ, hμ⟩ := H
    rw [critical_eq hμ, critical_eq (limit_shift c hμ sub_tendsto)]
  · have H' : ¬∃ μ, BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (boundarySubsequence n))
        (IGBlueprint.shift h c) μ := by
      rintro ⟨μ, hμ⟩
      have := limit_shift (-c) hμ sub_tendsto
      rw [shift_shift, add_neg_cancel, shift_zero] at this
      exact H ⟨_, this⟩
    unfold boundaryCritical
    rw [dite_eq_right H, dite_eq_right H', smul_zero]

/-- The rule for constants, for every field and every parameter. -/
theorem initial_shift (γ : ℝ) (h : StripField) (c : ℝ) :
    stripLengthInitial γ (IGBlueprint.shift h c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • stripLengthInitial γ h := by
  by_cases hγ : γ = 2
  · subst hγ
    simp only [stripLengthInitial, ite_eq_left, stripBoundaryCritical]
    rw [S08J.chg_shift S06P9.conf_log, critical_shift, Measure.map_smul _ P90.measurable_stripBoundary.aemeasurable]
    norm_num
  · have e : qLen γ (chg γ hWin Complex.log (IGBlueprint.shift h c)) =
        ENNReal.ofReal (Real.exp (γ / 2 * c)) • qLen γ (chg γ hWin Complex.log h) := by
      ext A _
      rw [S08J.chg_shift S06P9.conf_log, S15A4.qLen_shift]; rfl
    simp only [stripLengthInitial, ite_eq_right hγ, stripBoundaryBelow, stripRawBoundary]
    rw [e, Measure.map_smul _ P90.measurable_stripBoundary.aemeasurable, smul_comm]

theorem disk_len (γ s t : ℝ) (ω : StripNoise) : ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧
    stripLength γ (S04.diskField γ t ω) = κ • stripLength γ (S04.diskField γ s ω) := by
  refine ⟨ENNReal.ofReal (Real.exp (γ / 2 * (perimeterShift γ (t / boundaryScale γ) (shapePerimeter γ ω) -
    perimeterShift γ (s / boundaryScale γ) (shapePerimeter γ ω)))),
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top, ?_⟩
  unfold stripLength
  rw [smul_comm, ← initial_shift]
  congr 2
  unfold S04.diskField
  rw [shift_shift]
  congr 1
  ring

/-- The two sides. -/
def side (u : Bool) : ℝ := if u then Real.pi else 0

/-- Finite, and positive on the intervals of both sides. -/
def GoodLen (M : Measure ℂ) : Prop :=
  M univ < ⊤ ∧ ∀ (u : Bool) (a b : ℝ), a < b → 0 < M {z | z.im = side u ∧ a < z.re ∧ z.re < b}

theorem GoodLen.smul {M : Measure ℂ} (h : GoodLen M) {κ : ℝ≥0∞} (h0 : κ ≠ 0) (ht : κ ≠ ⊤) : GoodLen (κ • M) := by
  refine ⟨?_, fun u a b hab => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ht.lt_top h.1
  · rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_pos h0 (h.2 u a b hab).ne'

/-- The strip measures live on the two sides. -/
theorem side_supp (γ : ℝ) (h : StripField) : stripLength γ h {z | z.im = 0 ∨ z.im = Real.pi}ᶜ = 0 := by
  have hm : MeasurableSet {z : ℂ | z.im = 0 ∨ z.im = Real.pi}ᶜ :=
    ((measurableSet_eq_fun Complex.measurable_im measurable_const).union
      (measurableSet_eq_fun Complex.measurable_im measurable_const)).compl
  have hb : ∀ x, (stripBoundary x).im = 0 ∨ (stripBoundary x).im = Real.pi := by
    intro x; unfold stripBoundary
    split_ifs <;> simp
  have h0 : ∀ ν : Measure ℝ, ν.map stripBoundary {z | z.im = 0 ∨ z.im = Real.pi}ᶜ = 0 := fun ν => by
    rw [Measure.map_apply P90.measurable_stripBoundary hm]
    have : stripBoundary ⁻¹' {z | z.im = 0 ∨ z.im = Real.pi}ᶜ = ∅ :=
      eq_empty_of_forall_notMem fun x hx => hx (hb x)
    rw [this, measure_empty]
  unfold stripLength stripLengthInitial
  rw [Measure.smul_apply]
  split_ifs
  · rw [stripBoundaryCritical, h0, smul_zero]
  · rw [stripBoundaryBelow, Measure.smul_apply, stripRawBoundary, h0, smul_zero, smul_zero]

/-- The open set of the plane which cuts an interval of one side out of the circle. -/
def cut (u : Bool) (a b : ℝ) : Set ℂ :=
  {w | w ≠ 1} ∩ uncayley ⁻¹' {v | if u then -Real.exp b < v.re ∧ v.re < -Real.exp a else Real.exp a < v.re ∧ v.re < Real.exp b}

theorem cut_open (u : Bool) (a b : ℝ) : IsOpen (cut u a b) := by
  refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_ne ?_
  · unfold uncayley
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => sub_ne_zero.2 (Ne.symm hw)
  · cases u
    · simp only [Bool.false_eq_true, ite_false]
      exact (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    · simp only [ite_true]
      exact (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

theorem exp_side {z : ℂ} (hz : z.im = 0 ∨ z.im = Real.pi) :
    Complex.exp z = (((if z.im = 0 then 1 else -1) * Real.exp z.re : ℝ) : ℂ) := by
  have hp := Real.pi_pos.ne'
  apply Complex.ext
  · rw [Complex.exp_re]
    rcases hz with h | h <;> simp [h, hp, -Complex.ofReal_exp]
  · rw [Complex.exp_im]
    rcases hz with h | h <;> simp [h]

theorem uncayley_compactify {z : ℂ} (hz : z.im = 0 ∨ z.im = Real.pi) :
    compactify z ≠ 1 ∧ ‖compactify z‖ = 1 ∧ uncayley (compactify z) = Complex.exp z := by
  unfold compactify
  rw [exp_side hz]
  set x : ℝ := (if z.im = 0 then 1 else -1) * Real.exp z.re
  have h0 : (x : ℂ) + Complex.I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have h1 : S04.cayley x ≠ 1 := by
    unfold S04.cayley
    rw [Ne, div_eq_one_iff_eq h0]
    intro h; have := congrArg Complex.im h; simp at this; norm_num at this
  refine ⟨h1, ?_, ?_⟩
  · unfold S04.cayley
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h0)]
    rw [Complex.norm_def, Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply]
  · unfold uncayley S04.cayley at *
    have h2 : (1 : ℂ) - (x - Complex.I) / (x + Complex.I) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    rw [div_eq_iff h2]
    field_simp
    ring

theorem good_of_circle {γ s : ℝ} (hs : 0 < s) {h : StripField}
    (H : CircleLength ((finiteVersion ((stripLength γ h).map compactify) : FiniteMeasure ℂ) : Measure ℂ) s) :
    GoodLen (stripLength γ h) := by
  set M := stripLength γ h
  have hfin : IsFiniteMeasure (M.map compactify) := by
    by_contra hc
    have h1 := H.2.1
    have e0 : finiteVersion (M.map compactify) = 0 := dif_neg hc
    rw [e0] at h1
    have h3 := ENNReal.ofReal_pos.2 hs
    rw [← h1] at h3
    simp at h3
  have e : ((finiteVersion (M.map compactify) : FiniteMeasure ℂ) : Measure ℂ) = M.map compactify := by
    
    have e0 : finiteVersion (M.map compactify) = ⟨M.map compactify, hfin⟩ := dif_pos hfin
    rw [e0]; rfl
  rw [e] at H
  have hm := P91.measurable_compactify
  refine ⟨?_, fun u a b hab => ?_⟩
  · have := hfin.measure_univ_lt_top
    rwa [Measure.map_apply hm MeasurableSet.univ, preimage_univ] at this
  · have hne : (cut u a b ∩ boundaryCircle).Nonempty := by
      refine ⟨compactify ⟨(a + b) / 2, side u⟩, ?_, ?_⟩
      · obtain ⟨h1, -, h3⟩ := uncayley_compactify (z := ⟨(a + b) / 2, side u⟩) (by cases u <;> simp [side])
        refine ⟨h1, ?_⟩
        rw [mem_preimage, h3, exp_side (by cases u <;> simp [side])]
        have l1 := Real.exp_lt_exp.2 (show a < (a + b) / 2 by linarith)
        have l2 := Real.exp_lt_exp.2 (show (a + b) / 2 < b by linarith)
        cases u <;> simp [side, Real.pi_pos.ne', l1, l2, -Real.exp_lt_exp, -Complex.ofReal_exp]
      · exact (uncayley_compactify (z := ⟨(a + b) / 2, side u⟩) (by cases u <;> simp [side])).2.1
    have hpos := H.2.2.2 _ (cut_open u a b) hne
    rw [Measure.map_apply hm (cut_open u a b).measurableSet] at hpos
    refine hpos.trans_le ?_
    have hsub : compactify ⁻¹' cut u a b ⊆ {z | z.im = side u ∧ a < z.re ∧ z.re < b} ∪ {z | z.im = 0 ∨ z.im = Real.pi}ᶜ := by
      intro z hz
      by_cases hz' : z.im = 0 ∨ z.im = Real.pi
      · left
        have h3 := (uncayley_compactify hz').2.2
        have h4 := hz.2
        rw [mem_preimage, h3, exp_side hz'] at h4
        have p1 := Real.exp_pos z.re
        have p2 := Real.exp_pos a
        have hp := Real.pi_pos.ne'
        cases u <;> rcases hz' with h | h <;> simp [h, side, hp, hp.symm, -Complex.ofReal_exp] at h4 ⊢ <;>
          first
          | exact h4
          | exact ⟨h4.2, h4.1⟩
          | linarith [h4.1, h4.2, Real.exp_pos b]
      · right; exact hz'
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (le_of_eq ?_))
    rw [side_supp, add_zero]

end CriticalFK.P130

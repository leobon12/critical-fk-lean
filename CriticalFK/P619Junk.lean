import CriticalFK.S49Statements3

/-! P619: `S08.lateralLength` and `S08.seamLength` are one constant which depends on nothing: the chart passes through the point 0, where the
field on `ℂ \ {0}` is not defined, so no field satisfies the pull-back rule and `Classical.epsilon` returns a fixed junk field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P619
open S08

/-- No field satisfies the pull-back rule if the chart takes a value outside the window of the source. -/
theorem no_pull {U V : Window} {f : ℂ → ℂ} {g : ℂ → ℝ} {z₀ : ℂ} (hz : z₀ ∈ points V) (hf : f z₀ ∉ points U)
    (h : Fld U) (k : Fld V) : ¬ PullAdd f g h k := by
  intro H
  obtain ⟨φ, h1, h2, h3, -, h5⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (V.isOpen.mem_nhds hz)
  obtain ⟨ψ, -, h6, -⟩ := H ⟨φ, h3, h2, h1⟩
  have h7 : ψ (f z₀) = 0 := by
    by_contra hne
    exact hf (ψ.tsupport_subset (subset_tsupport _ (Function.mem_support.2 hne)))
  have h8 := h6 z₀ hz
  rw [h7, zero_mul] at h8
  exact one_ne_zero (h5.symm.trans h8.symm)

/-- So the pulled back field is the same for all charts and fields of this kind. -/
theorem pull_junk {U U' V : Window} {f f' : ℂ → ℂ} {g g' : ℂ → ℝ} {z₀ : ℂ} (hz : z₀ ∈ points V) (hf : f z₀ ∉ points U)
    (hf' : f' z₀ ∉ points U') (h : Fld U) (h' : Fld U') : pullAdd V f g h = pullAdd V f' g' h' := by
  unfold pullAdd
  congr 1
  funext k
  exact propext ⟨fun H => (no_pull hz hf h k H).elim, fun H => (no_pull hz hf' h' k H).elim⟩

/-- The point of the strip which the chart sends to 0. -/
def mid : ℂ := (Real.pi / 2 : ℝ) * Complex.I

theorem mid_mem : mid ∈ points quantumStrip := by
  show mid ∈ interior stripArea
  have : IsOpen {z : ℂ | 0 < z.im ∧ z.im < Real.pi} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)
  refine interior_maximal (s := stripArea) (t := {z : ℂ | 0 < z.im ∧ z.im < Real.pi}) (fun z hz => hz) this ?_
  constructor <;> simp [mid] <;> linarith [Real.pi_pos]

theorem mid_zero : S04.compactify mid = 0 := by
  have : Complex.exp mid = Complex.I := by
    rw [mid, show ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  simp [S04.compactify, S04.cayley, this]

theorem zero_nmem : (0 : ℂ) ∉ points deletedPlane := fun h => (interior_subset h : (0 : ℂ) ∈ ({0} : Set ℂ)ᶜ) rfl

/-- **The seam length and the lateral length are equal to one number, for all heights, fields and loops.** -/
theorem length_junk (t : ℝ) (ω ω' : S01.ShapeSample) (a a' : ChainShape) (h : openExtension a.1 0 = 0) (h' : openExtension a'.1 0 = 0) :
    seamLength 2 t ω a = lateralLength 2 ω' a' := by
  unfold seamLength lateralLength
  have : ∀ (X X' : S01.CylinderField), chg 2 quantumStrip (fun z => (Real.exp t : ℂ) * openExtension a.1 (S04.compactify z)) X =
      chg 2 quantumStrip (fun z => openExtension a'.1 (S04.compactify z)) X' := fun X X' =>
    pull_junk mid_mem (by simp only [mid_zero, h, mul_zero]; exact zero_nmem) (by simp only [mid_zero, h']; exact zero_nmem) X X'
  exact congrArg (fun k => ((S04.stripLength 2 k) univ).toReal) (this _ _)

/-- All shapes of loops are centred at 0. -/
theorem normalized_zero (η : ST3.Loop) : openExtension (normalizedMap η) 0 = 0 := by
  have h0 : openExtension (interiorMap η) 0 = 0 := by
    unfold interiorMap
    split_ifs with h
    · exact h.choose_spec.2.2.2.1
    · simp [openExtension]
  have e : ∀ f : InteriorMap, openExtension f 0 = f ⟨0, by simp⟩ := fun f => by simp [openExtension]
  rw [e] at h0 ⊢
  simp [normalizedMap, h0]

end CriticalFK.P619

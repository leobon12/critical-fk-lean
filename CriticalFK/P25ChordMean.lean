import IGBlueprint.Lib.N63_3FinLnd
import IGBlueprint.Lib.N5_3FinChar
import CriticalFK.P25L2

/-! P25, existence: the mean of the field in the pockets of a level line at `κ = 4`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N4_5J (PointMean)
open InteractingSLE (IsBoundedHarmonicExtension)
open scoped ENNReal
namespace CriticalFK.P25

/-- The harmonic function in the half-plane with the value `L` on the left and `R` on the right. -/
def two (L R : ℝ) (w : ℂ) : ℝ := (L - R) / Real.pi * w.arg + R

theorem two_ext (L R : ℝ) : IsBoundedHarmonicExtension (fun y => if y < 0 then L else R) ({0} : Set ℝ)
    (two L R) := by
  have h := Lib.N63_3Fin.two_bhe L R
  have e : (((Lib.N63_3Fin.two L R).changes : Finset ℝ) : Set ℝ) = {0} := by
    simp [Lib.N63_3Fin.two]
  rw [e] at h
  exact h

theorem arg_mem {w : ℂ} (hw : w ∈ H) : 0 < w.arg ∧ w.arg < Real.pi := by
  have h : 0 < w.im := hw
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) fun h0 => ?_, ?_⟩
  · exact h.ne' (Complex.arg_eq_zero_iff.1 h0.symm).2
  · refine lt_of_le_of_ne (Complex.arg_le_pi w) fun h0 => ?_
    exact h.ne' (Complex.arg_eq_pi_iff.1 h0).2

/-- The value is a mixture of the two boundary values. -/
theorem two_eq_mix (L R : ℝ) (w : ℂ) :
    two L R w = w.arg / Real.pi * L + (1 - w.arg / Real.pi) * R := by
  unfold two; field_simp; ring

theorem two_mem {L R : ℝ} {w : ℂ} (hw : w ∈ H) {a b : ℝ} (hL : L ∈ Icc a b) (hR : R ∈ Icc a b) :
    two L R w ∈ Icc a b := by
  obtain ⟨h1, h2⟩ := arg_mem hw
  have h3 : 0 ≤ w.arg / Real.pi := by positivity
  have h4 : 0 ≤ 1 - w.arg / Real.pi := by
    rw [sub_nonneg, div_le_one Real.pi_pos]; exact h2.le
  rw [two_eq_mix]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hL.1 h3, mul_le_mul_of_nonneg_left hR.1 h4]
  · nlinarith [mul_le_mul_of_nonneg_left hL.2 h3, mul_le_mul_of_nonneg_left hR.2 h4]

theorem two_same (x : ℝ) (w : ℂ) : two x x w = x := by simp [two]

theorem two_neg (L R : ℝ) (w : ℂ) : two (-L) (-R) w = -two L R w := by unfold two; ring

theorem two_add (L R s : ℝ) (w : ℂ) : two (L + s) (R + s) w = two L R w + s := by unfold two; ring

theorem continuousOn_two (L R : ℝ) : ContinuousOn (two L R) H := fun z hz =>
  ((two_ext L R).1 z hz).1.continuousAt.continuousWithinAt

theorem measurable_two (L R : ℝ) : Measurable (two L R) := by
  unfold two; exact (Complex.measurable_arg.const_mul _).add_const _

/-- The boundary values of the word with one mark on each side at `κ = 4`. -/
def hl (l : ℝ) : ℝ := -(Real.pi / 2) * (1 + l)
def hr (r : ℝ) : ℝ := (Real.pi / 2) * (1 + r)

theorem sqrt_four : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)

theorem lam_four : lam 4 = Real.pi / 2 := by
  show Real.pi / √4 = _
  rw [sqrt_four]

theorem chi_four : chi 4 = 0 := by
  show QuantumZipper.chiC 4 = 0
  unfold QuantumZipper.chiC
  rw [sqrt_four]; norm_num

theorem heights_adj {l r y : ℝ} (hy : y ≠ 0) :
    (Word.adjacent l r).heights 4 y = if y < 0 then hl l else hr r := by
  unfold Word.heights InteractingSLE.forceBoundaryData
  rw [sqrt_four]
  by_cases h : y < 0
  · rw [ite_eq_left h, ite_eq_left h]
    have e : (Finset.univ.filter fun i : Fin (Word.adjacent l r).left.length =>
        y < (Word.adjacent l r).xL i) = Finset.univ := by
      refine Finset.filter_true_of_mem fun i _ => ?_
      have : (Word.adjacent l r).xL i = 0 := by
        fin_cases i; rfl
      rw [this]; exact h
    rw [e]
    exact congrArg (fun t => -(Real.pi / 2) * (1 + t))
      (Fin.sum_univ_one (M := ℝ) (Word.adjacent l r).ρL)
  · have h' : 0 < y := lt_of_le_of_ne (not_lt.1 h) hy.symm
    rw [ite_eq_right h, ite_eq_right h]
    have e : (Finset.univ.filter fun i : Fin (Word.adjacent l r).right.length =>
        (Word.adjacent l r).xR i ≤ y) = Finset.univ := by
      refine Finset.filter_true_of_mem fun i _ => ?_
      have : (Word.adjacent l r).xR i = 0 := by
        fin_cases i; rfl
      rw [this]; exact h'.le
    rw [e]
    exact congrArg (fun t => (Real.pi / 2) * (1 + t))
      (Fin.sum_univ_one (M := ℝ) (Word.adjacent l r).ρR)

/-- The values on the left and right of `0` in the chart of a pocket: the old value on the base, and
`-λ` or `λ` on the curve. -/
def pL (l : ℝ) : Side → ℝ
  | .left => hl l
  | .right => Real.pi / 2
def pR (r : ℝ) : Side → ℝ
  | .left => -(Real.pi / 2)
  | .right => hr r

theorem atReal_mem {p : Pocket} {c : Curve} (hp : p.ofChord c) {x : ℝ} (hx : x ∈ p.side.ray) :
    p.atReal x ∈ p.side.ray := by
  have hb : p.base ⊆ p.side.physicalRay := hp.2.2.2.2.2.1
  have h1 : p.chart (realPt x) ∈ p.side.physicalRay := hb ⟨realPt x, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨y, hy, e⟩ := h1
  have : p.atReal x = y := by
    unfold Pocket.atReal
    rw [← e]; rfl
  rw [this]; exact hy

theorem pocketHeights_adj {p : Pocket} {c : Curve} (hp : p.ofChord c) {l r x : ℝ} (hx : x ≠ 0) :
    p.pocketHeights (Word.adjacent l r) 4 x = if x < 0 then pL l p.side else pR r p.side := by
  unfold Pocket.pocketHeights
  by_cases hs : x ∈ p.side.ray
  · have h1 := atReal_mem hp hs
    rw [ite_eq_left hs]
    rcases hside : p.side with _ | _
    · rw [hside] at hs h1
      have h2 : x < 0 := by simpa [Side.ray, Side.sign] using hs
      have h3 : p.atReal x < 0 := by simpa [Side.ray, Side.sign] using h1
      rw [heights_adj h3.ne, ite_eq_left h3, ite_eq_left h2]; rfl
    · rw [hside] at hs h1
      have h2 : 0 < x := by simpa [Side.ray, Side.sign] using hs
      have h3 : 0 < p.atReal x := by simpa [Side.ray, Side.sign] using h1
      rw [heights_adj h3.ne', ite_eq_right h3.not_gt, ite_eq_right h2.not_gt]; rfl
  · rw [ite_eq_right hs, lam_four]
    rcases hside : p.side with _ | _
    · rw [hside] at hs
      have h2 : ¬ x < 0 := by simpa [Side.ray, Side.sign] using hs
      rw [ite_eq_right h2]; simp [Side.sign, pR]
    · rw [hside] at hs
      have h2 : x < 0 := lt_of_le_of_ne (by simpa [Side.ray, Side.sign] using hs) hx
      rw [ite_eq_left h2]; simp [Side.sign, pL]

/-- The mean in a pocket of a level line. -/
theorem mean_two {p : Pocket} {c : Curve} (hp : p.ofChord c) {l r : ℝ} {m : ℂ → ℝ}
    (hm : PointMean 4 (Word.adjacent l r) p m) {z : ℂ} (hz : z ∈ H) :
    m (localCoord p.chart z) = two (pL l p.side) (pR r p.side) z := by
  obtain ⟨u, hu, he⟩ := hm
  rw [he z hz, chi_four, zero_mul, add_zero]
  have h0 : (0 : ℝ) ∈ p.changes (Word.adjacent l r) := mem_insert _ _
  have hv : IsBoundedHarmonicExtension (p.pocketHeights (Word.adjacent l r) 4)
      (p.changes (Word.adjacent l r)) (two (pL l p.side) (pR r p.side)) := by
    obtain ⟨h1, h2, h3⟩ := two_ext (pL l p.side) (pR r p.side)
    refine ⟨h1, h2, fun x hx => ?_⟩
    have hx0 : x ≠ 0 := fun h => hx (h ▸ h0)
    rw [pocketHeights_adj hp hx0]
    exact h3 x (by simpa using hx0)
  exact (InteractingSLE.PiecewiseConstant.eqOn_of_isBoundedHarmonicExtension
    (Lib.N4_5J.changes_finite hp _) hv hu) hz

end CriticalFK.P25

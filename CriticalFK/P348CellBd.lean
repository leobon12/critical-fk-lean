import CriticalFK.P348UnitC

/-! P348: the total probability of the bad events of one cell. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348.Cl
open MoT.S03S2 S10 S15
variable {e : Env} (c : Cl e) {V : Type*} [MeasurableSpace V] (C : Ch e V) {M' : ℝ → ℝ} {mm : ℝ} {δ : ℝ≥0∞}

/-- The bad events of a cell which is stopped at generation k. -/
def Bad (k : ℕ) (b ζ : ℝ) : Set (Om c.Rb) :=
  {s | ¬ c.Fine C s} ∪ {s | k = 0 ∧ C.P.u0 ≤ (c.q0 s.1).1.x} ∪
  {s | C.P.u0 ≤ (c.q0 s.1).1.x ∧ (c.q C s k).1.x ≤ 5 / 4 * b + 8 * (c.q C s (k + 1)).1.p} ∪
  {s | (c.q C s k).1.x ≤ 5 / 4 * b + 8 * (c.q C s (k + 1)).1.p ∧ b / 4 ≤ 8 * (c.q C s (k + 1)).1.p} ∪
  {s | (c.q0 s.1).1.x < C.P.u0 ∧ C.P.n ≤ (c.q C s k).1.l ∧ (c.q C s k).1.x ≤ 3 / 2 * b ∧
      ζ ≤ (((Finset.range C.P.n).filter fun l => ¬ C.P.Hit (c.q0 s.1).1 (fun j => Ch.ξ (c.zn s j)) (C.Ys (c.zn s))
        (fun j => C.φ j (c.q C s j) (c.zn s j)) k l).card : ℝ)}

variable {C}

theorem start_high {R u : ℝ} (hR : 0 ≤ R) : omLaw c.Rb {s | u ≤ (c.q0 s.1).1.x} ≤ ENNReal.ofReal (Real.exp (-(R * u))) * c.M₀ (3 * R) ^ 2 := by
  have hpi := c.prob_ini
  have mf : Measurable fun q : e.Q => ENNReal.ofReal (Real.exp (R * (|q.1.x| + q.1.p))) :=
    (((((St.measurable_x.comp measurable_fst).abs).add (St.measurable_p.comp measurable_fst)).const_mul R).exp).ennreal_ofReal
  have hin : ∀ᵐ q ∂c.ini, Ch.HInv 0 q := c.ini_ae c.ini_harm
  have mS : MeasurableSet {q : e.Q | u ≤ q.1.x} := (St.measurable_x.comp measurable_fst) measurableSet_Ici
  have hP := P53.disk_probability 0 c.hRb
  have h1 : omLaw c.Rb {s | u ≤ (c.q0 s.1).1.x} = c.ini {q | u ≤ q.1.x} := by
    have mp : MeasurePreserving (fun s : Om c.Rb => c.q0 s.1) (omLaw c.Rb) c.ini :=
      (show MeasurePreserving c.q0 _ c.ini from ⟨c.measurable_q0, rfl⟩).comp measurePreserving_fst
    exact mp.measure_preimage mS.nullMeasurableSet
  rw [h1]
  have h2 : ∀ᵐ q ∂c.ini, {q : e.Q | u ≤ q.1.x}.indicator (fun _ => (1 : ℝ≥0∞)) q ≤
      ENNReal.ofReal (Real.exp (-(R * u))) * ENNReal.ofReal (Real.exp (R * (|q.1.x| + q.1.p))) := by
    filter_upwards [hin] with q hq
    by_cases h : u ≤ q.1.x
    · rw [indicator_of_mem (show q ∈ {q : e.Q | u ≤ q.1.x} from h), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.one_le_ofReal.2 (Real.one_le_exp ?_)
      have g1 : R * u ≤ R * (|q.1.x| + q.1.p) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self q.1.x, hq.1]) hR
      linarith
    · rw [indicator_of_notMem (show q ∉ {q : e.Q | u ≤ q.1.x} from h)]; exact zero_le
  have h3 := lintegral_mono_ae h2
  rw [lintegral_indicator_const mS, one_mul, lintegral_const_mul _ mf] at h3
  exact h3.trans (mul_le_mul_right (c.ini_mom hR) _)

/-- The size of the bad events, without the factor of the generation. -/
def eta (C : Ch e V) (M' : ℝ → ℝ) (b ζ A R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(R * C.P.u0))) * c.M₀ (3 * R) ^ 2 +
  ENNReal.ofReal (Real.exp (5 / 2 * b - R * C.P.u0)) * ((1 + cc M' ((2 + 0) * 8)) * c.M₀ (3 * (2 + R + (2 + 0) * 8)) ^ 2) +
  ENNReal.ofReal (Real.exp (5 / 2 * b - A * (b / 4))) * ((1 + cc M' ((2 + A) * 8)) * c.M₀ (3 * (2 + 0 + (2 + A) * 8)) ^ 2) +
  ENNReal.ofReal (Real.exp (3 * b - (C.P.κ * C.P.w * (ζ - 1) - C.P.n)) * (4 + C.P.E + C.P.c + C.P.u0)) * c.M₀ (3 * (3 + C.P.θ)) ^ 2

/-- **The bad events of one cell.** -/
theorem bad_le (O : C.Ok M' mm δ) (hu : 0 ≤ C.P.u0) (k : ℕ) {b ζ A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) :
    omLaw c.Rb (c.Bad C k b ζ) ≤ ENNReal.ofReal (Real.exp (-(2 * e.T * k))) * ((k + 1 + 1 : ℕ) * c.eta C M' b ζ A R) := by
  set X : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(2 * e.T * k))) with hX
  have hk1 : (1 : ℝ≥0∞) ≤ (k + 1 + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k + 1 + 1)
  have split : ∀ y : ℝ, ENNReal.ofReal (Real.exp (-(2 * e.T * k) + y)) = X * ENNReal.ofReal (Real.exp y) := fun y => by
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have b0 : omLaw c.Rb {s | ¬ c.Fine C s} = 0 := c.fine O
  have b1 : omLaw c.Rb {s | k = 0 ∧ C.P.u0 ≤ (c.q0 s.1).1.x} ≤ X * ((k + 1 + 1 : ℕ) * (ENNReal.ofReal (Real.exp (-(R * C.P.u0))) * c.M₀ (3 * R) ^ 2)) := by
    by_cases h0 : k = 0
    · have hX1 : X = 1 := by rw [hX, h0]; simp
      rw [hX1, one_mul]
      refine le_trans (measure_mono fun s hs => hs.2) ((c.start_high hR).trans (le_mul_of_one_le_left' hk1))
    · have : {s : Om c.Rb | k = 0 ∧ C.P.u0 ≤ (c.q0 s.1).1.x} = ∅ := by ext s; simp [h0]
      rw [this, measure_empty]; exact zero_le
  have b2 := c.prob_C O k (b' := 5 / 4 * b) (β := 0) (C₂ := 8) (A := 0) (R := R) (u := C.P.u0) (by norm_num) le_rfl hR
  have b3 := c.prob_C O k (b' := 5 / 4 * b) (β := b / 4) (C₂ := 8) (A := A) (R := 0) (u := 0) (by norm_num) hA le_rfl
  have b4 := c.prob_B O hu k (3 / 2 * b) ζ
  have c2 : omLaw c.Rb {s | C.P.u0 ≤ (c.q0 s.1).1.x ∧ (c.q C s k).1.x ≤ 5 / 4 * b + 8 * (c.q C s (k + 1)).1.p} ≤
      X * ((k + 1 + 1 : ℕ) * (ENNReal.ofReal (Real.exp (5 / 2 * b - R * C.P.u0)) * ((1 + cc M' ((2 + 0) * 8)) * c.M₀ (3 * (2 + R + (2 + 0) * 8)) ^ 2))) := by
    refine le_trans (measure_mono_ae ?_) (b2.trans (le_of_eq ?_))
    · filter_upwards [c.fine O] with s F ⟨h1, h2⟩
      exact ⟨mul_le_mul_of_nonneg_left h1 hR, h2, by have := (F.hinv (k + 1)).1; positivity⟩
    · rw [show -(2 * e.T * k) + 2 * (5 / 4 * b) - 0 * 0 - R * C.P.u0 = -(2 * (e.T : ℝ) * k) + (5 / 2 * b - R * C.P.u0) by ring, split]; ring
  have c3 : omLaw c.Rb {s | (c.q C s k).1.x ≤ 5 / 4 * b + 8 * (c.q C s (k + 1)).1.p ∧ b / 4 ≤ 8 * (c.q C s (k + 1)).1.p} ≤
      X * ((k + 1 + 1 : ℕ) * (ENNReal.ofReal (Real.exp (5 / 2 * b - A * (b / 4))) * ((1 + cc M' ((2 + A) * 8)) * c.M₀ (3 * (2 + 0 + (2 + A) * 8)) ^ 2))) := by
    have hsub : {s : Om c.Rb | (c.q C s k).1.x ≤ 5 / 4 * b + 8 * (c.q C s (k + 1)).1.p ∧ b / 4 ≤ 8 * (c.q C s (k + 1)).1.p} ⊆
        {s | (0 : ℝ) * 0 ≤ 0 * (c.q0 s.1).1.x ∧ (c.q C s k).1.x ≤ 5 / 4 * b + 8 * (c.q C s (k + 1)).1.p ∧
          b / 4 ≤ 8 * (c.q C s (k + 1)).1.p} := fun s hs => ⟨by simp, hs.1, hs.2⟩
    refine (measure_mono hsub).trans (b3.trans (le_of_eq ?_))
    rw [show -(2 * e.T * k) + 2 * (5 / 4 * b) - A * (b / 4) - 0 * 0 = -(2 * (e.T : ℝ) * k) + (5 / 2 * b - A * (b / 4)) by ring, split]; ring
  have c4 := b4.trans (le_of_eq (show _ = X * (ENNReal.ofReal (Real.exp (3 * b - (C.P.κ * C.P.w * (ζ - 1) - C.P.n)) * (4 + C.P.E + C.P.c + C.P.u0)) *
      c.M₀ (3 * (3 + C.P.θ)) ^ 2) by
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le,
      show -(2 * e.T * k) + 2 * (3 / 2 * b) - (C.P.κ * C.P.w * (ζ - 1) - C.P.n) =
        -(2 * (e.T : ℝ) * k) + (3 * b - (C.P.κ * C.P.w * (ζ - 1) - C.P.n)) by ring, split]; ring))
  have c4' := c4.trans (mul_le_mul_right (le_mul_of_one_le_left' hk1) X)
  unfold Bad eta
  refine (measure_union_le _ _).trans ?_
  rw [mul_add, mul_add]
  refine add_le_add ?_ c4'
  refine (measure_union_le _ _).trans ?_
  rw [mul_add, mul_add]
  refine add_le_add ?_ c3
  refine (measure_union_le _ _).trans ?_
  rw [mul_add, mul_add]
  refine add_le_add ?_ c2
  refine (measure_union_le _ _).trans ?_
  rw [b0, zero_add]; exact b1

end CriticalFK.P348.Cl

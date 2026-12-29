import CriticalFK.P890Bounds

/-! Quantitative exhaustion: interfaces for the measure-theoretic steps. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P890
open S49 ST3 P719

def badMass (P : PField → Loop → Prop) (n : ℕ) (a b l : ℝ) : ℝ≥0∞ :=
  coreLaw l (failure P n a b)

def Bound (P : PField → Loop → Prop) (n : ℕ) (a b : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), badMass P n a b l ≤ C * ENNReal.ofReal (l ^ 2)

def Vanishes (P : PField → Loop → Prop) (n : ℕ) (a b : ℝ) : Prop :=
  ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), badMass P n a b l = 0

/-- Extension of the one-round identities to the completion-measurable
failure indicators. The parent perimeter is retained on both sides. -/
structure FailureLaws (R : Reader) (P : PField → Loop → Prop) : Prop where
  mass_meas : ∀ n a b, 0 < a → a < b →
    AEMeasurable (badMass P n a b) (volume.restrict (Ioi (0 : ℝ)))
  root : ∀ n a b, 0 < a → a < b → ∀ f : ℝ → ℝ≥0∞, Measurable f →
    ∫⁻ p, f (total p.1.1) * (failure P n a b).indicator (fun _ => 1) (view R p)
      ∂markedLaw =
    ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ * (f l * badMass P n a b l)
  cells : ∀ n a b, 0 < a → a < b → ∀ s σ, σ ≠ [] →
    ∀ f : ℝ → ℝ≥0∞, Measurable f →
    ∫⁻ p in At s σ, f (total p.1.1) *
      (failure P n a b).indicator (fun _ => 1) (view R (content s σ p)) ∂markedLaw =
    ∫⁻ x, (S44.cell s x σ).elim 0 (fun v =>
      f (total x.1) * badMass P n a b (total v.duo.1)) ∂S44.duoLaw

def Contracts (q : ℝ) : Prop :=
  AEMeasurable zeroSquares S44.duoLaw ∧
  ∀ f : ℝ≥0∞ → ℝ≥0∞, Measurable f →
    ∫⁻ x, f (wholeLen x) * zeroSquares x ∂S44.duoLaw ≤
      ENNReal.ofReal (1 - q) *
        ∫⁻ x, f (wholeLen x) * wholeLen x ^ 2 ∂S44.duoLaw

theorem initial_bound (marks : E1_marks) (P : PField → Loop → Prop) (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) : Bound P n a b (ENNReal.ofReal (b / a)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
  calc badMass P n a b l ≤
      coreLaw l {y | ENNReal.ofReal a ≤ mass 2 y.1 ∧ mass 2 y.1 ≤ ENNReal.ofReal b} := by
        apply measure_mono
        rintro y ⟨hb, i, hi, hn, ha, hp⟩
        exact ⟨ha.trans (measure_mono (subset_univ _)), hb⟩
    _ ≤ _ := area_window_bound marks hl ha hab

/-- Extend RoundLaw to FailureLaws using Borel representatives under an
SFinite mixture over all positive perimeters. Use FailureRegular.nullMeasurable,
E1_marks test measurability and the area bound. The representatives must
agree simultaneously for the mixture, not separately at each perimeter;
RoundLaw.null_lengths transfers its null envelope to cells. -/
def Extension : Prop := E1_marks → ∀ (R : Reader) (P : PField → Loop → Prop),
  RoundLaw R → FailureRegular P → FailureLaws R P

/-- One localized contraction step. Split markedLaw over At using reach;
Propagates sends even failures to smaller depths, which vanish by the
assumed lower-depth bounds. Sum odd cells using FailureLaws.cells and
null_lengths, then Contracts and RoundLaw.whole. Extract an a.e. bound
using finite perimeter tests and FailureLaws.mass_meas. -/
def Step : Prop := E2_reach → ∀ (R : Reader) (P : PField → Loop → Prop),
  RoundLaw R → Propagates R P → FailureLaws R P →
  ∀ q : ℝ, 0 < q → q ≤ 1 → Contracts q →
  ∀ n a b, 0 < a → a < b →
  (∀ m < n, Vanishes P m a b) →
  ∀ C : ℝ≥0∞, C ≠ ⊤ → Bound P n a b C →
    Bound P n a b (ENNReal.ofReal (1 - q) * C)

/-- Exhaust finite depths and countably many area windows, then transport
the resulting full event from one positive perimeter to all perimeters
by E1_marks scaling and FailureRegular.shift. CoreGeometry supplies
positive inside area and finite depth. -/
def Exhaustion : Prop := E1_marks → CoreGeometry →
  ∀ P : PField → Loop → Prop, FailureRegular P →
    (∀ n a b, 0 < a → a < b → Vanishes P n a b) → P626.DiskAE P

theorem vanishes_of_step (step : Step) (reach : E2_reach) (success : E2_success) (marks : E1_marks)
    (R : Reader) (P : PField → Loop → Prop) (law : RoundLaw R)
    (prop : Propagates R P) (ext : FailureLaws R P)
    (n : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b) : Vanishes P n a b := by
  obtain ⟨q, hq, hq1, hqm, hqc⟩ := success
  let r := ENNReal.ofReal (1 - q)
  have hr : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by linarith)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let C := ENNReal.ofReal (b / a)
    have hB : ∀ k : ℕ, Bound P n a b (r ^ k * C) := by
      intro k
      induction k with
      | zero => simpa using initial_bound marks P n ha hab
      | succ k hk =>
        have hf : r ^ k * C ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
        simpa [pow_succ', mul_assoc] using
          step reach R P law prop ext q hq hq1 ⟨hqm, hqc⟩ n a b ha hab ih
            (r ^ k * C) hf hk
    have hall := ae_all_iff.2 hB
    filter_upwards [hall] with l hl
    apply le_antisymm _ bot_le
    have ht := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
      (Or.inr (ENNReal.ofReal_ne_top (r := b / a)))
    have ht' := ENNReal.Tendsto.mul_const ht
      (Or.inr (ENNReal.ofReal_ne_top (r := l ^ 2)))
    simpa using ge_of_tendsto' ht' hl

theorem Gap3_outline (ext : Extension) (step : Step) (exhaust : Exhaustion) : P719.Gap3 := by
  intro reach success marks R P law geo prop reg
  exact exhaust marks geo P reg
    (vanishes_of_step step reach success marks R P law prop (ext marks R P law reg))

end CriticalFK.P890

#print axioms CriticalFK.P890.initial_bound
#print axioms CriticalFK.P890.Gap3_outline

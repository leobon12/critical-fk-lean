import CriticalFK.P660Plan

/-! P1177: reduce balance along every finite caller to a count of physical
loops, localized at the area scale P² / log² P. The four gaps are independent. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1177

/-- The finite decorated sphere before choosing the marked loop. -/
def sphere (x : I01.PalmSample) : ST1.Decorated (ST4.size x.1) :=
  ST1.representative x.2.1.1.1

/-- Uniform balance of all physical loops of the finite sphere. -/
def AllBalanced (ε P : ℝ) (x : I01.PalmSample) : Prop :=
  ∀ L : ST1.Interface (sphere x).1.val (sphere x).2,
    |(S03.bluePerimeter (sphere x) L : ℝ) - S03.redPerimeter (sphere x) L| < ε * P

/-- A deterministic upper bound on the number of original edges. -/
def areaCutoff (R P : ℝ) : ℝ := R * P ^ 2 / (Real.log P) ^ 2

/-- The map area and both marked perimeters are in a bounded scaling window. -/
def Localized (R P : ℝ) (x : I01.PalmSample) : Prop :=
  ((x.1 + 1 : ℕ) : ℝ) ≤ areaCutoff R P ∧
    (I01.palmBlue x : ℝ) ≤ R * P ∧ (I01.palmRed x : ℝ) ≤ R * P

/-- A pointwise kernel estimate over every possible imbalanced loop in the window.
The factor four permits the separate elementary flag bounds on both perimeters. -/
def KernelBound (R ε P δ : ℝ) : Prop :=
  ∀ k l : ℕ, (k : ℝ) + l ≤ 4 * areaCutoff R P →
    ε * P ≤ |(k : ℝ) - l| → S03.ringKernel k l ≤ δ

/-- The global event reads only the finite map class, not the area marks or seeds. -/
theorem measurableSet_allBalanced (ε P : ℝ) :
    MeasurableSet {x | AllBalanced ε P x} := by
  let b : I01.PalmSample → ℕ := fun x => if AllBalanced ε P x then 1 else 0
  have hb : Measurable b := by
    apply P191.measurable_sigma_out
    intro k
    apply measurable_from_prod_countable_left
    intro t
    let f : ST1.F (ST4.size k) → ℕ := fun M =>
      b ⟨k, (⟨M, ST1.cornerMarks _⟩, fun _ => 0), t⟩
    exact (measurable_of_countable f).comp
      ((P659.sample_class_measurable _).comp measurable_fst)
  have he : {x | AllBalanced ε P x} = b ⁻¹' {1} := by
    ext x
    by_cases hx : AllBalanced ε P x <;> simp [b, hx]
  rw [he]
  exact hb (measurableSet_singleton 1)

/-- The localization reads only the finite map class and the marked flag. -/
theorem measurableSet_localized (R P : ℝ) :
    MeasurableSet {x | Localized R P x} := by
  let b : I01.PalmSample → ℕ := fun x => if Localized R P x then 1 else 0
  have hb : Measurable b := by
    apply P191.measurable_sigma_out
    intro k
    apply measurable_from_prod_countable_left
    intro t
    let f : ST1.F (ST4.size k) → ℕ := fun M =>
      b ⟨k, (⟨M, ST1.cornerMarks _⟩, fun _ => 0), t⟩
    exact (measurable_of_countable f).comp
      ((P659.sample_class_measurable _).comp measurable_fst)
  have he : {x | Localized R P x} = b ⁻¹' {1} := by
    ext x
    by_cases hx : Localized R P x <;> simp [b, hx]
  rw [he]
  exact hb (measurableSet_singleton 1)

/-- Junk values at an absent caller contribute no bad ring. -/
theorem balanced_of_absent {x : I01.PalmSample} {A : S12.Address}
    (h : I01.finiteCaller x A = none) (ε P : ℝ) : P660.Balanced A ε P x := by
  simp [P660.Balanced, I01.requestTrace, h]

/-- Tightness of the total area and marked perimeters under the mixed Palm law.
Use `P659.pairLaw_readCode`, `P660.mixed_eq`, and `P660.length_coupled`
(P659Law, P660MixedLaw, P660Close), then `P484.volume_limit` (P484Area).
The cut identity is 2n = volume(D) + volume(E) + k + l. Restrict k/P and
l/P to a compact subset of (0,infinity), and use tightness of scaled disk volumes.
No caller, kernel tail, or other gap is used. -/
def Gap1 : Prop :=
  ∀ η : ℝ≥0∞, 0 < η → ∃ R : ℝ, 0 < R ∧
    ∀ᶠ P : ℝ in atTop, I01.pairLaw P {x | ¬ Localized R P x} ≤ η

/-- A face word in a caller is a physical interface, up to interchanging colors.
Use `P656.trace_event` (P656Trace), and propagate `P659.Located` using
`P659.cut_located` and `P659.event_located` (P659Located), as in the caller
induction of P656FanPlaced. The `EmbeddedFace` incidence equations
(I01DefsPeeling), `P487.run_ct`, and `P487.run_length` (P487Join) identify
the two link counts. Absolute values remove the color choice; empty traces
impose no obligation. -/
def Gap2 : Prop :=
  ∀ (x : I01.PalmSample) (A : S12.Address) e, e ∈ I01.requestTrace x A →
    ∀ side runs, e.step = .face side runs →
      ∃ L : ST1.Interface (sphere x).1.val (sphere x).2,
        |(runs.length : ℝ) - runs.sum| =
          |(S03.bluePerimeter (sphere x) L : ℝ) - S03.redPerimeter (sphere x) L|

/-- A finite weighted union bound; it uses no tail estimate or caller geometry.
Expand `palmWeight` and `palmSource`; sum marked flags (at most 4n) and bad
loops using `P660.ring_law` and `P191.cut_intensity` (P660MixedLaw, P191CutLaw).
The normalized partition functions cancel. `P494.disk_bounds` bounds the two
inverse marked disk weights by O(P^4); all remaining indices are O(P^2).
Use P660Close's `fin_le`, `lim_le`, and error limits for a positive normalization
lower bound. The loose exponent 20 absorbs all finite sums. -/
def Gap3 : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ P : ℝ in atTop, ∀ ε δ : ℝ, 0 < ε → 0 ≤ δ → KernelBound R ε P δ →
      I01.pairLaw P {x | Localized R P x ∧ ¬ AllBalanced ε P x} ≤
        ENNReal.ofReal (C * (P ^ 20 * δ))

/-- An absolute-deviation estimate, stronger than the existing central-window tail.
Use `P85.centred_moment` (P85RingKernel) with t of the sign of l-k and magnitude
comparable to εP/(k+l+1), capped at 1/8. One nonnegative summand is at most the
moment. For k+l ≤ 4R P²/log² P and |k-l| ≥ εP this gives exp(-c log² P),
which beats P^20. Very small k+l are either impossible or give exp(-cP).
This is pure real analysis and does not use any other gap. -/
def Gap4 : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ δ : ℝ → ℝ,
    Tendsto (fun P : ℝ => P ^ 20 * δ P) atTop (𝓝 0) ∧
      ∀ᶠ P : ℝ in atTop, 0 ≤ δ P ∧ KernelBound R ε P (δ P)

theorem balanced_of_all (h2 : Gap2) {x : I01.PalmSample} {A : S12.Address}
    {ε P : ℝ} (h : AllBalanced ε P x) : P660.Balanced A ε P x := by
  intro e he side runs hs
  obtain ⟨L, hL⟩ := h2 x A e he side runs hs
  rw [hL]
  exact h L

theorem localized_bad_tendsto (h3 : Gap3) (h4 : Gap4) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) :
    Tendsto (fun P : ℝ => I01.pairLaw P
      {x | Localized R P x ∧ ¬ AllBalanced ε P x}) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := h3 R hR
  obtain ⟨δ, ht, hd⟩ := h4 R ε hR hε
  have ht' : Tendsto (fun P : ℝ => ENNReal.ofReal (C * (P ^ 20 * δ P)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.const_mul C)
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  filter_upwards [hb, hd, ENNReal.tendsto_nhds_zero.1 ht' η hη] with P hP hδ hηP
  exact (hP ε (δ P) hε hδ.1 hδ.2).trans hηP

/-- The four independent estimates imply the original P660 balance statement. -/
theorem Gap6_plan (h1 : CriticalFK.P1177.Gap1) (h2 : CriticalFK.P1177.Gap2)
    (h3 : CriticalFK.P1177.Gap3) (h4 : CriticalFK.P1177.Gap4) :
    ∀ (A : S12.Address) (ε : ℝ), 0 < ε →
      Filter.Tendsto (fun P : ℝ => I01.pairLaw P {x | ¬ P660.Balanced A ε P x}) Filter.atTop (nhds 0) := by
  intro A ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨R, hR, hloc⟩ := h1 (η / 2) hη2
  have ht := localized_bad_tendsto h3 h4 hR hε
  filter_upwards [hloc, ENNReal.tendsto_nhds_zero.1 ht (η / 2) hη2] with P hP hbad
  have hincl : {x | ¬ P660.Balanced A ε P x} ⊆
      {x | ¬ Localized R P x} ∪ {x | Localized R P x ∧ ¬ AllBalanced ε P x} := by
    intro x hx
    by_cases hl : Localized R P x
    · exact Or.inr ⟨hl, fun h => hx (balanced_of_all h2 h)⟩
    · exact Or.inl hl
  calc I01.pairLaw P {x | ¬ P660.Balanced A ε P x}
      ≤ I01.pairLaw P ({x | ¬ Localized R P x} ∪
        {x | Localized R P x ∧ ¬ AllBalanced ε P x}) := measure_mono hincl
    _ ≤ I01.pairLaw P {x | ¬ Localized R P x} +
        I01.pairLaw P {x | Localized R P x ∧ ¬ AllBalanced ε P x} := measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add hP hbad
    _ = η := ENNReal.add_halves η

end CriticalFK.P1177

#print axioms CriticalFK.P1177.Gap6_plan
#print axioms CriticalFK.P1177.measurableSet_allBalanced
#print axioms CriticalFK.P1177.measurableSet_localized
#print axioms CriticalFK.P1177.balanced_of_absent

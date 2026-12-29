import CriticalFK.P1491Core

/-! P1491, law of the disk in use, seventh part: union over the steps. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1491
open I01 S03 P579 P503 P578 P1498 F14 S08

theorem moves_length {p x p' x' : ℕ} {g : Step} (h : Moves p x g p' x') : lengthStep ⟨x-1, p-1-x⟩ g = some ⟨x'-1, p'-1-x'⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rcases g with ⟨_ | _, j⟩ | ⟨_ | _, runs⟩ <;> simp [inc, Step.side, Step.increment] at h3 h4 <;>
    [skip; skip; have hk := h7 _ _ rfl; have hk := h7 _ _ rfl] <;>
    simp only [lengthStep] <;> refine Eq.trans (ite_eq_left ?_) (congrArg some ?_) <;> simp only [SideLengths.get, SideLengths.set] <;>
    first
      | omega
      | (refine congrArg₂ SideLengths.mk ?_ ?_ <;> omega)

theorem step_next {b c : SideLengths} {g : Step} (h : lengthStep b g = some c) : c.perimeter = next b.perimeter g := by
  rcases g with ⟨_ | _, j⟩ | ⟨_ | _, runs⟩ <;> simp only [lengthStep] at h <;> split_ifs at h with h1 <;> cases h <;>
    simp [next, inc, Step.side, Step.increment, SideLengths.perimeter, SideLengths.set, SideLengths.get] at h1 ⊢ <;> omega

theorem steps_lengths (n : ℕ) : ∀ (T : S08.Filling) (x : ℕ) (c : List Bool), 1 ≤ x → x < T.1 →
    (runLengths ⟨x-1, T.1-1-x⟩ ((targetedSteps n T x c).1.map Prod.fst)).isSome := by
  induction n with
  | zero => intro T x c _ _; simp [targetedSteps, runLengths]
  | succ n ih =>
    intro T x c h1 h2
    rcases steps_cases n T x c with h | ⟨z, hz, -, h⟩
    · rw [h]; simp [runLengths]
    · rw [h]
      simp only [List.map_cons, runLengths, moves_length hz.2.1, Option.bind_some]
      exact ih z.2.2 (tgt x z.1) _ hz.2.1.low' hz.2.1.high'

theorem hit_lengths (φ : ℕ → S08.Filling → ℝ≥0∞) : ∀ (u : ℕ) (l : List Move) (b c : SideLengths) (m : Move),
    runLengths b ((l.map Prod.fst).take (u+1)) = some c → l[u]? = some m → hit φ u b.perimeter l = φ c.perimeter m.2 := by
  intro u
  induction u with
  | zero =>
    intro l b c m h hm
    cases l with
    | nil => simp at hm
    | cons a l =>
      simp at hm; subst hm
      simp only [List.map_cons, List.take_succ_cons, List.take_zero, runLengths] at h
      obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      cases h2
      rw [hit, step_next h1]
  | succ u ih =>
    intro l b c m h hm
    cases l with
    | nil => simp at hm
    | cons a l =>
      simp only [List.getElem?_cons_succ] at hm
      simp only [List.map_cons, List.take_succ_cons, runLengths] at h
      obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      rw [hit, ← step_next h1]
      exact ih l d c m h2 hm

/-- Sum over the first `N` steps. -/
def gain (φ : ℕ → S08.Filling → ℝ≥0∞) (N : ℕ) (T : S08.Filling) (x : ℕ) (c : List Bool) : ℝ≥0∞ :=
  ∑ u ∈ Finset.range N, hit φ u T.1 (targetedTrace T x c).steps

theorem gain_le (φ : ℕ → S08.Filling → ℝ≥0∞) {K : ℝ≥0∞} (hK : ∀ p x, ∑' m : Move, stepW p x m * φ (next p m.1) m.2 ≤ K) (N p : ℕ) :
    ∫⁻ D, ∫⁻ t, ∫⁻ c, gain φ N ⟨p,D⟩ (t+1) c ∂tape (diskLoops D) ∂uniformBelow (p-1) ∂criticalDisk p ≤ N * K := by
  have p1 := H19.uniformBelow_probability (p-1)
  have p2 : IsProbabilityMeasure (criticalDisk p) := P397.disk_probability p
  rw [lintegral_lintegral_swap (Measurable.of_discrete).aemeasurable]
  refine (lintegral_mono (g := fun _ => N * K) fun t => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  unfold gain
  simp_rw [lintegral_finsetSum _ fun (u : ℕ) _ => measurable_of_countable _]
  calc _ ≤ ∑ u ∈ Finset.range N, K := Finset.sum_le_sum fun u _ =>
        (lintegral_mono fun D => le_most φ u ⟨p,D⟩ (t+1) le_rfl _).trans (hit_le φ hK u p (t+1))
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The step of the disk in use is early, its child has order `P`, and what is left has order at least `P`. -/
def Fine (e : PassageCase) (a r : ℝ) (y : TargetedSample) : Prop :=
  1 ≤ y.target ∧ y.target < y.main.1 ∧ (((y.aperture e r).step : ℕ) : ℝ) ≤ r / a ∧ ∃ m c, y.trace.steps[(y.aperture e r).step]? = some m ∧
    runLengths (splitAt y.trace y.target) ((wordOf y.trace).take ((y.aperture e r).step + 1)) = some c ∧
    a * unitPerimeter r ≤ c.perimeter ∧ m.2.1 ∈ win a (unitPerimeter r)

theorem fine_gain {e : PassageCase} {a r : ℝ} (ψ : S08.Filling → ℝ≥0∞) {y : TargetedSample} (h : Fine e a r y) :
    ψ (y.offspring e r) ≤ gain (big a (unitPerimeter r) ψ) (⌊r/a⌋₊ + 1) y.main y.target y.coins := by
  obtain ⟨h1, h2, h3, m, c, hm, hc, h4, h5⟩ := h
  have hv : (y.aperture e r).step < ⌊r/a⌋₊ + 1 := Nat.lt_succ_of_le (Nat.le_floor h3)
  refine le_trans ?_ (Finset.single_le_sum (f := fun u => hit _ u y.main.1 (targetedTrace y.main y.target y.coins).steps) (fun _ _ => zero_le)
    (Finset.mem_range.2 hv))
  have hp : (splitAt y.trace y.target).perimeter = y.main.1 := by
    show y.target - 1 + (y.main.1 - 1 - y.target) + 2 = y.main.1
    omega
  have h6 := hit_lengths (big a (unitPerimeter r) ψ) _ y.trace.steps _ c m hc hm
  rw [hp] at h6
  refine le_trans (le_of_eq ?_) (le_of_eq h6.symm)
  have h7 : y.offspring e r = m.2 := by unfold TargetedSample.offspring SegmentTrace.fillingAt; rw [hm]; rfl
  rw [h7, big, ite_eq_left ⟨h4, h5⟩]

theorem fine_inner (e : PassageCase) (δ : TargetedDesign) (a r : ℝ) (S : Set TargetedSample) (T : S08.Filling) :
    H19.inner e δ r T {y | Fine e a r y ∧ ∀ y', IsCore e r y y' → y' ∈ S} ≤
      ∫⁻ t, ∫⁻ c, gain (big a (unitPerimeter r) (share' S)) (⌊r/a⌋₊ + 1) T (t+1) c ∂tape (diskLoops T.2) ∂uniformBelow (T.1-1) := by
  have p2 := H19.uniformBelow_probability (T.1-1)
  unfold H19.inner exploreMain
  rw [Measure.bind_apply .of_discrete (Measurable.of_discrete).aemeasurable, lintegral_map .of_discrete .of_discrete,
    lintegral_prod_symm _ (Measurable.of_discrete).aemeasurable]
  refine lintegral_mono fun t => ?_
  rw [tape, lintegral_map .of_discrete .of_discrete]
  refine lintegral_mono fun c => ?_
  dsimp only
  set y : TargetedSample := ⟨T, List.ofFn c, t+1, ⌊(δ.time : ℝ)*r⌋₊, 0, 0, [], []⟩ with hy
  by_cases hF : Fine e a r y
  · exact ((measure_mono fun y₁ hy₁ => hy₁.2).trans (inner_core e r S y)).trans (fine_gain (share' S) hF)
  · refine le_trans (le_of_eq ?_) zero_le
    unfold targetedInner
    rw [Measure.map_apply Measurable.of_discrete .of_discrete]
    refine measure_mono_null (t := ∅) (fun w hw => ?_) measure_empty
    exact hF hw.1

end CriticalFK.P1491

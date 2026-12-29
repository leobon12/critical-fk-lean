import CriticalFK.P465Soft
import Mathlib.Analysis.Normed.Group.Tannery

/-! P465, measure theory: identities on the events of finitely many coordinates pass to the limit on every event of the sequence. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P465

/-- Events which depend on finitely many coordinates. -/
def Cyl (E : Type) [MeasurableSpace E] : Set (Set (ℕ → E)) :=
  {C | MeasurableSet C ∧ ∃ k : ℕ, ∀ z z' : ℕ → E, (∀ m ≤ k, z m = z' m) → (z ∈ C ↔ z' ∈ C)}

variable {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]

theorem cyl_pi : IsPiSystem (Cyl E) := by
  rintro C ⟨h1, k, h2⟩ C' ⟨h1', k', h2'⟩ -
  refine ⟨h1.inter h1', max k k', fun z z' h => and_congr (h2 z z' fun m hm => h m (hm.trans (le_max_left _ _)))
    (h2' z z' fun m hm => h m (hm.trans (le_max_right _ _)))⟩

theorem cyl_gen : (MeasurableSpace.pi : MeasurableSpace (ℕ → E)) = MeasurableSpace.generateFrom (Cyl E) := by
  refine le_antisymm (iSup_le fun m => ?_) (MeasurableSpace.generateFrom_le fun C hC => hC.1)
  rintro _ ⟨s, hs, rfl⟩
  refine MeasurableSpace.measurableSet_generateFrom ⟨measurable_pi_apply m hs, m, fun z z' h => ?_⟩
  show z m ∈ s ↔ z' m ∈ s
  rw [h m le_rfl]

variable {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ → E}

theorem cyl_limit (hX : Measurable X) {d : ℕ → Ω → ℝ} (hd : ∀ n, Measurable (d n)) {M : ℝ} (hM : ∀ n ω, |d n ω| ≤ M)
    (h : ∀ C ∈ Cyl E, ∀ᶠ n in atTop, ∫ ω in X ⁻¹' C, d n ω ∂P = 0) {C : Set (ℕ → E)} (hC : MeasurableSet C) :
    Tendsto (fun n => ∫ ω in X ⁻¹' C, d n ω ∂P) atTop (𝓝 0) := by
  have hi : ∀ n, Integrable (d n) P := fun n => Integrable.of_bound (hd n).aestronglyMeasurable M (ae_of_all _ (hM n))
  have hu := h univ ⟨MeasurableSet.univ, 0, fun _ _ _ => Iff.rfl⟩
  induction C, hC using MeasurableSpace.induction_on_inter cyl_gen cyl_pi with
  | empty => simp
  | basic C hC => exact tendsto_const_nhds.congr' ((h C hC).mono fun n e => e.symm)
  | compl C hC ih =>
    have : Tendsto (fun n => 0 - ∫ ω in X ⁻¹' C, d n ω ∂P) atTop (𝓝 (0 - 0)) := tendsto_const_nhds.sub ih
    rw [sub_zero] at this
    refine this.congr' (hu.mono fun n e => ?_)
    rw [preimage_univ, setIntegral_univ] at e
    show _ = ∫ ω in (X ⁻¹' C)ᶜ, d n ω ∂P
    rw [setIntegral_compl (hX hC) (hi n), e]
  | iUnion f hdis hf ih =>
    have hdis' : Pairwise (Function.onFun Disjoint fun i => X ⁻¹' f i) := fun i j hij => (hdis hij).preimage X
    have e : ∀ n, ∫ ω in X ⁻¹' ⋃ i, f i, d n ω ∂P = ∑' i, ∫ ω in X ⁻¹' f i, d n ω ∂P := fun n => by
      rw [preimage_iUnion]
      exact integral_iUnion (fun i => hX (hf i)) hdis' (hi n).integrableOn
    simp only [e]
    have hs : Summable fun i => M * P.real (X ⁻¹' f i) := by
      refine Summable.mul_left _ (summable_of_sum_le (c := 1) (fun _ => measureReal_nonneg) fun s => ?_)
      rw [← measureReal_biUnion_finset (fun i _ j _ hij => hdis' hij) fun i _ => hX (hf i)]
      exact measureReal_le_one
    have := tendsto_tsum_of_dominated_convergence hs ih (Eventually.of_forall fun n i => by
      refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun ω _ => ?_)
      exact hM n ω)
    simpa using this

/-- **The limit**, for bounded functions with values in `[0,∞]`. -/
theorem limit_eq (hX : Measurable X) {x y : ℕ → Ω → ℝ≥0∞} (mx : ∀ n, Measurable (x n)) (my : ∀ n, Measurable (y n)) {N : ℝ≥0}
    (bx : ∀ n ω, x n ω ≤ N) (by' : ∀ n ω, y n ω ≤ N)
    (h : ∀ C ∈ Cyl E, ∀ᶠ n in atTop, ∫⁻ ω in X ⁻¹' C, x n ω ∂P = ∫⁻ ω in X ⁻¹' C, y n ω ∂P) {C : Set (ℕ → E)}
    (hC : MeasurableSet C) {x' y' : Ω → ℝ≥0∞} (hl : ∀ᵐ ω ∂P, X ω ∈ C → ∀ᶠ n in atTop, x n ω = x' ω ∧ y n ω = y' ω) :
    AEMeasurable x' (P.restrict (X ⁻¹' C)) ∧ AEMeasurable y' (P.restrict (X ⁻¹' C)) ∧
      ∫⁻ ω in X ⁻¹' C, x' ω ∂P = ∫⁻ ω in X ⁻¹' C, y' ω ∂P := by
  have hl' : ∀ᵐ ω ∂P.restrict (X ⁻¹' C), ∀ᶠ n in atTop, x n ω = x' ω ∧ y n ω = y' ω := (ae_restrict_iff' (hX hC)).2 hl
  have tx : ∀ᵐ ω ∂P.restrict (X ⁻¹' C), Tendsto (fun n => x n ω) atTop (𝓝 (x' ω)) :=
    hl'.mono fun ω e => tendsto_const_nhds.congr' (e.mono fun n e => e.1.symm)
  have ty : ∀ᵐ ω ∂P.restrict (X ⁻¹' C), Tendsto (fun n => y n ω) atTop (𝓝 (y' ω)) :=
    hl'.mono fun ω e => tendsto_const_nhds.congr' (e.mono fun n e => e.2.symm)
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (mx n).aemeasurable) tx,
    aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (my n).aemeasurable) ty, ?_⟩
  have fin : ∀ A : Set Ω, ∫⁻ _ in A, (N : ℝ≥0∞) ∂P ≠ ⊤ := fun A => by
    rw [setLIntegral_const]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have lx := tendsto_lintegral_of_dominated_convergence (fun _ => (N : ℝ≥0∞)) mx (fun n => ae_of_all _ (bx n)) (fin (X ⁻¹' C)) tx
  have ly := tendsto_lintegral_of_dominated_convergence (fun _ => (N : ℝ≥0∞)) my (fun n => ae_of_all _ (by' n)) (fin (X ⁻¹' C)) ty
  have top : ∀ {f : Ω → ℝ≥0∞} (A : Set Ω), (∀ ω, f ω ≤ N) → ∫⁻ ω in A, f ω ∂P ≠ ⊤ := fun A hf =>
    ne_top_of_le_ne_top (fin A) (lintegral_mono hf)
  have e : ∀ n A, ∫ ω in A, ((x n ω).toReal - (y n ω).toReal) ∂P = (∫⁻ ω in A, x n ω ∂P).toReal - (∫⁻ ω in A, y n ω ∂P).toReal := by
    intro n A
    have ix : Integrable (fun ω => (x n ω).toReal) (P.restrict A) := integrable_toReal_of_lintegral_ne_top (mx n).aemeasurable (top A (bx n))
    have iy : Integrable (fun ω => (y n ω).toReal) (P.restrict A) := integrable_toReal_of_lintegral_ne_top (my n).aemeasurable (top A (by' n))
    rw [integral_sub ix iy, integral_toReal (mx n).aemeasurable (ae_of_all _ fun ω => (bx n ω).trans_lt ENNReal.coe_lt_top),
      integral_toReal (my n).aemeasurable (ae_of_all _ fun ω => (by' n ω).trans_lt ENNReal.coe_lt_top)]
  have b1 : ∀ {f : ℝ≥0∞}, f ≤ N → 0 ≤ f.toReal ∧ f.toReal ≤ N := fun hf =>
    ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hf⟩
  have hlim := cyl_limit (P := P) hX (d := fun n ω => (x n ω).toReal - (y n ω).toReal)
    (fun n => (mx n).ennreal_toReal.sub (my n).ennreal_toReal) (M := N) (fun n ω => by
      have h1 := b1 (bx n ω); have h2 := b1 (by' n ω)
      exact abs_le.2 ⟨by linarith, by linarith⟩) (fun C hC => (h C hC).mono fun n k => by rw [e, k, sub_self]) hC
  simp only [e] at hlim
  have xt : ∫⁻ ω in X ⁻¹' C, x' ω ∂P ≠ ⊤ := ne_top_of_le_ne_top (fin (X ⁻¹' C)) (le_of_tendsto' lx fun n => lintegral_mono (bx n))
  have yt : ∫⁻ ω in X ⁻¹' C, y' ω ∂P ≠ ⊤ := ne_top_of_le_ne_top (fin (X ⁻¹' C)) (le_of_tendsto' ly fun n => lintegral_mono (by' n))
  have h3 := ((ENNReal.tendsto_toReal xt).comp lx).sub ((ENNReal.tendsto_toReal yt).comp ly)
  have h4 := tendsto_nhds_unique h3 hlim
  exact (ENNReal.toReal_eq_toReal_iff' xt yt).1 (sub_eq_zero.1 h4)

end CriticalFK.P465

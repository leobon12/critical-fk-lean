import CriticalFK.P166Run

/-! P483: couplings whose starts depend on one more uniform number `u`. For almost every `u` the starts converge;
then one subsequence and one sample space work for the mixture: near optimal kernels and dominated convergence in `u`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical unitInterval
namespace CriticalFK.P483
open P166

variable {W V B Z : Type} [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace B] [MeasurableSpace Z]

/-- Continuum record and seeds, given the uniform number. -/
def mixKernel (S : Sys W V B Z) (z : I → Z) (hz : Measurable z) : Kernel I (V × Seeds) :=
  ⟨fun u => pairKernel S (z u), (measurable_pairKernel S).comp hz⟩
instance (S : Sys W V B Z) (z : I → Z) (hz : Measurable z) : IsMarkovKernel (mixKernel S z hz) :=
  ⟨fun u => pairKernel_prob S (z u)⟩

def mixLaw (S : Sys W V B Z) (z : I → Z) (hz : Measurable z) : Measure (I × (V × Seeds)) :=
  (volume : Measure I) ⊗ₘ mixKernel S z hz
instance (S : Sys W V B Z) (z : I → Z) (hz : Measurable z) : IsProbabilityMeasure (mixLaw S z hz) := by
  unfold mixLaw; infer_instance

/-- The record drawn with the seed number `n`. -/
def draw (ψ : (B × Z × V) × I → W) (b : I → B) (z : I → Z) (n : ℕ) (y : I × (V × Seeds)) : W :=
  ψ ((b y.1, z y.1, y.2.1), y.2.2 n)

lemma measurable_draw {ψ : (B × Z × V) × I → W} (hψ : Measurable ψ) {b : I → B} (hb : Measurable b) {z : I → Z}
    (hz : Measurable z) (n : ℕ) : Measurable (draw ψ b z n) :=
  hψ.comp (((hb.comp measurable_fst).prodMk ((hz.comp measurable_fst).prodMk
    measurable_snd.fst)).prodMk ((measurable_pi_apply n).comp measurable_snd.snd))

lemma draw_law (S : Sys W V B Z) {ψ : (B × Z × V) × I → W} (hψ : Measurable ψ)
    (H : ∀ b z, (S.κ' z).bind (fun v => (volume : Measure I).map fun t => ψ ((b, z, v), t)) = S.κ b)
    (b : I → B) (z : I → Z) (n : ℕ) (u : I) :
    (pairKernel S (z u)).map (fun q => draw ψ b z n (u, q)) = S.κ (b u) := by
  set c := b u
  set x := z u
  have := S.prob' x
  have hf : Measurable fun q : V × Seeds => ψ ((c, x, q.1), q.2 n) :=
    hψ.comp (((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk
      ((measurable_pi_apply n).comp measurable_snd)))
  have hm : Measurable fun v => (volume : Measure I).map fun t => ψ ((c, x, v), t) :=
    P165.measurable_map_param (μ := fun _ : V => (volume : Measure I)) measurable_const
      (fun _ => prob_le_one) (Ψ := fun p : V × I => ψ ((c, x, p.1), p.2))
      (hψ.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))
  change (pairKernel S x).map (fun q => ψ ((c, x, q.1), q.2 n)) = S.κ c
  rw [← H c x]
  ext A hA
  rw [Measure.map_apply hf hA, pairKernel, Measure.prod_apply (hf hA), Measure.bind_apply hA hm.aemeasurable]
  refine lintegral_congr fun v => ?_
  have hv : Measurable fun t => ψ ((c, x, v), t) := hψ.comp measurable_prodMk_left
  rw [Measure.map_apply hv hA, ← seed_eval n, Measure.map_apply (measurable_pi_apply n) (hv hA)]
  rfl

/-- The score of the drawn record. -/
def cost (S : Sys W V B Z) (ψ : (B × Z × V) × I → W) (P : ℝ) (b : I → B) (z : I → Z) (n : ℕ)
    (y : I × (V × Seeds)) : ℝ≥0∞ := S.score n P (b y.1) (draw ψ b z n y, code n (S.cells y.2.1))

lemma measurable_cost [Countable B] [DiscreteMeasurableSpace B] (S : Sys W V B Z) {ψ : (B × Z × V) × I → W}
    (hψ : Measurable ψ) (P : ℝ) {b : I → B} (hb : Measurable b) {z : I → Z} (hz : Measurable z) (n : ℕ) :
    Measurable (cost S ψ P b z n) := by
  have h1 : Measurable fun q : B × (W × ℕ) => S.score n P q.1 q.2 :=
    measurable_from_prod_countable_right fun b => S.measurable_score n P b
  exact h1.comp ((hb.comp measurable_fst).prodMk ((measurable_draw hψ hb hz n).prodMk
    ((measurable_code n).comp (S.measurable_cells.comp measurable_snd.fst))))

lemma cost_mean [Countable B] [DiscreteMeasurableSpace B] (S : Sys W V B Z) {ψ : (B × Z × V) × I → W}
    (hψ : Measurable ψ) (P : ℝ) {b : I → B} (hb : Measurable b) {z : I → Z} (hz : Measurable z) (n : ℕ) (u : I) :
    ∫⁻ q, cost S ψ P b z n (u, q) ∂pairKernel S (z u) =
      ∫⁻ v, ∫⁻ t, S.score n P (b u) (ψ ((b u, z u, v), t), code n (S.cells v)) ∂(volume : Measure I) ∂S.κ' (z u) := by
  have := S.prob' (z u)
  have hm : Measurable fun q : V × Seeds => cost S ψ P b z n (u, q) :=
    (measurable_cost S hψ P hb hz n).comp measurable_prodMk_left
  rw [pairKernel, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun v => ?_
  have h1 : Measurable fun t : I => S.score n P (b u) (ψ ((b u, z u, v), t), code n (S.cells v)) :=
    (S.measurable_score n _ _).comp ((hψ.comp measurable_prodMk_left).prodMk measurable_const)
  rw [← seed_eval n, lintegral_map h1 (measurable_pi_apply n)]
  rfl

/-- **Coupling with random starts.** -/
theorem mixed (S : Sys W V B Z) [StandardBorelSpace W] [Nonempty W] [Countable B] [DiscreteMeasurableSpace B]
    (hA : S.Approx) {P : ℕ → ℝ} {b : ℕ → I → B} (hb : ∀ n, Measurable (b n)) {z : I → Z} (hz : Measurable z)
    (hc : ∀ᵐ u : I, S.Conv P (fun n => b n u) (z u)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∃ w : ℕ → I × (V × Seeds) → W, (∀ n, Measurable (w n)) ∧
      (∀ n u, (pairKernel S (z u)).map (fun q => w n (u, q)) = S.κ (b (m n) u)) ∧
      ∀ᵐ y ∂mixLaw S z hz, S.Marked (P ∘ m) (fun n => b (m n) y.1) (fun n => w n y) y.2.1 := by
  choose ψ hψ H using fun n => exists_sampler S n (P n) (tol_ne n)
  let s : ℕ → I × (V × Seeds) → ℝ≥0∞ := fun n => cost S (ψ n) (P n) (b n) z n
  have hs : ∀ n, Measurable (s n) := fun n => measurable_cost S (hψ n) _ (hb n) hz n
  have hmean : Tendsto (fun n => ∫⁻ y, s n y ∂mixLaw S z hz) atTop (𝓝 0) := by
    have e : ∀ n, ∫⁻ y, s n y ∂mixLaw S z hz = ∫⁻ u, ∫⁻ q, s n (u, q) ∂mixKernel S z hz u := fun n =>
      Measure.lintegral_compProd (hs n)
    simp_rw [e]
    have hd := tendsto_lintegral_of_dominated_convergence (μ := (volume : Measure I)) (fun _ => (1 : ℝ≥0∞))
      (F := fun n u => ∫⁻ q, s n (u, q) ∂mixKernel S z hz u) (f := fun _ => 0)
      (fun n => (hs n).lintegral_kernel_prod_right') (fun n => .of_forall fun u => ?_) (by simp) ?_
    · simpa using hd
    · refine (lintegral_mono fun q => S.score_le_one _ _ _ _).trans ?_
      simp
    · filter_upwards [hc] with u hu
      refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
      have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
      filter_upwards [S.cost hA hu hε2, tol_tendsto.eventually_le_const (pos_iff_ne_zero.2 hε2)] with n h1 h2
      have h3 : ∫⁻ q, s n (u, q) ∂mixKernel S z hz u ≤ _ :=
        (cost_mean S (hψ n) (P n) (hb n) hz n u).le.trans (H n (b n u) (z u)).2
      exact h3.trans ((add_le_add (h1 n) h2).trans (ENNReal.add_halves ε).le)
  obtain ⟨m, hm, hae⟩ := exists_ae_subseq hs hmean
  refine ⟨m, hm, fun n => draw (ψ (m n)) (b (m n)) z (m n), fun n => measurable_draw (hψ _) (hb _) hz _,
    fun n u => draw_law S (hψ (m n)) (fun b z => (H (m n) b z).1) _ _ _ u, ?_⟩
  filter_upwards [hae] with y hy
  exact S.marked_of_score hm.tendsto_atTop hy

end CriticalFK.P483

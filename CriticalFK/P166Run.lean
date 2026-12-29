import CriticalFK.P166Master

/-! Laws and costs of the records drawn on the common sample space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical unitInterval
namespace CriticalFK.P166
open S08

variable {W V B Z : Type} [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace B]
  [MeasurableSpace Z]

def tol (n : ℕ) : ℝ≥0∞ := ((n : ℝ≥0∞) + 1)⁻¹
lemma tol_ne (n : ℕ) : tol n ≠ 0 := by unfold tol; simp
lemma tol_tendsto : Tendsto tol atTop (𝓝 0) :=
  ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1) |>.congr fun n => by simp [tol]

/-- Continuum record and seeds of one step. -/
def pairKernel (S : Sys W V B Z) (x : Z) : Measure (V × Seeds) := (S.κ' x).prod seedLaw

lemma pairKernel_prob (S : Sys W V B Z) (x : Z) : IsProbabilityMeasure (pairKernel S x) := by
  have := S.prob' x
  unfold pairKernel; infer_instance

lemma measurable_pairKernel (S : Sys W V B Z) : Measurable (pairKernel S) := by
  let κ : Kernel Z V := ⟨S.κ', S.meas'⟩
  have hκ : IsMarkovKernel κ := ⟨S.prob'⟩
  have : pairKernel S = fun x => (κ ×ₖ Kernel.const Z seedLaw) x := by
    funext x; rw [Kernel.prod_apply, Kernel.const_apply]; rfl
  rw [this]; exact Kernel.measurable _

/-- Data read from the past. -/
structure Past (P : ℕ → ℝ) (b : ℕ → ℕ → (ℕ → W) → B) (z : ℕ → (ℕ → V) → Z) : Prop where
  pb : ∀ n, PastDependent (b n)
  pz : PastDependent z
  mb : ∀ n i, Measurable (b n i)
  mz : ∀ i, Measurable (z i)

structure Run (S : Sys W V B Z) (eW : W) (eV : V) (P : ℕ → ℝ) (b : ℕ → ℕ → (ℕ → W) → B)
    (z : ℕ → (ℕ → V) → Z) where
  past : Past P b z
  ψ : ℕ → (B × Z × V) × I → W
  hψ : ∀ n, Measurable (ψ n)
  law : ∀ n b z, (S.κ' z).bind (fun v => (volume : Measure I).map fun t => ψ n ((b, z, v), t)) = S.κ b
  cost : ∀ n b z, ∫⁻ v, ∫⁻ t, S.score n (P n) b (ψ n ((b, z, v), t), code n (S.cells v))
      ∂(volume : Measure I) ∂S.κ' z ≤
    bestCost (S.κ b) (fun j => (S.κ' z).map (fun v => code n (S.cells v)) {j}) (S.score n (P n) b)
      + tol n
  μ : Measure (ℕ → V × Seeds)
  prob : IsProbabilityMeasure μ
  step : ∀ i, StepLaw μ (trunc (eV, 0) i) (fun y => y i)
    (fun a => pairKernel S (z i fun j => (a j).1))

lemma measurable_fsts : Measurable fun (y : ℕ → V × Seeds) (i : ℕ) => (y i).1 :=
  Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)

theorem exists_run (S : Sys W V B Z) [StandardBorelSpace W] [Nonempty W] [Countable B]
    [DiscreteMeasurableSpace B] (eW : W) (eV : V) {P : ℕ → ℝ} {b : ℕ → ℕ → (ℕ → W) → B}
    {z : ℕ → (ℕ → V) → Z} (h : Past P b z) : Nonempty (Run S eW eV P b z) := by
  choose ψ hψ H using fun n => exists_sampler S n (P n) (tol_ne n)
  obtain ⟨μ, h1, h2⟩ := exists_infinite (E := V × Seeds) (eV, 0)
    (K := fun i a => pairKernel S (z i fun j => (a j).1))
    (fun i => (measurable_pairKernel S).comp ((h.mz i).comp measurable_fsts))
    (fun i a => pairKernel_prob S _)
  exact ⟨⟨h, ψ, hψ, fun n b z => (H n b z).1, fun n b z => (H n b z).2, μ, h1, h2⟩⟩

namespace Run
variable {S : Sys W V B Z} {eW : W} {eV : V} {P : ℕ → ℝ} {b : ℕ → ℕ → (ℕ → W) → B}
  {z : ℕ → (ℕ → V) → Z} (R : Run S eW eV P b z)

/-- Discrete records at the level `n`. -/
def w (n : ℕ) (y : ℕ → V × Seeds) : ℕ → W := rec' eW (b n) z (R.ψ n) n y
def v (_ : Run S eW eV P b z) (y : ℕ → V × Seeds) : ℕ → V := fun i => (y i).1

lemma measurable_w (n : ℕ) : Measurable (R.w n) :=
  measurable_rec eW (b n) z (R.ψ n) n (R.past.mb n) R.past.mz (R.hψ n)

lemma measurable_v : Measurable R.v := measurable_fsts

include R in
lemma mKd (i : ℕ) : Measurable fun a : ℕ → V × Seeds => pairKernel S (z i fun j => (a j).1) :=
  (measurable_pairKernel S).comp ((R.past.mz i).comp measurable_fsts)

lemma law_v (d : ℕ) : R.μ.map (fun y => trunc eV d (R.v y)) =
    sequentialLaw eV (fun i v => S.κ' (z i v)) d := by
  have := R.prob
  have hm : ∀ i, Measurable fun v => S.κ' (z i v) := fun i => S.meas'.comp (R.past.mz i)
  have h1 : ∀ i v, S.κ' (z i v) univ ≤ 1 := fun i v => by
    have := S.prob' (z i v); exact prob_le_one
  refine sequential_of_steps eV hm h1 R.measurable_v d fun i _ => ?_
  have H := (R.step i).image (measurable_trunc _ i) (measurable_pi_apply i) (R.mKd i)
    (fun a => by have := pairKernel_prob S (z i fun j => (a j).1); exact prob_le_one)
    (g := fun (a : ℕ → V × Seeds) (j : ℕ) => (a j).1) measurable_fsts
    (Φ := fun p => p.2.1) (measurable_fst.comp measurable_snd) (hm i) (h1 i) fun a => by
      change (pairKernel S _).map Prod.fst = _
      unfold pairKernel
      simp
  have e : (fun y : ℕ → V × Seeds => trunc eV i (R.v y)) =
      fun y (j : ℕ) => (trunc ((eV, 0) : V × Seeds) i y j).1 := by
    funext y j; unfold trunc v; split_ifs <;> rfl
  rw [e]; exact H

lemma draw_law (n i : ℕ) (a : ℕ → V × Seeds) :
    (pairKernel S (z i fun j => (a j).1)).map (fun q => draw eW (b n) z (R.ψ n) n i (a, q)) =
      S.κ (b n i (recs eW (b n) z (R.ψ n) n i a)) := by
  set x := z i fun j => (a j).1 with hx
  set c := b n i (recs eW (b n) z (R.ψ n) n i a) with hc
  have := S.prob' x
  have hf : Measurable fun q : V × Seeds => R.ψ n ((c, x, q.1), q.2 n) :=
    (R.hψ n).comp (((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk
      ((measurable_pi_apply n).comp measurable_snd)))
  have hm : Measurable fun v => (volume : Measure I).map fun t => R.ψ n ((c, x, v), t) :=
    P165.measurable_map_param (μ := fun _ : V => (volume : Measure I)) measurable_const
      (fun _ => prob_le_one) (Ψ := fun p : V × I => R.ψ n ((c, x, p.1), p.2))
      ((R.hψ n).comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk
        measurable_snd))
  rw [← R.law n c x]
  change (pairKernel S x).map (fun q => R.ψ n ((c, x, q.1), q.2 n)) = _
  ext A hA
  rw [Measure.map_apply hf hA, pairKernel, Measure.prod_apply (hf hA), Measure.bind_apply hA hm.aemeasurable]
  refine lintegral_congr fun v => ?_
  have hv : Measurable fun t => R.ψ n ((c, x, v), t) := (R.hψ n).comp measurable_prodMk_left
  rw [Measure.map_apply hv hA, ← seed_eval n, Measure.map_apply (measurable_pi_apply n) (hv hA)]
  rfl

lemma measurable_draw' (n i : ℕ) : Measurable (draw eW (b n) z (R.ψ n) n i) :=
  measurable_draw eW (b n) z (R.ψ n) n (R.past.mb n) R.past.mz (R.hψ n) i

lemma measurable_recs' (n i : ℕ) : Measurable (recs eW (b n) z (R.ψ n) n i) :=
  measurable_recs eW (b n) z (R.ψ n) n (R.past.mb n) R.past.mz (R.hψ n) i

lemma law_w [DiscreteMeasurableSpace B] (n d : ℕ) : R.μ.map (fun y => trunc eW d (R.w n y)) =
    sequentialLaw eW (fun i w => S.κ (b n i w)) d := by
  have := R.prob
  have hm : ∀ i, Measurable fun w => S.κ (b n i w) := fun i =>
    (Measurable.of_discrete (f := S.κ)).comp (R.past.mb n i)
  have h1 : ∀ i w, S.κ (b n i w) univ ≤ 1 := fun i w => by
    have := S.prob (b n i w); exact prob_le_one
  refine sequential_of_steps eW hm h1 (R.measurable_w n) d fun i _ => ?_
  have H := (R.step i).image (measurable_trunc _ i) (measurable_pi_apply i) (R.mKd i)
    (fun a => by have := pairKernel_prob S (z i fun j => (a j).1); exact prob_le_one)
    (R.measurable_recs' n i) (R.measurable_draw' n i) (hm i) (h1 i) (R.draw_law n i)
  have e1 : (fun y : ℕ → V × Seeds => trunc eW i (R.w n y)) =
      fun y => recs eW (b n) z (R.ψ n) n i (trunc (eV, 0) i y) := by
    funext y
    rw [recs_trunc eW (b n) z (R.ψ n) n R.past.pz _ y i i le_rfl, recs_eq]; rfl
  have e2 : (fun y : ℕ → V × Seeds => R.w n y i) =
      fun y => draw eW (b n) z (R.ψ n) n i (trunc (eV, 0) i y, y i) := by
    funext y; exact rec_eq_draw eW (b n) z (R.ψ n) n R.past.pz _ y i
  rw [e1, e2]; exact H

/-- Data of the step `i` at the level `n`. -/
def dat (n i : ℕ) (y : ℕ → V × Seeds) : B := b n i (R.w n y)
def dat' (_ : Run S eW eV P b z) (i : ℕ) (y : ℕ → V × Seeds) : Z := z i fun j => (y j).1

/-- Score of the step `i` at the level `n`. -/
def s (n i : ℕ) (y : ℕ → V × Seeds) : ℝ≥0∞ :=
  S.score n (P n) (R.dat n i y) (R.w n y i, code n (S.cells (R.v y i)))

def best (n i : ℕ) (y : ℕ → V × Seeds) : ℝ≥0∞ :=
  bestCost (S.κ (R.dat n i y)) (fun j => (S.κ' (R.dat' i y)).map (fun v => code n (S.cells v)) {j})
    (S.score n (P n) (R.dat n i y))

lemma measurable_s [Countable B] [DiscreteMeasurableSpace B] (n i : ℕ) : Measurable (R.s n i) := by
  have h : Measurable fun q : B × (W × ℕ) => S.score n (P n) q.1 q.2 :=
    measurable_from_prod_countable_right fun b => S.measurable_score n (P n) b
  exact h.comp (((R.past.mb n i).comp (R.measurable_w n)).prodMk
    (((measurable_pi_apply i).comp (R.measurable_w n)).prodMk (((measurable_code n).comp
      S.measurable_cells).comp ((measurable_pi_apply i).comp R.measurable_v))))

/-- **Mean score of a step.** -/
theorem mean_le [Countable B] [DiscreteMeasurableSpace B] (n i : ℕ) :
    ∃ D : (ℕ → V × Seeds) → ℝ≥0∞, Measurable D ∧ (∀ y, D y ≤ 1) ∧ (∀ y, D y ≤ R.best n i y + tol n) ∧
      (∫⁻ y, R.s n i y ∂(R.μ)) = ∫⁻ y, D y ∂(R.μ) := by
  let rc : (ℕ → V × Seeds) → ℕ → W := recs eW (b n) z (R.ψ n) n i
  let F : (ℕ → V × Seeds) × (V × Seeds) → ℝ≥0∞ := fun q =>
    S.score n (P n) (b n i (rc q.1)) (draw eW (b n) z (R.ψ n) n i q, code n (S.cells q.2.1))
  have hF : Measurable F := by
    have h : Measurable fun q : B × (W × ℕ) => S.score n (P n) q.1 q.2 :=
      measurable_from_prod_countable_right fun b => S.measurable_score n (P n) b
    exact h.comp ((((R.past.mb n i).comp (R.measurable_recs' n i)).comp measurable_fst).prodMk
      ((R.measurable_draw' n i).prodMk (((measurable_code n).comp S.measurable_cells).comp
        (measurable_fst.comp measurable_snd))))
  have hp : ∀ a : ℕ → V × Seeds, IsProbabilityMeasure (pairKernel S (z i fun j => (a j).1)) :=
    fun a => pairKernel_prob S _
  have hrc : ∀ y, b n i (rc (trunc (eV, 0) i y)) = R.dat n i y := by
    intro y
    simp only [rc]
    rw [recs_trunc eW (b n) z (R.ψ n) n R.past.pz _ y i i le_rfl, recs_eq]
    exact R.past.pb n i _ _ fun j hj => trunc_apply eW hj _
  have hzz : ∀ y, z i (fun j => (trunc ((eV, 0) : V × Seeds) i y j).1) = R.dat' i y := by
    intro y
    exact R.past.pz i _ _ fun j hj => by rw [trunc_apply _ hj]
  have hsF : ∀ y, R.s n i y = F (trunc (eV, 0) i y, y i) := by
    intro y
    simp only [F, hrc]
    unfold s
    have : R.w n y i = draw eW (b n) z (R.ψ n) n i (trunc (eV, 0) i y, y i) :=
      rec_eq_draw eW (b n) z (R.ψ n) n R.past.pz _ y i
    rw [this]; rfl
  let κ : Kernel (ℕ → V × Seeds) (V × Seeds) := ⟨_, R.mKd i⟩
  have hκ : IsMarkovKernel κ := ⟨hp⟩
  have hint : Measurable fun a => ∫⁻ q, F (a, q) ∂pairKernel S (z i fun j => (a j).1) :=
    hF.lintegral_kernel_prod_right' (κ := κ)
  refine ⟨fun y => ∫⁻ q, F (trunc (eV, 0) i y, q) ∂pairKernel S
    (z i fun j => (trunc ((eV, 0) : V × Seeds) i y j).1), hint.comp (measurable_trunc _ i),
    fun y => ?_, fun y => ?_, ?_⟩
  · have := hp (trunc (eV, 0) i y)
    calc _ ≤ ∫⁻ _, 1 ∂pairKernel S (z i fun j => (trunc ((eV, 0) : V × Seeds) i y j).1) :=
          lintegral_mono fun q => S.score_le_one _ _ _ _
      _ = 1 := by simp
  · have hb := R.cost n (R.dat n i y) (R.dat' i y)
    refine le_trans (le_of_eq ?_) hb
    have := S.prob' (R.dat' i y)
    have hFy : Measurable fun q => F (trunc (eV, 0) i y, q) := hF.comp measurable_prodMk_left
    beta_reduce
    rw [hzz, pairKernel, lintegral_prod _ hFy.aemeasurable]
    refine lintegral_congr fun v => ?_
    have hm : Measurable fun t : I => S.score n (P n) (R.dat n i y)
        (R.ψ n ((R.dat n i y, R.dat' i y, v), t), code n (S.cells v)) :=
      (S.measurable_score _ _ _).comp (((R.hψ n).comp measurable_prodMk_left).prodMk measurable_const)
    rw [← seed_eval n, lintegral_map hm (measurable_pi_apply n)]
    refine lintegral_congr fun t => ?_
    simp only [F, draw, hzz]
    have hrc' := hrc y
    simp only [rc] at hrc' ⊢
    rw [hrc']
  · rw [lintegral_congr hsF]
    exact (R.step i).lintegral (measurable_trunc _ i) (measurable_pi_apply i) (R.mKd i)
      (fun a => (hp a).measure_univ.le) hF
end Run

end CriticalFK.P166

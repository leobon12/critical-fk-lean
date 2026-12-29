import CriticalFK.P883Map
import CriticalFK.P883Ratio
import CriticalFK.P322Ratios

/-! P883: joint limit of the raw blocks and of their atomic likelihood (Gap2 of P597). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P883
open I01 P597

theorem countFactor_pos (ρ x : ℝ) : 0 < countFactor ρ x := div_pos (Real.exp_pos _) (Real.exp_pos _)

theorem countFactor_tendsto {ρ x : ℕ → ℝ} {ρ₀ x₀ : ℝ} (h0 : 0 < ρ₀) (hρ : Tendsto ρ atTop (𝓝 ρ₀))
    (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n => countFactor (ρ n) (x n)) atTop (𝓝 (countFactor ρ₀ x₀)) := by
  refine Tendsto.div ?_ ?_ (Real.exp_pos _).ne'
  · exact (Real.continuous_exp.tendsto _).comp
      ((((hx.div hρ h0.ne').sub_const 1).pow 2).neg.div_const 2)
  · exact (Real.continuous_exp.tendsto _).comp (((hx.sub_const 1).pow 2).neg.div_const 2)

/-- The explicit likelihood along convergent data. -/
theorem dens_tendsto {d s t k : ℕ} {A B ρ τ : ℕ → ℝ} {A₀ B₀ ρ₀ τ₀ : ℝ}
    {S S' : ℕ → (Fin d → ℝ) → ℝ} {S₀ S₀' : (Fin d → ℝ) → ℝ}
    {x : ℕ → (Fin d → ℝ) × (Fin s → ℝ) × (Fin t → ℝ)} {x₀ : (Fin d → ℝ) × (Fin s → ℝ) × (Fin t → ℝ)}
    (hρ₀ : 0 < ρ₀) (hτ₀ : 0 < τ₀) (hA : Tendsto A atTop (𝓝 A₀)) (hB : Tendsto B atTop (𝓝 B₀))
    (hρ : Tendsto ρ atTop (𝓝 ρ₀)) (hτ : Tendsto τ atTop (𝓝 τ₀)) (hx : Tendsto x atTop (𝓝 x₀))
    (hS : Tendsto (fun n => S n (x n).1) atTop (𝓝 (S₀ x₀.1)))
    (hS' : ∀ y : ℕ → Fin d → ℝ, Tendsto y atTop (𝓝 (ρ₀⁻¹ • x₀.1)) →
      Tendsto (fun n => S' n (y n)) atTop (𝓝 (S₀' (ρ₀⁻¹ • x₀.1))))
    (hp : 0 < S₀' (ρ₀⁻¹ • x₀.1)) :
    Tendsto (fun n => dens k (A n) (B n) (ρ n) (τ n) (S n) (S' n) (x n)) atTop
      (𝓝 (dens k A₀ B₀ ρ₀ τ₀ S₀ S₀' x₀)) := by
  have h1 : Tendsto (fun n => (x n).1) atTop (𝓝 x₀.1) := (continuous_fst.tendsto _).comp hx
  have h2 : ∀ i, Tendsto (fun n => (x n).2.1 i) atTop (𝓝 (x₀.2.1 i)) := fun i =>
    ((show Continuous fun z : (Fin d → ℝ) × (Fin s → ℝ) × (Fin t → ℝ) => z.2.1 i by
      fun_prop).tendsto _).comp hx
  have h3 : ∀ i, Tendsto (fun n => (x n).2.2 i) atTop (𝓝 (x₀.2.2 i)) := fun i =>
    ((show Continuous fun z : (Fin d → ℝ) × (Fin s → ℝ) × (Fin t → ℝ) => z.2.2 i by
      fun_prop).tendsto _).comp hx
  have hy : Tendsto (fun n => (ρ n)⁻¹ • (x n).1) atTop (𝓝 (ρ₀⁻¹ • x₀.1)) :=
    (hρ.inv₀ hρ₀.ne').smul h1
  refine ((tendsto_finsetProd _ fun i _ => hA.mul (countFactor_tendsto hτ₀ hτ (h2 i))).mul
    (tendsto_finsetProd _ fun i _ => hB.mul (countFactor_tendsto hρ₀ hρ (h3 i)))).mul
    (((P310.gaussian_tendsto one_pos tendsto_const_nhds tendsto_const_nhds hy).div
      (P310.gaussian_tendsto one_pos tendsto_const_nhds tendsto_const_nhds h1)
      (P310.gaussian_pos _ _ _).ne').mul
      (hS.div ((hρ.pow k).mul (hS' _ hy)) (mul_pos (pow_pos hρ₀ k) hp).ne'))

theorem dens_measurable {d s t k : ℕ} {A B ρ τ : ℝ} {S S' : (Fin d → ℝ) → ℝ} (hS : Measurable S)
    (hS' : Measurable S') : Measurable (dens (s := s) (t := t) k A B ρ τ S S') := by
  have hg : Measurable (S13.gaussian (0 : Fin d → ℝ) 1) := by
    refine Continuous.measurable ?_
    unfold S13.gaussian; fun_prop
  have hs : Measurable fun x : (Fin d → ℝ) × (Fin s → ℝ) × (Fin t → ℝ) => ρ⁻¹ • x.1 :=
    (continuous_fst.const_smul ρ⁻¹).measurable
  have h1 : Measurable fun x : (Fin d → ℝ) × (Fin s → ℝ) × (Fin t → ℝ) =>
      (∏ i, A * countFactor τ (x.2.1 i)) * ∏ j, B * countFactor ρ (x.2.2 j) := by
    unfold countFactor; fun_prop
  exact h1.mul (((hg.comp hs).div (hg.comp measurable_fst)).mul
    ((hS.comp measurable_fst).div ((hS'.comp hs).const_mul _)))

variable (c : FiniteChartCode) (b : Fin c.blocks)

/-- The limiting normalizer of the completion. -/
def limitSum (a : Fin (c.dim b) → ℝ) : ℝ :=
  S13.gaussianNormalizer (latticeMap (fibreLattice c b)) a 0 1

/-- **The limiting likelihood**: a positive continuous function of finitely many coordinates. -/
def limitDens (r : ℝ) : Coord c b → ℝ :=
  dens (Module.finrank ℤ (fibreLattice c b)) r⁻¹ r⁻¹ r r (limitSum c b) (limitSum c b)

theorem limitSum_pos (a : Fin (c.dim b) → ℝ) : 0 < limitSum c b a :=
  P310.normalizer_pos _ (latticeMap_injective _) a 0 one_pos

theorem limitDens_pos {r : ℝ} (hr : 0 < r) (x : Coord c b) : 0 < limitDens c b r x := by
  unfold limitDens dens
  have h := limitSum_pos c b
  have h1 := fun y : Fin (c.dim b) → ℝ => P310.gaussian_pos 0 1 y
  exact mul_pos (mul_pos
    (Finset.prod_pos fun _ _ => mul_pos (inv_pos.2 hr) (countFactor_pos _ _))
    (Finset.prod_pos fun _ _ => mul_pos (inv_pos.2 hr) (countFactor_pos _ _)))
    (mul_pos (div_pos (h1 _) (h1 _)) (div_pos (h _) (mul_pos (pow_pos hr _) (h _))))

theorem limitDens_continuous {r : ℝ} (hr : 0 < r) : Continuous (limitDens c b r) := by
  have hN : ∀ (y : ℕ → Fin (c.dim b) → ℝ) (y₀ : Fin (c.dim b) → ℝ), Tendsto y atTop (𝓝 y₀) →
      Tendsto (fun n => limitSum c b (y n)) atTop (𝓝 (limitSum c b y₀)) := fun y y₀ h =>
    P310.normalizer_tendsto _ (latticeMap_injective _) one_pos h tendsto_const_nhds tendsto_const_nhds
  refine continuous_iff_seqContinuous.2 fun x x₀ hx => ?_
  exact dens_tendsto (S := fun _ => limitSum c b) (S' := fun _ => limitSum c b) hr hr
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds hx
    (hN _ _ ((continuous_fst.tendsto _).comp hx)) (fun y hy => hN y _ hy) (limitSum_pos c b _)

theorem finiteDens_measurable (P P' : ℝ) : Measurable (finiteDens c b P P') :=
  dens_measurable (affineSum_measurable _ _) (affineSum_measurable _ _)

theorem peeling_atTop {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) :
    Tendsto (fun j => F05.peelingTime (P j)) atTop atTop := by
  have h : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_pos (Real.log_pos hx) (by linarith)
    exact (tendsto_inv_nhdsGT_zero.comp h2).congr fun x => inv_div _ _
  have hpi : 0 < Real.pi ^ 2 / 2 := by positivity
  refine ((h.comp hP).const_mul_atTop hpi).congr fun j => ?_
  simp only [Function.comp_apply, F05.peelingTime]
  ring

/-- The likelihoods converge along convergent parameters. -/
theorem finiteDens_tendsto {P P' : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hP : Tendsto P atTop atTop)
    (hP' : Tendsto P' atTop atTop) (h : Tendsto (fun j => P' j / P j) atTop (𝓝 r))
    {x : ℕ → Coord c b} {x₀ : Coord c b} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n => finiteDens c b (P n) (P' n) (x n)) atTop (𝓝 (limitDens c b r x₀)) := by
  have hS : ∀ {Q : ℕ → ℝ}, Tendsto Q atTop atTop → ∀ (y : ℕ → Fin (c.dim b) → ℝ)
      (y₀ : Fin (c.dim b) → ℝ), Tendsto y atTop (𝓝 y₀) →
      Tendsto (fun n => affineSum (fibreLattice c b) (Q n) (y n)) atTop (𝓝 (limitSum c b y₀)) := by
    intro Q hQ y y₀ hy
    simp only [affineSum_eq]
    exact P310.affineSum_tendsto _ (latticeMap_injective _) hQ one_pos hy tendsto_const_nhds
      tendsto_const_nhds
  have hτ := P322.peeling_ratio hr hP h
  exact dens_tendsto (S := fun n => affineSum (fibreLattice c b) (P n))
    (S' := fun n => affineSum (fibreLattice c b) (P' n)) hr hr
    (total_ratio hr (peeling_atTop hP) (peeling_atTop hP') hτ) (total_ratio hr hP hP' h) h hτ hx
    (hS hP _ _ ((continuous_fst.tendsto _).comp hx)) (fun y hy => hS hP' y _ hy) (limitSum_pos c b _)

/-- Gap2 of P597, without any hypothesis on Gaussian sums (they are proved in P310). -/
theorem joint_limit (d : ReferenceProblem) (hd : d.Valid) :
    S03.WeakLimit d.lift
      (d.old.map fun z => (z, limitDens d.c d.b d.r (coord d.c d.b z.1))) := by
  obtain ⟨hr, hP, hP', hratio, hF, hc, hold, -⟩ := hd
  have hprob : ∀ j, IsProbabilityMeasure (referencePairLaw d.c d.b (d.P j) (d.F j d.c d.b)) :=
    fun j => P551.BlockReferenceProbability_of P967.readout_borel d.c d.b _ _ (hF j d.c d.b)
  have hφ : Continuous fun z : Pair => coord d.c d.b z.1 := (coord_continuous _ _).comp continuous_fst
  have hw := lift_weak hprob (probability_of_weak hprob hold) hold hφ
    (V := fun j => finiteDens d.c d.b (d.P j) (d.P' j)) (fun j => finiteDens_measurable _ _ _ _)
    (limitDens_continuous d.c d.b hr) fun k x x₀ hk hx =>
      finiteDens_tendsto d.c d.b hr (hP.comp hk) (hP'.comp hk) (hratio.comp hk) hx
  have hb (Q : ℝ) : IsProbabilityMeasure (referenceBlockLaw d.c d.b Q) :=
    P529.D7_14_actual_of d.c d.b Q
  have hs := P551.blockSeeds_probability
  have heq : ∀ᶠ j in atTop, (referencePairLaw d.c d.b (d.P j) (d.F j d.c d.b)).map
      (fun z => (z, finiteDens d.c d.b (d.P j) (d.P' j) (coord d.c d.b z.1))) = d.lift j := by
    filter_upwards [hP.eventually_gt_atTop 1, hP'.eventually_gt_atTop 1] with j h1 h2
    have hm : Measurable fun z : Pair =>
        (z, finiteDens d.c d.b (d.P j) (d.P' j) (coord d.c d.b z.1)) :=
      measurable_id.prodMk ((finiteDens_measurable _ _ _ _).comp hφ.measurable)
    rw [referencePairLaw, Measure.map_map hm (P882.read_measurable d hF j), ReferenceProblem.lift]
    refine Measure.map_congr ?_
    have ha : ∀ᵐ a ∂referenceBlockLaw d.c d.b (d.P j),
        rawLikelihood d.c d.b (d.P j) (d.P' j) a =
          finiteDens d.c d.b (d.P j) (d.P' j) (coord d.c d.b (blockParameter a (d.P j))) :=
      ae_iff_of_countable.2 fun a h => likelihood_eq d.c d.b hc h1 h2 a h
    have hz : ∀ᵐ z ∂augmentedReferenceLaw d.c d.b (d.P j),
        rawLikelihood d.c d.b (d.P j) (d.P' j) z.1 =
          finiteDens d.c d.b (d.P j) (d.P' j) (coord d.c d.b (blockParameter z.1 (d.P j))) :=
      Measure.quasiMeasurePreserving_fst.ae ha
    filter_upwards [hz] with z h
    simp only [Function.comp_apply, h]
  refine ⟨fun j => ?_, hw.2.1, fun f => (hw.2.2 f).congr' ?_⟩
  · have : IsProbabilityMeasure (augmentedReferenceLaw d.c d.b (d.P j)) := by
      unfold augmentedReferenceLaw; infer_instance
    unfold ReferenceProblem.lift; infer_instance
  · filter_upwards [heq] with j hj
    rw [hj]

theorem Gap2_of : CriticalFK.P597.Gap2 := fun _ d hd =>
  ⟨fun s => limitDens d.c d.b d.r (coord d.c d.b s),
    ((limitDens_continuous d.c d.b hd.1).comp (coord_continuous _ _)).measurable,
    ae_of_all _ fun _ => limitDens_pos d.c d.b hd.1 _, joint_limit d hd⟩

end CriticalFK.P883

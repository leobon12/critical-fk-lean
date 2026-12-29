import CriticalFK.P1183Cut
import CriticalFK.P206GaussianMean
import CriticalFK.P1131

/-! P1183, 2: the field and its conditional mean are extended over the origin.
The mean is a distribution because it is the mean of a conditional Gaussian law. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Real NNReal
namespace CriticalFK.P1183
open S10 IGBlueprint.Lib LQGMetric

variable {U : Window}

theorem locInt (c : ℝ) (U : Window) : LocallyIntegrableOn (fun _ : ℂ => c) (points U) :=
  (locallyIntegrable_const c).locallyIntegrableOn _

theorem meas_cis {V : Window} (φ : Test V) : Measurable fun T : Fld V => cis (T φ) :=
  N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)

section Field
variable (hb : Bornology.IsBounded (points U)) (c : ℝ)

/-- A subsequence of the cutoffs for which the field values converge. -/
def sub (φ : Test U) : ℕ → ℕ := (exists_sub hb c φ).choose

theorem sub_mono (φ : Test U) : StrictMono (sub hb c φ) := (exists_sub hb c φ).choose_spec.1

theorem sub_lim (φ : Test U) : ∀ᵐ h ∂gffLaw U (fun _ => c),
    Tendsto (fun k => h (up (cut (sub hb c φ k) φ))) atTop (𝓝 (h φ)) :=
  (exists_sub hb c φ).choose_spec.2

/-- The extension of a field over the origin. -/
def ext (T : Fld (punct U)) : Fld U :=
  pairJInv U fun j => limUnder atTop fun k => T (cut (sub hb c (comb U j) k) (comb U j))

theorem measurable_ext : Measurable (ext hb c) :=
  (measurable_pairJInv U).comp (measurable_pi_iff.2 fun _ =>
    measurable_limUnder fun _ => measurable_distOn_apply _)

theorem ext_restrict : ∀ᵐ h ∂gffLaw U (fun _ => c), ext hb c (restrictField (punct U) h) = h := by
  filter_upwards [ae_all_iff.2 fun j : CoordJ => sub_lim hb c (comb U j)] with h hh
  have e : (fun j => limUnder atTop fun k =>
      restrictField (punct U) h (cut (sub hb c (comb U j) k) (comb U j))) = pairJ U h := by
    funext j
    simp only [restrict_apply]
    exact (hh j).limUnder_eq
  rw [ext, e, pairJInv_pairJ]

include hb in
/-- The law on the punctured window is the restricted law. -/
theorem law_punct {ν : Measure (Fld (punct U))} [IsProbabilityMeasure ν]
    (hν : ∀ χ : Test (punct U), ∫ T, cis (T χ) ∂ν =
      charGaussian (∫ z, c * χ z) (greenCov (points U) χ χ)) :
    ν = (gffLaw U fun _ => c).map (restrictField (punct U)) := by
  have hU : ZBAdmissible U := zbAdmissible_of_isBounded hb
  have hG := N25_2.gff_gffLaw hU (locInt c U)
  have := hG.1
  have hr := N25_2.measurable_restrictField (punct_le U)
  have : IsProbabilityMeasure ((gffLaw U fun _ => c).map (restrictField (punct U))) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  refine N37_4Fin.law_ext fun χ => ?_
  rw [hν, integral_map hr.aemeasurable (meas_cis χ).aestronglyMeasurable]
  have h1 := N26_1Fin.gff_char hU hG (up χ)
  simp only [coe_up, id_eq] at h1
  simp only [restrict_apply]
  exact h1.symm

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {k : Ω → Fld (punct U)} (hk : Measurable k)
  (hc : ∀ χ : Test (punct U), ∫ ω, cis (k ω χ) ∂P =
    charGaussian (∫ z, c * χ z) (greenCov (points U) χ χ))
include hk hc

include hb in
theorem law_k : P.map k = (gffLaw U fun _ => c).map (restrictField (punct U)) := by
  have : IsProbabilityMeasure (P.map k) :=
    (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).2 inferInstance
  refine law_punct hb c fun χ => ?_
  rw [integral_map hk.aemeasurable (meas_cis χ).aestronglyMeasurable, hc]

theorem law_ext : P.map (fun ω => ext hb c (k ω)) = gffLaw U fun _ => c := by
  have hr := N25_2.measurable_restrictField (punct_le U)
  rw [show (fun ω => ext hb c (k ω)) = ext hb c ∘ k from rfl,
    ← Measure.map_map (measurable_ext hb c) hk, law_k hb c hk hc,
    Measure.map_map (measurable_ext hb c) hr]
  exact (Measure.map_congr (ext_restrict hb c)).trans Measure.map_id

theorem ext_ae : ∀ᵐ ω ∂P, restrictField (punct U) (ext hb c (k ω)) = k ω := by
  have hr := N25_2.measurable_restrictField (punct_le U)
  have hs : StandardBorelSpace (Fld (punct U)) := standardBorelSpace_distOn _
  have hm : MeasurableSet {T : Fld (punct U) | restrictField (punct U) (ext hb c T) = T} :=
    measurableSet_eq_fun (hr.comp (measurable_ext hb c)) measurable_id
  refine (ae_map_iff hk.aemeasurable hm).1 ?_
  rw [law_k hb c hk hc, ae_map_iff hr.aemeasurable hm]
  filter_upwards [ext_restrict hb c] with h hh
  rw [hh]

theorem ext_lim (φ : Test U) : ∀ᵐ ω ∂P,
    Tendsto (fun n => ext hb c (k ω) (up (cut (sub hb c φ n) φ))) atTop
      (𝓝 (ext hb c (k ω) φ)) := by
  have h := sub_lim hb c φ
  rw [← law_ext hb c hk hc] at h
  exact ae_of_ae_map ((measurable_ext hb c).comp hk).aemeasurable h

end Field

section Mean
variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
  [IsProbabilityMeasure P] {F : Ω → X} {h : Ω → Fld U} {g : X → Fld (punct U)} {O : X → Window}
  {ns : Test U → ℕ → ℕ}

/-- What is used of a record, read as a function on a separate space `X`. -/
structure Rec (P : Measure Ω) (F : Ω → X) (h : Ω → Fld U) (g : X → Fld (punct U))
    (O : X → Window) (ns : Test U → ℕ → ℕ) : Prop where
  bdd : Bornology.IsBounded (points U)
  hF : Measurable F
  hm : Measurable h
  gm : Measurable g
  om : Measurable O
  sub : ∀ᵐ x ∂P.map F, O x ≤ U
  mono : ∀ φ, StrictMono (ns φ)
  lim : ∀ φ, ∀ᵐ ω ∂P, Tendsto (fun n => h ω (up (cut (ns φ n) φ))) atTop (𝓝 (h ω φ))
  cond : ∀ B : Set X, MeasurableSet B → ∀ χ : Test (punct U),
    ∫ ω in F ⁻¹' B, cis (h ω (up χ)) ∂P =
      ∫ x in B, charGaussian (g x χ) (greenCov (points (O x)) χ χ) ∂P.map F

instance (V : Window) : Nonempty (Fld V) := ⟨0⟩
instance (V : Window) : StandardBorelSpace (Fld V) := standardBorelSpace_distOn V

/-- The conditional law of the field. -/
def fib (P : Measure Ω) [IsProbabilityMeasure P] (F : Ω → X) (h : Ω → Fld U) : Kernel X (Fld U) :=
  condDistrib h F P

instance : IsMarkovKernel (fib P F h) := by unfold fib; infer_instance

theorem Rec.prob (R : Rec P F h g O ns) : IsProbabilityMeasure (P.map F) :=
  (Measure.isProbabilityMeasure_map_iff R.hF.aemeasurable).2 inferInstance

theorem Rec.joint (R : Rec P F h g O ns) :
    P.map F ⊗ₘ fib P F h = P.map fun ω => (F ω, h ω) :=
  compProd_map_condDistrib R.hF.aemeasurable R.hm.aemeasurable

theorem Rec.gc (R : Rec P F h g O ns) (φ : Test U) :
    AEMeasurable (fun x => greenCov (points (O x)) φ φ) (P.map F) := by
  have h2 : ∀ᵐ W ∂(P.map F).map O, W ≤ U :=
    (ae_map_iff R.om.aemeasurable (N25_1.measurableSet_le_window U)).2 R.sub
  exact (N25_1.aemeasurable_greenCov_window h2 φ).comp_measurable R.om

theorem Rec.aesm (R : Rec P F h g O ns) {a : X → ℝ} (ha : Measurable a) (φ : Test U) :
    AEStronglyMeasurable (fun x => charGaussian (a x) (greenCov (points (O x)) φ φ)) (P.map F) :=
  (P1152.continuous_charGaussian.measurable.comp_aemeasurable
    (ha.aemeasurable.prodMk (R.gc φ))).aestronglyMeasurable

theorem Rec.nn (R : Rec P F h g O ns) : ∀ᵐ x ∂P.map F, ∀ φ : Test U,
    0 ≤ greenCov (points (O x)) φ φ := by
  filter_upwards [R.sub] with x hx φ
  exact P1152.greenCov_nonneg (zbAdmissible_of_isBounded R.bdd) hx φ

/-- The characters in the fibres, on the punctured window. -/
theorem Rec.fib_char (R : Rec P F h g O ns) (χ : Test (punct U)) :
    ∀ᵐ x ∂P.map F, ∫ T, cis (T (up χ)) ∂fib P F h x =
      charGaussian (g x χ) (greenCov (points (O x)) χ χ) := by
  have := R.prob
  have hcm := meas_cis (up χ)
  let G : X → ℂ := fun x => charGaussian (g x χ) (greenCov (points (O x)) χ χ)
  have hG : AEStronglyMeasurable G (P.map F) := by
    have := R.aesm ((measurable_distOn_apply χ).comp R.gm) (up χ)
    simp only [coe_up] at this
    exact this
  have hGi : Integrable G (P.map F) := Integrable.of_bound hG 1 (by
    filter_upwards [R.nn] with x hx
    have := hx (up χ)
    rw [coe_up] at this
    exact P202.norm_charGaussian_le _ this)
  let f : X → ℂ := fun x => ∫ T, cis (T (up χ)) ∂fib P F h x
  have hfm : StronglyMeasurable f :=
    (hcm.comp (measurable_snd (α := X))).stronglyMeasurable.integral_kernel_prod_right'
      (κ := fib P F h)
  have hfi : Integrable f (P.map F) := Integrable.of_bound hfm.aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      refine (norm_integral_le_of_norm_le_const
        (ae_of_all _ fun T => (N27_1Fin.norm_cis_one _).le)).trans ?_
      simp)
  refine Integrable.ae_eq_of_forall_setIntegral_eq f G hfi hGi fun B hB _ => ?_
  have hi : Integrable (fun x : X × Fld U => cis (x.2 (up χ))) (P.map F ⊗ₘ fib P F h) :=
    Integrable.of_bound (hcm.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun T => (N27_1Fin.norm_cis_one _).le)
  have h1 : ∫ x in B, f x ∂P.map F =
      ∫ x in B ×ˢ univ, cis (x.2 (up χ)) ∂(P.map F ⊗ₘ fib P F h) := by
    rw [Measure.setIntegral_compProd hB MeasurableSet.univ hi.integrableOn]
    simp only [Measure.restrict_univ]
    rfl
  rw [h1, R.joint, setIntegral_map (f := fun x : X × Fld U => cis (x.2 (up χ)))
    (hB.prod MeasurableSet.univ) (hcm.comp measurable_snd).aestronglyMeasurable
    (R.hF.prodMk R.hm).aemeasurable, ← R.cond B hB χ]
  refine setIntegral_congr_set (Eventually.of_forall fun x => propext ?_)
  show (F x, h x) ∈ B ×ˢ univ ↔ F x ∈ B
  simp

/-- In almost every fibre the field values of the cut tests converge. -/
theorem Rec.fib_lim (R : Rec P F h g O ns) (φ : Test U) : ∀ᵐ x ∂P.map F, ∀ᵐ T ∂fib P F h x,
    Tendsto (fun n => T (up (cut (ns φ n) φ))) atTop (𝓝 (T φ)) := by
  have := R.prob
  have hs : MeasurableSet {z : X × Fld U |
      Tendsto (fun n => z.2 (up (cut (ns φ n) φ))) atTop (𝓝 (z.2 φ))} :=
    measurableSet_tendsto_fun (fun n => (measurable_distOn_apply _).comp measurable_snd)
      ((measurable_distOn_apply _).comp measurable_snd)
  have h1 : ∀ᵐ z ∂P.map F ⊗ₘ fib P F h,
      Tendsto (fun n => z.2 (up (cut (ns φ n) φ))) atTop (𝓝 (z.2 φ)) := by
    rw [R.joint, ae_map_iff (R.hF.prodMk R.hm).aemeasurable hs]
    exact R.lim φ
  exact Measure.ae_ae_of_ae_compProd h1

/-- **The mean extends over the origin.** -/
theorem Rec.exists_mean (R : Rec P F h g O ns) : ∃ g' : X → Fld U, Measurable g' ∧
    ∀ φ : Test U, ∀ᵐ x ∂P.map F,
      Tendsto (fun n => g x (cut (ns φ n) φ)) atTop (𝓝 (g' x φ)) := by
  have := R.prob
  have key : ∀ φ : Test U, ∀ᵐ x ∂P.map F, ∃ m,
      Tendsto (fun n => g x (cut (ns φ n) φ)) atTop (𝓝 m) ∧
      (fib P F h x).map (fun T => T φ) =
        gaussianReal m (max (greenCov (points (O x)) φ φ) 0).toNNReal := by
    intro φ
    refine P206.gaussian_kernel_of_char_limits (fib P F h) (measurable_distOn_apply φ)
      (Z := fun n x => g x (cut (ns φ n) φ))
      (v := fun n x => max (greenCov (points (O x)) (cut (ns φ n) φ) (cut (ns φ n) φ)) 0)
      (fun n => ((measurable_distOn_apply _).comp R.gm).aemeasurable) (fun n => ?_)
      (fun n x => le_max_right _ _) ?_ fun c => ?_
    · have := R.gc (up (cut (ns φ n) φ))
      simp only [coe_up] at this
      exact this.max aemeasurable_const
    · filter_upwards [R.sub] with x hx
      exact (((cov_cut_sub R.bdd hx φ).comp (R.mono φ).tendsto_atTop).max tendsto_const_nhds)
    · filter_upwards [ae_all_iff.2 fun n => R.fib_char (c • cut (ns φ n) φ), R.fib_lim φ,
        R.nn, R.sub] with x h1 h2 h3 h4
      have h5 : Tendsto (fun n => ∫ T, cis (T (up (c • cut (ns φ n) φ))) ∂fib P F h x) atTop
          (𝓝 (∫ T, cis (c * T φ) ∂fib P F h x)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun n => (meas_cis _).aestronglyMeasurable) (integrable_const _)
          (fun n => ae_of_all _ fun T => (N27_1Fin.norm_cis_one _).le) ?_
        filter_upwards [h2] with T hT
        have e : ∀ n, T (up (c • cut (ns φ n) φ)) = c * T (up (cut (ns φ n) φ)) := fun n => by
          rw [up_smul, map_smul]; rfl
        simp only [e]
        exact (N27_1Fin.cis_cont.tendsto _).comp (hT.const_mul c)
      refine h5.congr fun n => ?_
      rw [h1 n]
      have hq := P1131.greenCov_smul (zbAdmissible_of_isBounded R.bdd) h4 c (up (cut (ns φ n) φ))
      have hn := h3 (up (cut (ns φ n) φ))
      rw [← up_smul] at hq
      simp only [coe_up] at hq hn
      rw [hq, max_eq_left hn, map_smul]
      rfl
  refine ⟨N21_2.kernelMean U (fib P F h), N21_2.measurable_kernelMean U _, fun φ => ?_⟩
  have hg : ∀ ψ : Test U, ∀ᵐ x ∂P.map F,
      ∃ a w, (fib P F h x).map (fun T => T ψ) = gaussianReal a w := fun ψ => by
    filter_upwards [key ψ] with x hx
    obtain ⟨m, -, hm⟩ := hx
    exact ⟨m, _, hm⟩
  filter_upwards [key φ, P206.gaussian_kernel_mean _ hg φ] with x hx hm
  obtain ⟨m, h1, h2⟩ := hx
  rw [hm m _ h2]
  exact h1

variable {g' : X → Fld U} (hg : ∀ φ : Test U, ∀ᵐ x ∂P.map F,
  Tendsto (fun n => g x (cut (ns φ n) φ)) atTop (𝓝 (g' x φ)))

include hg in
/-- The full conditional identity, for tests through the origin as well. -/
theorem Rec.cond_mean (R : Rec P F h g O ns) {B : Set X} (hB : MeasurableSet B) (φ : Test U) :
    ∫ ω in F ⁻¹' B, cis (h ω φ) ∂P =
      ∫ x in B, charGaussian (g' x φ) (greenCov (points (O x)) φ φ) ∂P.map F := by
  have := R.prob
  have h1 : Tendsto (fun n => ∫ ω in F ⁻¹' B, cis (h ω (up (cut (ns φ n) φ))) ∂P) atTop
      (𝓝 (∫ ω in F ⁻¹' B, cis (h ω φ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ((meas_cis _).comp R.hm).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun T => (N27_1Fin.norm_cis_one _).le) (ae_restrict_of_ae ?_)
    filter_upwards [R.lim φ] with ω hω
    exact (N27_1Fin.cis_cont.tendsto _).comp hω
  have h2 : Tendsto (fun n => ∫ x in B, charGaussian (g x (cut (ns φ n) φ))
      (greenCov (points (O x)) (cut (ns φ n) φ) (cut (ns φ n) φ)) ∂P.map F) atTop
      (𝓝 (∫ x in B, charGaussian (g' x φ) (greenCov (points (O x)) φ φ) ∂P.map F)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => ?_) (integrable_const _) (fun n => ae_restrict_of_ae ?_) (ae_restrict_of_ae ?_)
    · have := R.aesm ((measurable_distOn_apply (cut (ns φ n) φ)).comp R.gm) (up (cut (ns φ n) φ))
      simp only [coe_up] at this
      exact this.restrict
    · filter_upwards [R.nn] with x hx
      have := hx (up (cut (ns φ n) φ))
      rw [coe_up] at this
      exact P202.norm_charGaussian_le _ this
    · filter_upwards [hg φ, R.sub] with x hx hs
      exact (P1152.continuous_charGaussian.tendsto _).comp
        (hx.prodMk_nhds ((cov_cut_sub R.bdd hs φ).comp (R.mono φ).tendsto_atTop))
  exact tendsto_nhds_unique h1 (h2.congr fun n => (R.cond B hB _).symm)

include hg in
/-- Off the origin the extended mean is the given one. -/
theorem Rec.mean_restrict (R : Rec P F h g O ns) :
    ∀ᵐ x ∂P.map F, ∀ χ : Test (punct U), g' x (up χ) = g x χ := by
  filter_upwards [ae_all_iff.2 fun j : CoordJ => hg (up (comb (punct U) j))] with x hx χ
  have e : restrictField (punct U) (g' x) = g x := by
    refine injective_pairJ (U := punct U) (funext fun j => ?_)
    show restrictField (punct U) (g' x) (comb (punct U) j) = g x (comb (punct U) j)
    rw [restrict_apply]
    refine tendsto_nhds_unique (hx j) (tendsto_const_nhds.congr' ?_)
    have h0 : (0 : ℂ) ∉ tsupport (up (comb (punct U) j) : Test U) := fun h0 => by
      rw [coe_up] at h0
      exact ((comb (punct U) j).tsupport_subset h0).2 rfl
    filter_upwards [(R.mono _).tendsto_atTop.eventually (cut_eq _ h0)] with n hn
    congr 1
    ext z
    rw [hn z, up_apply]
  rw [← e, restrict_apply]

end Mean
end CriticalFK.P1183

import CriticalFK.P200InfiniteLaw
import CriticalFK.S10StatementsEnergy

/-! E6.3: from the sine modes to the field in the bands. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped BigOperators ENNReal

namespace CriticalFK.P200
open MoT.S03F3 CriticalFK.P07 CriticalFK.P07.OU

/-- The pairing of one sine mode with a test. -/
def modeTerm (φ : ℂ → ℝ) (n : ℕ) (X : C(ℝ, ℝ)) : ℝ :=
  ∫ z : ℂ, X z.re * Real.sin (((n : ℝ) + 1) * z.im) * φ z

theorem measurable_modeTerm {φ : ℂ → ℝ} (hφ : Continuous φ) (n : ℕ) :
    Measurable (modeTerm φ n) := by
  have h : Measurable fun p : C(ℝ, ℝ) × ℂ =>
      p.1 p.2.re * Real.sin (((n : ℝ) + 1) * p.2.im) * φ p.2 := by
    refine Measurable.mul (Measurable.mul ?_ (by fun_prop)) (hφ.measurable.comp measurable_snd)
    exact measurable_evalP.comp (measurable_fst.prodMk (Complex.measurable_re.comp measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

/-- A measurable reading of the field on `V` from its sequence of modes. -/
def readField (V : Window) (A : ℕ → C(ℝ, ℝ)) : Fld V :=
  LQGMetric.pairJInv V fun c => limUnder atTop fun N : ℕ =>
    ∑ n ∈ Finset.range N, modeTerm (LQGMetric.comb V c) n (A n)

theorem measurable_readField (V : Window) : Measurable (readField V) := by
  refine (LQGMetric.measurable_pairJInv V).comp (measurable_pi_iff.2 fun c => ?_)
  refine (StronglyMeasurable.limUnder fun N => ?_).measurable
  exact (Finset.measurable_sum _ fun n _ => (measurable_modeTerm
    (LQGMetric.comb V c).contDiff.continuous n).comp (measurable_pi_apply n)).stronglyMeasurable

theorem modeTerm_freeze {w b : ℝ} (φ : Test (band w b)) (n : ℕ) (X : C(ℝ, ℝ)) :
    modeTerm φ n (freeze w b X) = modeTerm φ n X := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show freeze w b X z.re * _ * φ z = X z.re * _ * φ z
  by_cases hz : z ∈ points (band w b)
  · rw [freeze_eq ⟨hz.2.1.le, hz.2.2.le⟩]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h)), mul_zero, mul_zero]

/-- The restricted field sees only the modes inside its band. -/
theorem restrict_synthesis (w b : ℝ) : ∀ᵐ A ∂Sine.modeMeasure,
    restrictField (band w b) (Sine.stripSynthesis A) =
      readField (band w b) fun n => freeze w b (A n) := by
  filter_upwards [Sine.stripSynthesis_series] with A hA
  have key (φ : Test (band w b)) : limUnder atTop (fun N : ℕ => ∑ n ∈ Finset.range N,
      modeTerm φ n (freeze w b (A n))) = restrictField (band w b) (Sine.stripSynthesis A) φ := by
    simp only [modeTerm_freeze]
    have h := (hA (asTest strip φ)).tendsto_sum_nat
    rw [MoT.S03F1.restrict_eval (band_le_strip w b)]
    refine Tendsto.limUnder_eq (h.congr fun N => Finset.sum_congr rfl fun n _ => ?_)
    simp only [modeTerm, MoT.S03F1.asTest_apply (band_le_strip w b)]
  unfold readField
  simp only [key]
  exact (LQGMetric.pairJInv_pairJ _ _).symm

variable {m : ℕ}

/-- The field in every band, rebuilt from endpoints and bridges. -/
def fields (w : ℝ) (a : Fin m → ℝ) (p : (ℕ → Ends m) × (ℕ → Fin m → C(ℝ, ℝ))) (i : Fin m) :
    Fld (band w (a i)) :=
  restrictField (band w (a i)) (Sine.stripSynthesis fun n => paths w a p n i)

theorem measurable_fields (w : ℝ) (a : Fin m → ℝ) : Measurable (fields w a) :=
  Measurable.of_eval fun i => ((measurable_band_restriction w (a i)).comp
    Sine.measurable_stripSynthesis).comp (measurable_pi_iff.2 fun n =>
      (measurable_pi_apply i).comp ((measurable_pi_apply n).comp (measurable_paths w a)))

theorem fields_product {w : ℝ} (hw : 0 < w) (a : Fin m → ℝ) :
    ((endsStd m).prod (noise m w)).map (fields w a) = productLaw w a := by
  have hr (i : Fin m) := (measurable_band_restriction w (a i)).comp Sine.measurable_stripSynthesis
  have h := Measure.pi_map_pi (μ := fun _ : Fin m => Sine.modeMeasure)
    fun i => (hr i).aemeasurable
  have hp : Measurable fun p (i : Fin m) n => paths w a p n i := measurable_pi_iff.2 fun i =>
    measurable_pi_iff.2 fun n =>
      (measurable_pi_apply i).comp ((measurable_pi_apply n).comp (measurable_paths w a))
  have hR : Measurable fun (x : Fin m → ℕ → C(ℝ, ℝ)) i =>
      (restrictField (band w (a i)) ∘ Sine.stripSynthesis) (x i) :=
    Measurable.of_eval fun i => (hr i).comp (measurable_pi_apply i)
  rw [← paths_product hw a, Measure.map_map hR hp] at h
  refine Eq.trans h ?_
  unfold productLaw
  congr 1
  funext i
  rw [← Measure.map_map (measurable_band_restriction w (a i)) Sine.measurable_stripSynthesis,
    Sine.stripSynthesis_law]

theorem fields_joint (hm : 1 ≤ m) {w L : ℝ} (hw : 0 < w) (hL : 16 ≤ L) {a : Fin m → ℝ}
    (ha : SeparatedBands w L a) :
    ((endsJoint w a).prod (noise m w)).map (fields w a) = jointLaw w a := by
  obtain ⟨q, -, hq, -⟩ := ends_density hm hw hL ha
  have hac : (endsJoint w a).prod (noise m w) ≪ (endsStd m).prod (noise m w) :=
    Measure.AbsolutelyContinuous.prod (hq ▸ withDensity_absolutelyContinuous _ _)
      Measure.AbsolutelyContinuous.rfl
  let G : (ℕ → Fin m → C(ℝ, ℝ)) → (i : Fin m) → Fld (band w (a i)) :=
    fun P i => readField (band w (a i)) fun n => P n i
  have hG : Measurable G := Measurable.of_eval fun i =>
    (measurable_readField (band w (a i))).comp (by fun_prop)
  have hp (i : Fin m) : Measurable fun p n => paths w a p n i := measurable_pi_iff.2 fun n =>
    (measurable_pi_apply i).comp ((measurable_pi_apply n).comp (measurable_paths w a))
  have hmarg (i : Fin m) : ((endsStd m).prod (noise m w)).map (fun p n => paths w a p n i) =
      Sine.modeMeasure := by
    have h := congrArg (Measure.map (Function.eval i)) (paths_product hw a)
    rw [Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.2 hp),
      (measurePreserving_eval (fun _ : Fin m => Sine.modeMeasure) i).map_eq] at h
    exact h
  have hae : fields w a =ᵐ[(endsJoint w a).prod (noise m w)]
      G ∘ fun p n i => freeze w (a i) (paths w a p n i) := by
    refine hac.ae_le ?_
    have h (i : Fin m) := ae_of_ae_map (hp i).aemeasurable
      ((hmarg i).symm ▸ restrict_synthesis w (a i))
    filter_upwards [ae_all_iff.2 h] with p hpp
    exact funext hpp
  have hfz : Measurable fun p n i => freeze w (a i) (paths w a p n i) :=
    measurable_pi_iff.2 fun n => measurable_pi_iff.2 fun i =>
      (measurable_freeze w (a i)).comp ((measurable_pi_apply n).comp (hp i))
  have hfz' : Measurable fun (A : ℕ → C(ℝ, ℝ)) n (i : Fin m) => freeze w (a i) (A n) :=
    measurable_pi_iff.2 fun n => measurable_pi_iff.2 fun i =>
      (measurable_freeze w (a i)).comp (measurable_pi_apply n)
  rw [Measure.map_congr hae, ← Measure.map_map hG hfz, paths_joint hw (by linarith) ha,
    Measure.map_map hG hfz']
  unfold jointLaw
  rw [← Sine.stripSynthesis_law, Measure.map_map (measurable_joint_restriction w a)
    Sine.measurable_stripSynthesis]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.2 fun i : Fin m => restrict_synthesis w (a i)] with A hA
  exact (funext hA).symm

/-- E6.3, with no hypothesis; `C = 32` and `g₀ = 16` do not depend on the width. -/
theorem E6_3_of : CriticalFK.S10.E6_3 := by
  intro w hw
  refine ⟨32, by norm_num, 16, by norm_num, fun m hm g hg a ha => ?_⟩
  obtain ⟨q, hq, he, hb⟩ := ends_density hm hw hg ha
  obtain ⟨Q, hQ, hQe, hQb⟩ := P07.Gaussian.density_independent_reconstruction _ _ (noise m w)
    q hq he _ hb (fields w a) (measurable_fields w a)
  rw [fields_product hw a] at hQe hQb
  rw [fields_joint hm hw hg ha] at hQe
  exact ⟨Q, hQ, hQe, hQb⟩

end CriticalFK.P200

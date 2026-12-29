import CriticalFK.P442Path
import CriticalFK.P442Fdd
import CriticalFK.P442Unique
import CriticalFK.S12StatementsBridges
import ThickPoints.HaZero

/-! L7.8, density-kernel part: the Cauchy bridge exists at every end point and is unique. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Classical BigOperators
namespace CriticalFK.P442
open F04

lemma rho_ne_zero {t : ℝ} (ht : 0 < t) (z : ℝ × ℝ) : rho t z ≠ 0 :=
  (ENNReal.ofReal_pos.2 (dens_pos ht z)).ne'

lemma rho_ne_top (t : ℝ) (z : ℝ × ℝ) : rho t z ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The two halves of the bridge of duration `T + T`. -/
def pairMeasure (T : ℝ≥0) (z : ℝ × ℝ) : Measure (X × X) :=
  (rho (T + T : ℝ≥0) z)⁻¹ • (PL ⊗ₘ (ker T).comap (fun a : X => z - a.val T)
    (measurable_const.sub (measurable_val T))).withDensity (fun p => rho T (z - p.1.val T))

/-- Law of the glued path before the end. -/
lemma pairMeasure_prefix {T s : ℝ≥0} (hT : 0 < T) (hs : s < T + T) (z : ℝ × ℝ)
    {F : (Iic s → ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (past s (conc T p)) ∂pairMeasure T z = (rho (T + T : ℝ≥0) z)⁻¹ *
      ∫⁻ w, rho ((T + T : ℝ≥0) - s) (z - w.val s) * F (past s w) ∂PL := by
  have hT' : (0 : ℝ) < T := hT
  have hA : Measurable (fun p : X × X => rho T (z - p.1.val T)) :=
    measurable_rho_comp hT' (measurable_const.sub ((measurable_val T).comp measurable_fst))
  have hB : Measurable (fun p : X × X => F (past s (conc T p))) :=
    hF.comp ((measurable_past s).comp (measurable_conc T))
  rw [pairMeasure, lintegral_smul_measure, smul_eq_mul, ← glued_prefix hT hs z hF,
    lintegral_withDensity_eq_lintegral_mul _ hA hB, Measure.lintegral_compProd (hA.mul hB)]
  congr 1
  refine lintegral_congr fun a => ?_
  rw [Kernel.comap_apply]
  have hBa : Measurable (fun d : X => F (past s (conc T (a, d)))) := hB.comp measurable_prodMk_left
  exact lintegral_const_mul (rho T (z - a.val T)) hBa

lemma pairMeasure_probability {T : ℝ≥0} (hT : 0 < T) (z : ℝ × ℝ) :
    IsProbabilityMeasure (pairMeasure T z) := by
  have hTT : 0 < T + T := by positivity
  refine ⟨?_⟩
  have h := pairMeasure_prefix hT hTT z (F := fun _ => 1) measurable_const
  rw [lintegral_const, one_mul] at h
  have h2 := chapman 0 hTT z
  simp only [NNReal.coe_zero, zero_add] at h2
  simp only [mul_one, NNReal.coe_zero, sub_zero] at h
  rw [h, h2]
  exact ENNReal.inv_mul_cancel (rho_ne_zero hTT z) (rho_ne_top _ _)

lemma pairMeasure_zero {T : ℝ≥0} (hT : 0 < T) (z : ℝ × ℝ) :
    ∀ᵐ p ∂pairMeasure T z, (conc T p).val 0 = 0 := by
  have hTT : 0 < T + T := by positivity
  let e : Iic (0 : ℝ≥0) := ⟨0, mem_Iic.2 le_rfl⟩
  let S : Set (Iic (0 : ℝ≥0) → ℝ × ℝ) := {y | y e ≠ 0}
  have hS : MeasurableSet S := (measurableSet_eq_fun (measurable_pi_apply e) measurable_const).compl
  have h := pairMeasure_prefix hT hTT z (F := S.indicator 1) (measurable_one.indicator hS)
  have h0 : ∀ᵐ w ∂PL, w.val 0 = 0 := by
    filter_upwards [P162.rawCauchy_spec.2.1.zero, P162.rawCauchy_spec.2.2.1.zero] with w h1 h2
    exact Prod.ext h1 h2
  have h3 : ∫⁻ w, rho ((T + T : ℝ≥0) - (0 : ℝ≥0)) (z - w.val 0) *
      S.indicator 1 (past 0 w) ∂PL = 0 := by
    rw [← lintegral_zero (μ := PL)]
    refine lintegral_congr_ae ?_
    filter_upwards [h0] with w hw
    have : past 0 w ∉ S := fun hn => hn hw
    rw [indicator_of_notMem this, mul_zero]
  rw [h3, mul_zero] at h
  have hB : Measurable (fun p : X × X => S.indicator (1 : (Iic (0 : ℝ≥0) → ℝ × ℝ) → ℝ≥0∞) (past 0 (conc T p))) :=
    (measurable_one.indicator hS).comp ((measurable_past 0).comp (measurable_conc T))
  filter_upwards [(lintegral_eq_zero_iff hB).1 h] with p hp
  by_contra hn
  have : past 0 (conc T p) ∈ S := hn
  simp only [indicator_of_mem this, Pi.one_apply, Pi.zero_apply, one_ne_zero] at hp

/-- The density in the definition of the bridge. -/
def bdens (t : ℝ) (z : ℝ × ℝ) {r : ℕ} (τ : Fin (r + 1) → ℝ≥0) (y : Fin (r + 1) → ℝ × ℝ) : ℝ :=
  S12.cauchyPairDensity (t * τ 0) (y 0) *
    (∏ i : Fin r, S12.cauchyPairDensity (t * ((τ i.succ : ℝ) - τ i.castSucc))
      (y i.succ - y i.castSucc)) *
    S12.cauchyPairDensity (t * (1 - τ (Fin.last r))) (z - y (Fin.last r)) /
    S12.cauchyPairDensity t z

section
variable {t : ℝ≥0} (ht : 0 < t) (z : ℝ × ℝ) {r : ℕ} {τ : Fin (r + 1) → ℝ≥0}
  (hτ : StrictMono τ) (h0 : 0 < τ 0) (h1 : τ (Fin.last r) < 1)
include ht hτ h0 h1

lemma bdens_nonneg (y : Fin (r + 1) → ℝ × ℝ) : 0 ≤ bdens t z τ y := by
  have ht' : (0 : ℝ) < t := ht
  have a1 : (0 : ℝ) < τ 0 := h0
  have a2 : (τ (Fin.last r) : ℝ) < 1 := by exact_mod_cast h1
  have a3 : ∀ i : Fin r, (0 : ℝ) < (τ i.succ : ℝ) - τ i.castSucc := fun i =>
    sub_pos.2 (NNReal.coe_lt_coe.2 (hτ Fin.castSucc_lt_succ))
  exact div_nonneg (mul_nonneg (mul_nonneg (dens_pos (by positivity) _).le
    (Finset.prod_nonneg fun i _ => (dens_pos (mul_pos ht' (a3 i)) _).le))
    (dens_pos (mul_pos ht' (sub_pos.2 a2)) _).le) (dens_pos ht' _).le

omit h1 in
lemma bdens_eq (y : Fin (r + 1) → ℝ × ℝ) : ENNReal.ofReal (bdens t z τ y) =
    (rho t z)⁻¹ * (fdens (fun i => t * τ i) y *
      rho ((t : ℝ) - (t * τ (Fin.last r) : ℝ≥0)) (z - y (Fin.last r))) := by
  have ht' : (0 : ℝ) < t := ht
  have a1 : (0 : ℝ) < τ 0 := h0
  have a3 : ∀ i : Fin r, (0 : ℝ) < (τ i.succ : ℝ) - τ i.castSucc := fun i =>
    sub_pos.2 (NNReal.coe_lt_coe.2 (hτ Fin.castSucc_lt_succ))
  have p1 := dens_pos (mul_pos ht' a1) (y 0)
  have p2 : 0 ≤ ∏ i : Fin r, S12.cauchyPairDensity (t * ((τ i.succ : ℝ) - τ i.castSucc))
      (y i.succ - y i.castSucc) :=
    Finset.prod_nonneg fun i _ => (dens_pos (mul_pos ht' (a3 i)) _).le
  have e1 : (t : ℝ) - (t * τ (Fin.last r) : ℝ≥0) = t * (1 - τ (Fin.last r)) := by push_cast; ring
  have e2 : ∀ i : Fin r, ((t * τ i.succ : ℝ≥0) : ℝ) - (t * τ i.castSucc : ℝ≥0) =
      t * ((τ i.succ : ℝ) - τ i.castSucc) := fun i => by push_cast; ring
  have e3 : ((t * τ 0 : ℝ≥0) : ℝ) = t * τ 0 := by push_cast; ring
  unfold bdens
  rw [ENNReal.ofReal_div_of_pos (dens_pos ht' z), ENNReal.ofReal_mul (mul_nonneg p1.le p2),
    ENNReal.ofReal_mul p1.le, ENNReal.ofReal_prod_of_nonneg
      (fun i _ => (dens_pos (mul_pos ht' (a3 i)) _).le), ENNReal.div_eq_inv_mul]
  simp only [fdens, rho, e1, e2, e3]

lemma measurable_bdens : Measurable (bdens t z τ) := by
  have ht' : (0 : ℝ) < t := ht
  have a1 : (0 : ℝ) < τ 0 := h0
  have a2 : (τ (Fin.last r) : ℝ) < 1 := by exact_mod_cast h1
  have a3 : ∀ i : Fin r, (0 : ℝ) < (τ i.succ : ℝ) - τ i.castSucc := fun i =>
    sub_pos.2 (NNReal.coe_lt_coe.2 (hτ Fin.castSucc_lt_succ))
  refine ((((dens_cont (mul_pos ht' a1)).measurable.comp (measurable_pi_apply 0)).mul
    (Finset.measurable_prod _ fun i _ => ?_)).mul
      ((dens_cont (mul_pos ht' (sub_pos.2 a2))).measurable.comp
        (measurable_const.sub (measurable_pi_apply _)))).div_const _
  exact (dens_cont (mul_pos ht' (a3 i))).measurable.comp
    ((measurable_pi_apply _).sub (measurable_pi_apply _))

end

/-- The bridge as a law of vector paths. -/
def bridgeLaw (T : ℝ≥0) (z : ℝ × ℝ) : Measure S12.SidePath :=
  (pairMeasure T z).map (fun p => S08.vectorVersion (shape (T + T) z (conc T p)))

lemma measurable_bridgeMap (T : ℝ≥0) (z : ℝ × ℝ) :
    Measurable (fun p : X × X => S08.vectorVersion (shape (T + T) z (conc T p))) :=
  P162.measurable_vectorVersion.comp ((measurable_shape _ z).comp (measurable_conc T))

/-- A vector path as a path of the raw path space. -/
def readBack (w : S12.SidePath) : X :=
  ⟨fun u => S08.vectorEval w u, w.cadlag.continuous_comp
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1))⟩

lemma measurable_readBack : Measurable readBack :=
  Measurable.subtype_mk (Measurable.of_eval fun u => P162.measurable_vectorEval u)

lemma bridge_values {T : ℝ≥0} (hT : 0 < T) (z : ℝ × ℝ) {r : ℕ} {τ : Fin (r + 1) → ℝ≥0}
    (hτ : StrictMono τ) (h0 : 0 < τ 0) (h1 : τ (Fin.last r) < 1) :
    (pairMeasure T z).map (fun p (i : Fin (r + 1)) => (conc T p).val ((T + T) * τ i)) =
      volume.withDensity (fun y => ENNReal.ofReal (bdens (T + T : ℝ≥0) z τ y)) := by
  set t : ℝ≥0 := T + T with htdef
  have ht : 0 < t := by positivity
  set s : ℝ≥0 := t * τ (Fin.last r) with hsdef
  have hst : s < t := mul_lt_of_lt_one_right ht h1
  have hst' : (0 : ℝ) < (t : ℝ) - s := sub_pos.2 (NNReal.coe_lt_coe.2 hst)
  have hle : ∀ i, t * τ i ∈ Iic s := fun i =>
    mem_Iic.2 (mul_le_mul_right (hτ.monotone (Fin.le_last i)) t)
  have hm : Measurable (fun (p : X × X) (i : Fin (r + 1)) => (conc T p).val (t * τ i)) :=
    Measurable.of_eval fun i => (measurable_val _).comp (measurable_conc T)
  have hσ : StrictMono (fun i => t * τ i) := fun i j h => mul_lt_mul_of_pos_left (hτ h) ht
  have hσ0 : 0 < t * τ 0 := by positivity
  refine Measure.ext fun S hS => ?_
  have hI : Measurable (S.indicator (1 : (Fin (r + 1) → ℝ × ℝ) → ℝ≥0∞)) := measurable_one.indicator hS
  have hpick : Measurable (fun (q : Iic s → ℝ × ℝ) (i : Fin (r + 1)) => q ⟨t * τ i, hle i⟩) :=
    Measurable.of_eval fun i => measurable_pi_apply (⟨t * τ i, hle i⟩ : Iic s)
  have h2 := pairMeasure_prefix hT hst z (F := fun q => S.indicator 1 fun i => q ⟨t * τ i, hle i⟩)
    (hI.comp hpick)
  have hR : Measurable (fun y : Fin (r + 1) → ℝ × ℝ =>
      rho ((t : ℝ) - s) (z - y (Fin.last r)) * S.indicator 1 y) :=
    (measurable_rho_comp hst' (measurable_const.sub (measurable_pi_apply _))).mul hI
  have h3 := fdd r (fun i => t * τ i) hσ hσ0 hR
  rw [Measure.map_apply hm hS, withDensity_apply _ hS]
  have h4 : pairMeasure T z ((fun (p : X × X) (i : Fin (r + 1)) => (conc T p).val (t * τ i)) ⁻¹' S) =
      ∫⁻ p, S.indicator 1 (fun i => (conc T p).val (t * τ i)) ∂pairMeasure T z := by
    rw [← lintegral_indicator_one (hm hS)]; rfl
  rw [h4]
  refine h2.trans ?_
  refine (congrArg (fun x => (rho t z)⁻¹ * x) h3).trans ?_
  have hfm := measurable_fdens hσ hσ0
  have hfR : Measurable (fun y => fdens (fun i => t * τ i) y *
      (rho ((t : ℝ) - s) (z - y (Fin.last r)) * S.indicator 1 y)) := hfm.mul hR
  rw [← lintegral_const_mul _ hfR, ← lintegral_indicator hS]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ S
  · simp only [indicator_of_mem hy, Pi.one_apply, mul_one]
    exact (bdens_eq ht z hτ h0 y).symm
  · simp only [indicator_of_notMem hy, mul_zero]

/-- The glued law is the bridge. -/
theorem bridgeLaw_isBridge {T : ℝ≥0} (hT : 0 < T) (z : ℝ × ℝ) :
    S12.IsPairBridge (bridgeLaw T z) (T + T : ℝ≥0) z := by
  have ht : 0 < T + T := by positivity
  have hp := pairMeasure_probability hT z
  have hm := measurable_bridgeMap T z
  have hv : ∀ (p : X × X) (u : ℝ≥0), S08.vectorEval
      (S08.vectorVersion (shape (T + T) z (conc T p))) u =
        if u < 1 then (conc T p).val ((T + T) * u) else z := fun p u => P162.vectorVersion_eval _ u
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, ?_⟩
  · -- the property is read on the standard Borel space of raw paths
    have hg : ∀ p : X × X, readBack (S08.vectorVersion (shape (T + T) z (conc T p))) =
        shape (T + T) z (conc T p) := fun p =>
      Subtype.ext (funext fun u => P162.vectorVersion_eval _ u)
    have h2 : ∀ᵐ x ∂(pairMeasure T z).map (fun p => shape (T + T) z (conc T p)),
        x.val 0 = 0 ∧ ∀ u : ℝ≥0, 1 ≤ u → x.val u = z := by
      refine ThickPoints.Ha.ae_map_of_ae ((measurable_shape _ z).comp (measurable_conc T)) ?_
      filter_upwards [pairMeasure_zero hT z] with p h0
      refine ⟨?_, fun u hu => ?_⟩
      · change (if (0 : ℝ≥0) < 1 then (conc T p).val ((T + T) * 0) else z) = 0
        rw [ite_eq_left zero_lt_one, mul_zero]; exact h0
      · change (if u < 1 then (conc T p).val ((T + T) * u) else z) = z
        rw [ite_eq_right (not_lt.2 hu)]
    have h3 : (bridgeLaw T z).map readBack =
        (pairMeasure T z).map (fun p => shape (T + T) z (conc T p)) := by
      rw [bridgeLaw, Measure.map_map measurable_readBack hm]
      exact congrArg (fun φ => (pairMeasure T z).map φ) (funext hg)
    rw [← h3] at h2
    exact ae_of_ae_map measurable_readBack.aemeasurable h2
  · intro r τ hτ h0 h1 f hf _
    have hτ1 : ∀ i, τ i < 1 := fun i => (hτ.monotone (Fin.le_last i)).trans_lt h1
    have hE : Measurable (fun (w : S12.SidePath) (i : Fin (r + 1)) => S08.vectorEval w (τ i)) :=
      Measurable.of_eval fun i => P162.measurable_vectorEval (τ i)
    have hm2 : Measurable (fun (p : X × X) (i : Fin (r + 1)) => (conc T p).val ((T + T) * τ i)) :=
      Measurable.of_eval fun i => (measurable_val _).comp (measurable_conc T)
    have hb := measurable_bdens ht z hτ h0 h1
    calc ∫ w, f (fun i => S08.vectorEval w (τ i)) ∂bridgeLaw T z
        = ∫ p, f (fun i => (conc T p).val ((T + T) * τ i)) ∂pairMeasure T z := by
          have hfE : Measurable (fun w : S12.SidePath => f fun i => S08.vectorEval w (τ i)) :=
            hf.measurable.comp hE
          rw [bridgeLaw, integral_map hm.aemeasurable hfE.aestronglyMeasurable]
          refine integral_congr_ae (ae_of_all _ fun p => congrArg f (funext fun i => ?_))
          exact (hv p (τ i)).trans (ite_eq_left (hτ1 i))
      _ = ∫ y, f y ∂(volume.withDensity
            (fun y => ENNReal.ofReal (bdens (T + T : ℝ≥0) z τ y))) := by
          rw [← bridge_values hT z hτ h0 h1, integral_map hm2.aemeasurable
            hf.measurable.aestronglyMeasurable]
      _ = ∫ y, f y * bdens (T + T : ℝ≥0) z τ y := by
          rw [integral_withDensity_eq_integral_toReal_smul hb.ennreal_ofReal
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          simp only [ENNReal.toReal_ofReal (bdens_nonneg ht z hτ h0 h1 y), smul_eq_mul]
          exact mul_comm _ _

/-- L7.8, density-kernel part. No hypothesis. -/
theorem L7_8_kernel_of : CriticalFK.S12.L7_8_kernel := by
  intro t ht z
  let T : ℝ≥0 := ⟨t / 2, by positivity⟩
  have hT : 0 < T := by
    rw [← NNReal.coe_pos]; exact half_pos ht
  have hTt : ((T + T : ℝ≥0) : ℝ) = t := by
    rw [NNReal.coe_add]; exact add_halves t
  have hB := bridgeLaw_isBridge hT z
  rw [hTt] at hB
  have hex : ∃ ν, S12.IsPairBridge ν t z := ⟨_, hB⟩
  have hs : S12.IsPairBridge (S12.pairBridge t z) t z := by
    unfold S12.pairBridge
    rw [dite_eq_left hex]
    exact hex.choose_spec
  exact ⟨hs, fun ν hν => bridge_unique hν hs⟩

end CriticalFK.P442

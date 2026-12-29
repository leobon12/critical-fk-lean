import CriticalFK.P455Joint

/-! # P455, part 7. Existence of the bridge -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P455

variable {n1 : ℝ → ℝ → ℝ≥0∞} {μ : Measure SP}

instance : Nonempty SP := ⟨⟨0, IsCadlag.const⟩⟩

/-- Countably many sets determine a finite measure on the path space. -/
def cell (a : ℚ) : Set SP := embeddingReal SP ⁻¹' Iic (a : ℝ)

lemma measurableSet_cell (a : ℚ) : MeasurableSet (cell a) :=
  (measurableEmbedding_embeddingReal SP).measurable measurableSet_Iic

lemma sp_ext {A B : Measure SP} [IsFiniteMeasure A] (h : ∀ a : ℚ, A (cell a) = B (cell a))
    (hu : A univ = B univ) : A = B := by
  have hf := measurableEmbedding_embeddingReal SP
  have e : A.map (embeddingReal SP) = B.map (embeddingReal SP) := by
    refine ext_of_generate_finite _ ?_ Real.isPiSystem_Iic_rat ?_ ?_
    · rw [← Real.borel_eq_generateFrom_Iic_rat]; exact BorelSpace.measurable_eq
    · intro s hs
      obtain ⟨a, ha⟩ := mem_iUnion.1 hs
      rw [mem_singleton_iff] at ha
      subst ha
      rw [hf.map_apply, hf.map_apply]
      exact h a
    · rw [hf.map_apply, hf.map_apply, preimage_univ, hu]
  ext s hs
  rw [← preimage_image_eq s hf.injective, ← hf.map_apply, e, hf.map_apply]

/-- The candidate. -/
def K : Kernel (ℝ × ℝ) SP := J.condKernel
instance : IsMarkovKernel K := by unfold K; infer_instance

lemma J_eq : J.fst ⊗ₘ K = J := J.disintegrate J.condKernel

lemma fst_formula (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hμ : S42.IsCauchySide μ)
    (hH : S42.Harmonic n1 μ) {k : ℝ≥0∞} (hk : Prodk n1 k) (hkt : k < ⊤)
    {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    k * ∫⁻ p, g p ∂J.fst = ∫⁻ p in S41.quadrant, g p * (n1 p.1 p.2 * Nn n1 p) := by
  have h := joint hn hμ hH hk hkt 0 hg .univ
  have e1 : ∫⁻ q, {q : (ℝ × ℝ) × SP | ((0 : ℝ≥0) : ℝ) < q.1.2}.indicator
      (fun q => g q.1 * (univ : Set SP).indicator 1 (stop 0 q.2)) q ∂J = ∫⁻ p, g p ∂J.fst := by
    rw [Measure.fst, lintegral_map hg measurable_fst]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_J hμ] with q hq
    rw [indicator_of_mem (show q ∈ {q : (ℝ × ℝ) × SP | ((0 : ℝ≥0) : ℝ) < q.1.2} from hq.2)]
    simp
  rw [e1] at h
  rw [h]
  refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_quadrant).2 ?_)
  filter_upwards [R_univ hμ hH 0] with p hp hq
  have h0 : ((0 : ℝ≥0) : ℝ) < p.2 := hq.2
  rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | ((0 : ℝ≥0) : ℝ) < p.2} from h0), hp hq h0]

/-- Where `n₁` is not 0, the other side contributes something. -/
lemma Nn_ne (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) :
    ∀ᵐ p ∂volume.restrict S41.quadrant, n1 p.1 p.2 ≠ 0 → Nn n1 p ≠ 0 := by
  have hN := measurable_Nn hn
  have hm : MeasurableSet {p : ℝ × ℝ | n1 p.1 p.2 ≠ 0 → Nn n1 p ≠ 0} := by
    have : {p : ℝ × ℝ | n1 p.1 p.2 ≠ 0 → Nn n1 p ≠ 0} = {p | n1 p.1 p.2 = 0} ∪ {p | Nn n1 p = 0}ᶜ := by
      ext p; simp [imp_iff_not_or]
    rw [this]
    exact (hn (measurableSet_singleton 0)).union (hN (measurableSet_singleton 0)).compl
  rw [quad_prod, Measure.ae_prod_iff_ae_ae hm]
  refine ae_swap (P := fun a T => n1 a T ≠ 0 → Nn n1 (a, T) ≠ 0) hm (.of_forall fun T => ?_)
  by_cases h : ∃ a0 : ℝ, 0 < a0 ∧ Nn n1 (a0, T) = 0
  · obtain ⟨a0, ha, h0⟩ := h
    have hm : Measurable fun b : ℝ => wC (a0, b) * n1 b T :=
      (measurable_wC.comp measurable_prodMk_left).mul (hn.comp measurable_prodMk_right)
    have h1 := (ae_restrict_iff' measurableSet_Ioi).1 ((lintegral_eq_zero_iff hm).1 h0)
    refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    filter_upwards [h1] with b h1 hb h2
    have hb : 0 < b := hb
    rcases mul_eq_zero.1 (h1 hb) with h | h
    · refine absurd h (mul_ne_zero (wt_ne _) ?_)
      have h3 : 0 < (a0 + b) ^ 2 := by positivity
      exact (ENNReal.ofReal_pos.2 h3).ne'
    · exact absurd h h2
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun a ha _ h0 => h ⟨a, ha, h0⟩)

lemma mass_lt (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hμ : S42.IsCauchySide μ)
    (hH : S42.Harmonic n1 μ) {k : ℝ≥0∞} (hk : Prodk n1 k) (hkt : k < ⊤) :
    ∀ᵐ p ∂volume.restrict S41.quadrant, n1 p.1 p.2 * Nn n1 p < ⊤ := by
  refine ae_lt_top (hn.mul (measurable_Nn hn)) ?_
  have h := fst_formula hn hμ hH hk hkt (g := 1) measurable_one
  simp only [Pi.one_apply, one_mul] at h
  rw [← h, lintegral_one]
  exact ENNReal.mul_ne_top hkt.ne (measure_ne_top _ _)

/-- One test set. -/
lemma one_set (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hμ : S42.IsCauchySide μ)
    (hH : S42.Harmonic n1 μ) {k : ℝ≥0∞} (hk : Prodk n1 k) (hkt : k < ⊤) (t : ℝ≥0)
    {E : Set SP} (hE : MeasurableSet E) : ∀ᵐ p ∂volume.restrict S41.quadrant, (t : ℝ) < p.2 →
      n1 p.1 p.2 ≠ 0 → n1 p.1 p.2 * K p (stop t ⁻¹' E) = R n1 μ t t (E.indicator 1) p := by
  have := hμ.prob
  have hE1 : Measurable (E.indicator (1 : SP → ℝ≥0∞)) := measurable_one.indicator hE
  have hS : MeasurableSet {p : ℝ × ℝ | (t : ℝ) < p.2} := measurableSet_lt measurable_const measurable_snd
  have hKm : Measurable fun p => K p (stop t ⁻¹' E) := K.measurable_coe (measurable_stop t hE)
  let f1 : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | (t : ℝ) < p.2}.indicator
    fun p => K p (stop t ⁻¹' E) * (n1 p.1 p.2 * Nn n1 p)
  let f2 : ℝ × ℝ → ℝ≥0∞ := {p : ℝ × ℝ | (t : ℝ) < p.2}.indicator
    fun p => R n1 μ t t (E.indicator 1) p * Nn n1 p
  have hf1 : Measurable f1 := (hKm.mul (hn.mul (measurable_Nn hn))).indicator hS
  have hf2 : Measurable f2 := ((measurable_R hn t t hE1).mul (measurable_Nn hn)).indicator hS
  have h : f1 =ᵐ[volume.restrict S41.quadrant] f2 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf1 hf2 fun C hC _ => ?_
    have hC1 : Measurable (C.indicator (1 : ℝ × ℝ → ℝ≥0∞)) := measurable_one.indicator hC
    have h1 := joint hn hμ hH hk hkt t hC1 hE
    have hF : Measurable ({q : (ℝ × ℝ) × SP | (t : ℝ) < q.1.2}.indicator
        fun q => C.indicator (1 : ℝ × ℝ → ℝ≥0∞) q.1 * E.indicator (1 : SP → ℝ≥0∞) (stop t q.2)) :=
      ((hC1.comp measurable_fst).mul (hE1.comp ((measurable_stop t).comp measurable_snd))).indicator
        (measurable_fst hS)
    have h2 : ∫⁻ q, {q : (ℝ × ℝ) × SP | (t : ℝ) < q.1.2}.indicator
        (fun q => C.indicator (1 : ℝ × ℝ → ℝ≥0∞) q.1 * E.indicator (1 : SP → ℝ≥0∞) (stop t q.2)) q ∂J =
        ∫⁻ p, {p : ℝ × ℝ | (t : ℝ) < p.2}.indicator
          (fun p => C.indicator (1 : ℝ × ℝ → ℝ≥0∞) p * K p (stop t ⁻¹' E)) p ∂J.fst := by
      conv_lhs => rw [← J_eq]
      rw [Measure.lintegral_compProd hF]
      refine lintegral_congr fun p => ?_
      by_cases hp : (t : ℝ) < p.2
      · rw [indicator_of_mem (show p ∈ {p : ℝ × ℝ | (t : ℝ) < p.2} from hp),
          ← lintegral_indicator_one (measurable_stop t hE),
          ← lintegral_const_mul _ (measurable_one.indicator (measurable_stop t hE))]
        refine lintegral_congr fun x => ?_
        rw [indicator_of_mem (show (p, x) ∈ {q : (ℝ × ℝ) × SP | (t : ℝ) < q.1.2} from hp)]
        rfl
      · rw [indicator_of_notMem (show p ∉ {p : ℝ × ℝ | (t : ℝ) < p.2} from hp)]
        simp [indicator, hp]
    have hCK : Measurable fun p : ℝ × ℝ => C.indicator (1 : ℝ × ℝ → ℝ≥0∞) p * K p (stop t ⁻¹' E) := hC1.mul hKm
    rw [h2, fst_formula hn hμ hH hk hkt (hCK.indicator hS)] at h1
    rw [← lintegral_indicator hC, ← lintegral_indicator hC]
    refine Eq.trans (lintegral_congr fun p => ?_) (h1.trans (lintegral_congr fun p => ?_))
    · by_cases hp : (t : ℝ) < p.2 <;> by_cases hc : p ∈ C <;> simp [f1, indicator, hp, hc]
    · by_cases hp : (t : ℝ) < p.2 <;> by_cases hc : p ∈ C <;> simp [f2, indicator, hp, hc]
  filter_upwards [h, Nn_ne hn, mass_lt hn hμ hH hk hkt] with p hp h0 h1 ht hne
  have h0 := h0 hne
  have h2 : Nn n1 p ≠ ⊤ := fun h => by rw [h, ENNReal.mul_top hne] at h1; exact lt_irrefl _ h1
  simp only [f1, f2, indicator_of_mem (show p ∈ {p : ℝ × ℝ | (t : ℝ) < p.2} from ht)] at hp
  rw [← mul_assoc] at hp
  rw [mul_comm (n1 p.1 p.2)]
  exact (ENNReal.mul_left_inj h0 h2).1 hp

/-- All tests of the path up to `t`. -/
lemma all_tests (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hμ : S42.IsCauchySide μ)
    (hH : S42.Harmonic n1 μ) {k : ℝ≥0∞} (hk : Prodk n1 k) (hkt : k < ⊤) (t : ℝ≥0) :
    ∀ᵐ p ∂volume.restrict S41.quadrant, (t : ℝ) < p.2 → n1 p.1 p.2 ≠ 0 →
      ∀ F : SP → ℝ≥0∞, Measurable F → n1 p.1 p.2 * ∫⁻ x, F (stop t x) ∂K p = R n1 μ t t F p := by
  have := hμ.prob
  filter_upwards [ae_all_iff.2 fun a : ℚ => one_set hn hμ hH hk hkt t (measurableSet_cell a),
    one_set hn hμ hH hk hkt t .univ, Nn_ne hn, mass_lt hn hμ hH hk hkt] with p h1 h2 h0 h3 ht hne F hF
  have hfin : n1 p.1 p.2 ≠ ⊤ := fun h => by
    rw [h, ENNReal.top_mul (h0 hne)] at h3; exact lt_irrefl _ h3
  have hW : Measurable (W n1 t p) := measurable_W_right hn t p
  have hst : Measurable fun w => stop t (tr p.1 w) := (measurable_stop_tr t).comp measurable_prodMk_left
  let A : Measure SP := n1 p.1 p.2 • (K p).map (stop t)
  let B : Measure SP := (μ.withDensity (W n1 t p)).map fun w => stop t (tr p.1 w)
  have hA : IsFiniteMeasure A := by
    refine ⟨?_⟩
    simp only [A, Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_stop t) .univ]
    exact ENNReal.mul_lt_top hfin.lt_top (measure_lt_top _ _)
  have hB : ∀ G : SP → ℝ≥0∞, Measurable G → ∫⁻ x, G x ∂B = R n1 μ t t G p := fun G hG => by
    rw [lintegral_map hG hst]
    exact lintegral_withDensity_eq_lintegral_mul _ hW (hG.comp hst)
  have hBs : ∀ E : Set SP, MeasurableSet E → B E = R n1 μ t t (E.indicator 1) p := fun E hE => by
    rw [← lintegral_indicator_one hE, hB _ (measurable_one.indicator hE)]
  have hAs : ∀ E : Set SP, MeasurableSet E → A E = n1 p.1 p.2 * K p (stop t ⁻¹' E) := fun E hE => by
    simp only [A, Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_stop t) hE]
  have e : A = B := sp_ext (fun a => by rw [hAs _ (measurableSet_cell a), hBs _ (measurableSet_cell a), h1 a ht hne])
    (by rw [hAs _ .univ, hBs _ .univ, h2 ht hne])
  rw [← hB F hF, ← e]
  simp only [A, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_map hF (measurable_stop t)]

lemma path_ae (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hμ : S42.IsCauchySide μ)
    (hH : S42.Harmonic n1 μ) {k : ℝ≥0∞} (hk : Prodk n1 k) (hkt : k < ⊤) :
    ∀ᵐ p ∂volume.restrict S41.quadrant, n1 p.1 p.2 ≠ 0 → ∀ᵐ x ∂K p, IsPath p x := by
  have h1 : ∀ᵐ q ∂J.fst ⊗ₘ K, q ∈ good := by
    rw [J_eq]; filter_upwards [ae_J hμ] with q hq using hq.1
  obtain ⟨S, hS, hSm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 (Measure.ae_ae_of_ae_compProd h1))
  have h2 := fst_formula hn hμ hH hk hkt (g := S.indicator 1) (measurable_one.indicator hSm)
  rw [lintegral_indicator_one hSm, h0, mul_zero] at h2
  have h3 := (lintegral_eq_zero_iff ((measurable_one.indicator hSm).mul (hn.mul (measurable_Nn hn)))).1 h2.symm
  filter_upwards [h3, Nn_ne hn, ae_restrict_mem measurableSet_quadrant] with p h3 h4 hp hne
  have hpS : p ∉ S := fun h => by
    have h3 : S.indicator (1 : ℝ × ℝ → ℝ≥0∞) p * (n1 p.1 p.2 * Nn n1 p) = 0 := h3
    rw [indicator_of_mem h, Pi.one_apply, one_mul] at h3
    exact (mul_ne_zero hne (h4 hne)) h3
  have h5 : ∀ᵐ x ∂K p, (p, x) ∈ good := by
    by_contra hc; exact hpS (hS hc)
  filter_upwards [h5] with x hx using isPath_of_good hp hx

/-- The bridge; for lengths of mass 0 any path will do. -/
def bridge (n1 : ℝ → ℝ → ℝ≥0∞) (p : ℝ × ℝ) : Measure SP :=
  if n1 p.1 p.2 = 0 then Measure.dirac (ramp p) else K p

theorem bridge_isBridge (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hμ : S42.IsCauchySide μ)
    (hH : S42.Harmonic n1 μ) {k : ℝ≥0∞} (hk : Prodk n1 k) (hkt : k < ⊤) :
    S42.IsBridge n1 μ (bridge n1) where
  meas := Measurable.ite (hn (measurableSet_singleton 0)) (Measure.measurable_dirac.comp measurable_ramp) K.measurable
  prob p := by unfold bridge; split_ifs <;> infer_instance
  path := by
    filter_upwards [path_ae hn hμ hH hk hkt, ae_restrict_mem measurableSet_quadrant] with p h hp
    by_cases h0 : n1 p.1 p.2 = 0
    · simp only [bridge, if_pos h0]
      obtain ⟨S, hS, hSm, h1⟩ : ∃ S : Set SP, {ramp p}ᶜ ⊆ S ∧ MeasurableSet S ∧ Measure.dirac (ramp p) S = 0 :=
        ⟨{ramp p}ᶜ, subset_rfl, (measurableSet_singleton _).compl, by
          rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp⟩
      have : ∀ᵐ x ∂Measure.dirac (ramp p), x = ramp p := measure_mono_null hS h1
      filter_upwards [this] with x hx
      rw [hx]; exact ramp_path hp
    · simp only [bridge, if_neg h0]
      exact h h0
  pre t := by
    have := hμ.prob
    filter_upwards [all_tests hn hμ hH hk hkt t, ae_fst (ae_srv (ν := μ) t),
      (ae_restrict_iff' measurableSet_quadrant).2 (R_univ hμ hH t)] with p h1 h2 h3 ht F hF
    have hF' : Measurable fun x : SP => F x.val := hF.comp measurable_subtype_coe
    refine Eq.trans ?_ (pre_iff (F := fun x : SP => F x.val) h2).symm
    by_cases h0 : n1 p.1 p.2 = 0
    · rw [h0, zero_mul]
      have h3 := h3 ht
      rw [h0] at h3
      have h4 : W n1 t p =ᵐ[μ] 0 := by
        refine (lintegral_eq_zero_iff (measurable_W_right hn t p)).1 ?_
        rw [← h3]; simp [R]
      refine ((lintegral_congr_ae ?_).trans lintegral_zero).symm
      filter_upwards [h4] with w hw
      rw [hw]; simp
    · simp only [bridge, if_neg h0]
      exact h1 ht h0 _ hF'

end CriticalFK.P455

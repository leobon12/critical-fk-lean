import CriticalFK.P443Blend
import CriticalFK.P33Ends
import CriticalFK.S08DefsConvergence

/-! P443: the blended conditioned walk is a function of a prefix; its exact change of measure to
the unconditioned walk; the error of the blend at the end. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators Classical
namespace CriticalFK.P443
open CriticalFK.P33

variable {w : ℤ → ℝ}

lemma step_value {a : ℝ} (ha : 0 < a) (x : ℕ → E2) (u : ℝ≥0) :
    (GMCTilings.stepPath (Real.toNNReal (1 / a)) x : S08.VectorPath) u = x ⌊(u : ℝ) * a⌋₊ := by
  have h0 : 0 < Real.toNNReal (1 / a) := Real.toNNReal_pos.2 (by positivity)
  have hf : ⌊u / Real.toNNReal (1 / a)⌋₊ = ⌊(u : ℝ) * a⌋₊ := by
    have e : ((u / Real.toNNReal (1 / a) : ℝ≥0) : ℝ) = (u : ℝ) * a := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ (by positivity)]; field_simp
    refine (Nat.floor_eq_iff zero_le).2 ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, e]; exact Nat.floor_le (by positivity)
    · rw [← NNReal.coe_lt_coe, e]; exact Nat.lt_floor_add_one _
  rw [stepPath_eval h0, hf]

/-- Scaled partial sums as a vector. -/
def scaled (P : ℝ) (v : ℝ × ℝ) : E2 := WithLp.toLp 2 ![v.1 / P, v.2 / P]

lemma scaled_eq (P : ℝ) (v : ℝ × ℝ) : scaled P v = P162.pairVector (v.1 / P, v.2 / P) := rfl

lemma unit_value {n : ℕ} (hn : 0 < n) (P : ℝ) (v : Fin n → S08.RawMove) (u : ℝ≥0) :
    S12.unitWordPath P v u = scaled P (S08.wordVector v ⌊(u : ℝ) * n⌋₊) :=
  step_value (by exact_mod_cast hn) _ u

/-- The first `m` moves of an infinite sequence. -/
def head (m : ℕ) (ω : S08.RawSequence) : Fin m → S08.RawMove := fun i => ω i

lemma measurable_head (m : ℕ) : Measurable (head m) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma head_vector {m j : ℕ} (hj : j ≤ m) (ω : S08.RawSequence) :
    ∑ i ∈ Finset.range j, S08.rawVector (ω i) = S08.wordVector (head m ω) j := by
  rw [wordVector_range _ hj]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : i < m := (Finset.mem_range.1 hi).trans_le hj
  rw [incr, dite_eq_left this]; rfl

lemma raw_value {P : ℝ} (hP : 1 < P) (ω : S08.RawSequence) {m : ℕ} (u : ℝ≥0)
    (hu : ⌊(u : ℝ) * F05.peelingTime P⌋₊ ≤ m) :
    S08.rawSequencePath P 0 ω u =
      scaled P (S08.wordVector (head m ω) ⌊(u : ℝ) * F05.peelingTime P⌋₊) := by
  unfold S08.rawSequencePath
  rw [step_value (peelingTime_pos hP)]
  simp only [head_vector hu, Prod.fst_zero, Prod.snd_zero, zero_add]
  rfl

/-- Number of steps read by the blended path. -/
def cutStep (δ : ℝ) (n : ℕ) : ℕ := ⌊(1 - δ / 2) * n⌋₊

lemma cutStep_le {δ : ℝ} (h1 : δ ≤ 1) (n : ℕ) : (cutStep δ n : ℝ) ≤ (1 - δ / 2) * n :=
  Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))

lemma cutStep_le' {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) (n : ℕ) : cutStep δ n ≤ n := by
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : (cutStep δ n : ℝ) ≤ n := (cutStep_le h1 n).trans (by nlinarith)
  exact_mod_cast this

/-- The blended path as a function of a word of length `cutStep δ n`. -/
def pre (δ P : ℝ) (n : ℕ) (ζ : E2) (v : Fin (cutStep δ n) → S08.RawMove) : S08.VectorPath :=
  blend (ramp δ) 1 ζ (GMCTilings.stepPath (Real.toNNReal (1 / (n : ℝ)))
    fun j => scaled P (S08.wordVector v j))

lemma blend_unit {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) {n : ℕ} (hn : 0 < n) (P : ℝ) (ζ : E2)
    (v : Fin n → S08.RawMove) : blend (ramp δ) 1 ζ (S12.unitWordPath P v) =
      pre δ P n ζ (takePrefix (cutStep_le' h0 h1 n) v) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine GMCTilings.CadlagPath.ext (funext fun u => ?_)
  unfold pre
  rw [blend_apply, blend_apply]
  rcases le_or_gt (1 - δ / 2) (u : ℝ) with h | h
  · rw [ramp_zero h0 h, zero_smul, zero_smul]
  · have hj : ⌊(u : ℝ) * n⌋₊ ≤ cutStep δ n := Nat.floor_mono (by gcongr)
    rw [one_mul, unit_value hn, step_value hn', wordVector_prefix _ v hj]

lemma blend_raw {δ : ℝ} (h0 : 0 < δ) {n : ℕ} (hn : 0 < n) {P : ℝ} (hP : 1 < P)
    (ζ : E2) (ω : S08.RawSequence) :
    blend (ramp δ) (duration P n).toNNReal ζ (S08.rawSequencePath P 0 ω) =
      pre δ P n ζ (head _ ω) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hT := peelingTime_pos hP
  refine GMCTilings.CadlagPath.ext (funext fun u => ?_)
  unfold pre
  rw [blend_apply, blend_apply]
  rcases le_or_gt (1 - δ / 2) (u : ℝ) with h | h
  · rw [ramp_zero h0 h, zero_smul, zero_smul]
  · have hj : ⌊(u : ℝ) * n⌋₊ ≤ cutStep δ n := Nat.floor_mono (by gcongr)
    have e : (((duration P n).toNNReal * u : ℝ≥0) : ℝ) * F05.peelingTime P = (u : ℝ) * n := by
      rw [NNReal.coe_mul, Real.coe_toNNReal (duration P n) (div_nonneg hn'.le hT.le)]
      unfold duration; field_simp
    rw [one_mul, raw_value hP ω (m := cutStep δ n) _ (by rw [e]; exact hj), e, step_value hn']

lemma eval_raw {P : ℝ} (hP : 1 < P) (m : ℕ) (ω : S08.RawSequence) :
    S08.vectorEval (S08.rawSequencePath P 0 ω) (duration P m).toNNReal =
      S12.scaledEndpoint P (S12.integerEndpoint (head m ω)) := by
  have hT := peelingTime_pos hP
  have e : (((duration P m).toNNReal : ℝ≥0) : ℝ) * F05.peelingTime P = m := by
    rw [Real.coe_toNNReal (duration P m) (div_nonneg (Nat.cast_nonneg m) hT.le)]
    unfold duration; field_simp
  have h := raw_value hP ω (m := m) (duration P m).toNNReal (by rw [e, Nat.floor_natCast])
  rw [e, Nat.floor_natCast, wordVector_end] at h
  unfold S08.vectorEval
  rw [h]; rfl

/-- Exact change of measure, followed by a uniform approximation of the likelihood. -/
theorem walk_transfer (h : LogTail w) {μ : Measure S08.RawSequence} [IsProbabilityMeasure μ]
    (hμ : ∀ n, μ.map (head n) = wordLaw w n) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) {P t : ℝ}
    (hP : 1 < P) {z : S12.IntegerEndpoint} (hn : 0 < S12.stepCount P t)
    (hz : 0 < endMass w (S12.stepCount P t) z) (ζ : E2)
    {F : S08.VectorPath → ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ p, |F p| ≤ M)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) {ε : ℝ}
    (hε : ∀ y : S12.IntegerEndpoint,
      |prefixLikelihood w (cutStep δ (S12.stepCount P t)) (S12.stepCount P t) z y -
        g (S12.scaledEndpoint P y)| ≤ ε) :
    |(∫ p, F (blend (ramp δ) 1 ζ p) ∂pathBridge w P t z) -
      ∫ p, g (S08.vectorEval p (duration P (cutStep δ (S12.stepCount P t))).toNNReal) *
        F (blend (ramp δ) (duration P (S12.stepCount P t)).toNNReal ζ p)
          ∂μ.map (S08.rawSequencePath P 0)| ≤ ε * M := by
  set n := S12.stepCount P t with hndef
  set m := cutStep δ n with hm
  have hmn : m ≤ n := cutStep_le' h0 h1 n
  have := h.isProbabilityMeasure_word m
  let H : (Fin m → S08.RawMove) → ℝ := fun v => F (pre δ P n ζ v)
  let l : (Fin m → S08.RawMove) → ℝ := fun v => prefixLikelihood w m n z (S12.integerEndpoint v)
  let k : (Fin m → S08.RawMove) → ℝ := fun v => g (S12.scaledEndpoint P (S12.integerEndpoint v))
  have hl0 : ∀ v, 0 ≤ l v := fun v => div_nonneg (endMass_nonneg _ _) (endMass_nonneg _ _)
  have hB : Measurable fun p : S08.VectorPath => F (blend (ramp δ) 1 ζ p) :=
    hF.comp (measurable_blend _ _ _)
  have mm : ∀ G : (Fin m → S08.RawMove) → ℝ, AEStronglyMeasurable G (wordLaw w m) := fun G =>
    (measurable_of_countable G).aestronglyMeasurable
  have e1 : ∫ p, F (blend (ramp δ) 1 ζ p) ∂pathBridge w P t z = ∫ v, l v * H v ∂wordLaw w m := by
    unfold pathBridge
    rw [integral_map (measurable_of_countable _).aemeasurable hB.aestronglyMeasurable]
    have e : ∀ v : Fin n → S08.RawMove, F (blend (ramp δ) 1 ζ (S12.unitWordPath P v)) =
        H (takePrefix hmn v) := fun v => congrArg F (blend_unit h0 h1 hn P ζ v)
    rw [integral_congr_ae (ae_of_all _ e),
      ← integral_map (φ := takePrefix hmn) (f := H) (measurable_of_countable _).aemeasurable
        (measurable_of_countable H).aestronglyMeasurable, (prefix_law h hmn hz).2,
      integral_withDensity_eq_integral_toReal_smul (measurable_of_countable _)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hl0 v)]
  have hR : Measurable fun p : S08.VectorPath =>
      g (S08.vectorEval p (duration P m).toNNReal) *
        F (blend (ramp δ) (duration P n).toNNReal ζ p) :=
    (hg.comp (P33.measurable_vectorEval _)).mul (hF.comp (measurable_blend _ _ _))
  have e2 : ∫ p, g (S08.vectorEval p (duration P m).toNNReal) *
        F (blend (ramp δ) (duration P n).toNNReal ζ p) ∂μ.map (S08.rawSequencePath P 0) =
      ∫ v, k v * H v ∂wordLaw w m := by
    rw [integral_map (P162.measurable_rawSequencePath P 0).aemeasurable hR.aestronglyMeasurable,
      ← hμ m, integral_map (measurable_head m).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [eval_raw hP, blend_raw h0 hn hP]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (pre δ P n ζ fun _ => (.left, 0)))
  have hdiff : ∀ v, |l v - k v| ≤ ε := fun v => hε _
  have hlb : ∀ v, |l v| ≤ C + ε := fun v => by
    have a1 := abs_add_le (l v - k v) (k v)
    rw [sub_add_cancel] at a1
    linarith [hdiff v, hC (S12.scaledEndpoint P (S12.integerEndpoint v))]
  have i1 : Integrable (fun v => l v * H v) (wordLaw w m) :=
    Integrable.of_bound (mm _) ((C + ε) * M) (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hlb v) (hM _) (abs_nonneg _) ((abs_nonneg _).trans (hlb v)))
  have i2 : Integrable (fun v => k v * H v) (wordLaw w m) :=
    Integrable.of_bound (mm _) (C * M) (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hC _) (hM _) (abs_nonneg _) ((abs_nonneg _).trans (hC 0)))
  rw [e1, e2, ← integral_sub i1 i2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := ε * M) (ae_of_all _ fun v => ?_)).trans ?_
  · rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hdiff v) (hM _) (abs_nonneg _) ((abs_nonneg _).trans (hdiff v))
  · simp

lemma dist_pair_le {a b : ℝ × ℝ} {ε : ℝ} (h : ‖a - b‖ ≤ ε) :
    dist (P162.pairVector a) (P162.pairVector b) ≤ 2 * ε := by
  have h1 : |a.1 - b.1| ≤ ε := (norm_fst_le (a - b)).trans h
  have h2 : |a.2 - b.2| ≤ ε := (norm_snd_le (a - b)).trans h
  have h0 : 0 ≤ ε := (abs_nonneg _).trans h1
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  change dist a.1 b.1 ^ 2 + dist a.2 b.2 ^ 2 ≤ _
  rw [Real.dist_eq, Real.dist_eq]
  have := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have := pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith

/-- Error of the blend for the conditioned walk. -/
theorem walk_end (h : LogTail w) {δ ε η P t : ℝ} (h0 : 0 < δ) (hε : 0 < ε) (hη : 0 ≤ η)
    {z : S12.IntegerEndpoint} (hn : 0 < S12.stepCount P t)
    (hz : 0 < endMass w (S12.stepCount P t) z)
    [IsProbabilityMeasure (pathBridge w P t z)]
    (ho : pathBridge w P t z {p | S12.bridgeEndOscillation ε δ (S12.scaledEndpoint P z) p} ≤
      ENNReal.ofReal η)
    {F : S08.VectorPath → ℝ} {K : ℝ≥0} (hK : LipschitzWith K F) {M : ℝ} (hM : ∀ p, |F p| ≤ M)
    (N : ℕ) :
    |(∫ p, F p ∂pathBridge w P t z) - ∫ p, F (blend (ramp δ) 1
        (P162.pairVector (S12.scaledEndpoint P z)) p) ∂pathBridge w P t z| ≤
      K * (2 * ε + 2⁻¹ ^ N) + 2 * M * η := by
  set n := S12.stepCount P t
  set ζ := P162.pairVector (S12.scaledEndpoint P z)
  set β := pathBridge w P t z
  let O : Set S08.VectorPath := {p | S12.bridgeEndOscillation ε δ (S12.scaledEndpoint P z) p}
  have hO : MeasurableSet O := measurableSet_oscillation h0.le _
  let U : (Fin n → S08.RawMove) → S08.VectorPath := S12.unitWordPath P
  have hU : Measurable U := measurable_of_countable _
  let O' : Set (Fin n → S08.RawMove) := U ⁻¹' O
  have hO' : MeasurableSet O' := hU hO
  have hFm : Measurable F := hK.continuous.measurable
  have hBm : Measurable fun p => F (blend (ramp δ) 1 ζ p) := hFm.comp (measurable_blend _ _ _)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (U fun _ => (.left, 0)))
  have hwp : IsProbabilityMeasure (wordBridge w n z) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).1
      (show IsProbabilityMeasure (pathBridge w P t z) from inferInstance)
  have hb : (wordBridge w n z).real O' ≤ η := by
    have e : wordBridge w n z O' = β O := (Measure.map_apply hU hO).symm
    rw [measureReal_def, e]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ho).trans (ENNReal.toReal_ofReal hη).le
  have hs : ∀ᵐ v ∂wordBridge w n z, S12.integerEndpoint v = z := bridge_support h hz
  have i1 : Integrable (fun v => F (U v)) (wordBridge w n z) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable M (ae_of_all _ fun v => hM _)
  have i2 : Integrable (fun v => F (blend (ramp δ) 1 ζ (U v))) (wordBridge w n z) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable M (ae_of_all _ fun v => hM _)
  have i3 : Integrable (O'.indicator fun _ => (1 : ℝ)) (wordBridge w n z) :=
    (integrable_const 1).indicator hO'
  have e1 : ∫ p, F p ∂β = ∫ v, F (U v) ∂wordBridge w n z :=
    integral_map hU.aemeasurable hFm.aestronglyMeasurable
  have e2 : ∫ p, F (blend (ramp δ) 1 ζ p) ∂β =
      ∫ v, F (blend (ramp δ) 1 ζ (U v)) ∂wordBridge w n z :=
    integral_map hU.aemeasurable hBm.aestronglyMeasurable
  have hρ : 0 ≤ 2 * ε + (2⁻¹ : ℝ) ^ N := by positivity
  rw [e1, e2, ← integral_sub i1 i2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := fun v => K * (2 * ε + 2⁻¹ ^ N) +
    2 * M * O'.indicator (fun _ => (1 : ℝ)) v)
    ((integrable_const _).add (i3.const_mul _)) ?_).trans ?_
  · filter_upwards [hs] with v hv
    rw [Real.norm_eq_abs]
    by_cases hvO : v ∈ O'
    · rw [indicator_of_mem hvO, mul_one]
      have a1 := abs_sub (F (U v)) (F (blend (ramp δ) 1 ζ (U v)))
      have a2 := hM (U v)
      have a3 := hM (blend (ramp δ) 1 ζ (U v))
      have a4 : 0 ≤ (K : ℝ) * (2 * ε + 2⁻¹ ^ N) := mul_nonneg K.2 hρ
      linarith
    · rw [indicator_of_notMem hvO, mul_zero, add_zero]
      have near : ∀ u : ℝ≥0, 1 - δ < (u : ℝ) → dist (U v u) ζ ≤ 2 * ε := by
        intro u hu
        rcases le_or_gt (u : ℝ) 1 with h1 | h1
        · rw [P162.vector_eq_pair]
          refine dist_pair_le (not_lt.1 fun hlt => hvO ?_)
          exact Or.inr ⟨u, hu.le, h1, hlt⟩
        · have hj : n ≤ ⌊(u : ℝ) * n⌋₊ := Nat.le_floor (by
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            nlinarith)
          have e : S08.wordVector v ⌊(u : ℝ) * n⌋₊ = S08.wordVector v n := by
            unfold S08.wordVector
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [ite_eq_left (i.isLt.trans_le hj), ite_eq_left i.isLt]
          have e' : U v u = ζ := by
            refine (unit_value hn P v u).trans ?_
            rw [e, wordVector_end, hv]; rfl
          rw [e', dist_self]; positivity
      have a1 := edist_le_of_uniform N (dist_blend_le h0 (by positivity) near)
      have a2 : edist (F (U v)) (F (blend (ramp δ) 1 ζ (U v))) ≤
          ENNReal.ofReal (K * (2 * ε + 2⁻¹ ^ N)) := by
        refine (hK (U v) _).trans ((mul_le_mul_right a1 _).trans (le_of_eq ?_))
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos two_pos,
          ENNReal.ofReal_ofNat]
        rw [ENNReal.ofReal_coe_nnreal]
      rw [edist_dist, Real.dist_eq] at a2
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.2 hρ)).1 a2
  · rw [integral_add (integrable_const _) (i3.const_mul _), integral_const,
      integral_const_mul (2 * M) (O'.indicator fun _ => (1 : ℝ)), integral_indicator_const _ hO']
    simp only [probReal_univ, smul_eq_mul, one_mul, mul_one]
    gcongr

end CriticalFK.P443

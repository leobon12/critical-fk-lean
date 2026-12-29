import CriticalFK.P1298Ratio
import CriticalFK.P443

/-! Words with prescribed length and endpoint: their mean of a path reading, and its limit at
positive durations (bridge theorem, linear change of time). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1333
open I01

/-- The path of the empty word: constant zero. -/
def nilPath : S12.SidePath := stepWordPath 0 []

/-- Linear change of time. -/
def stretch (c : ℝ≥0) (p : S12.SidePath) : S12.SidePath := P443.blend (ContinuousMap.const _ 1) c 0 p

theorem stretch_apply (c : ℝ≥0) (p : S12.SidePath) (u : ℝ≥0) : stretch c p u = p (c * u) := by
  unfold stretch
  rw [P443.blend_apply]
  simp

theorem stretch_tendsto {X : ℕ → S12.SidePath} {x : S12.SidePath} (hX : Tendsto X atTop (𝓝 x))
    {c : ℕ → ℝ≥0} {t : ℝ≥0} (ht : 0 < t) (hc : Tendsto c atTop (𝓝 t)) :
    Tendsto (fun n => stretch (c n) (X n)) atTop (𝓝 (stretch t x)) :=
  P443.tendsto_blend (L := 0) (fun _ => zero_le_one) (fun _ => le_rfl) le_rfl
    (fun u v => by simp) hX ht hc tendsto_const_nhds

theorem word_take {n : ℕ} (w : Fin n → S08.RawMove) (k : ℕ) :
    S08.wordVector w k =
      ((((((List.ofFn w).take k).map fun z => if z.1 = .left then z.2 else 0).sum : ℤ) : ℝ),
        (((((List.ofFn w).take k).map fun z => if z.1 = .right then z.2 else 0).sum : ℤ) : ℝ)) := by
  have h : ∀ g : S08.RawMove → ℤ, (((List.ofFn w).take k).map g).sum =
      ∑ i : Fin n, if i.val < k then g (w i) else 0 := by
    intro g
    rw [List.map_take, List.map_ofFn, List.sum_take_ofFn, Finset.sum_filter]
    rfl
  rw [h, h]
  unfold S08.wordVector
  apply Prod.ext
  · simp only [Prod.fst_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp_all [S08.rawVector]
    cases h3 : (w i).1 <;> simp_all
  · simp only [Prod.snd_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp_all [S08.rawVector]
    cases h3 : (w i).1 <;> simp_all

theorem stretch_unit {P : ℝ} (hP : 1 < P) {n : ℕ} (hn : 0 < n) (w : Fin n → S08.RawMove) :
    stretch (Real.toNNReal (F05.peelingTime P / n)) (S12.unitWordPath P w) =
      stepWordPath P (List.ofFn w) := by
  have hT := P1298.peelingTime_pos hP
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < Real.toNNReal (1 / F05.peelingTime P) := Real.toNNReal_pos.2 (by positivity)
  have h2 : 0 < Real.toNNReal (1 / (n:ℝ)) := Real.toNNReal_pos.2 (by positivity)
  refine GMCTilings.CadlagPath.ext (funext fun u => ?_)
  rw [stretch_apply]
  unfold S12.unitWordPath stepWordPath GMCTilings.stepPath
  rw [dite_eq_left h1, dite_eq_left h2]
  dsimp only
  unfold GMCTilings.stepFun
  have e : Real.toNNReal (F05.peelingTime P / n) * u / Real.toNNReal (1 / (n:ℝ)) =
      u / Real.toNNReal (1 / F05.peelingTime P) := by
    apply NNReal.coe_injective
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    field_simp
  rw [e]
  simp only [word_take]

/-- Mean of a path reading over the raw words of length n with endpoint z. -/
def wordMean (P : ℝ) (n : ℕ) (z : ℤ × ℤ) (h : S12.SidePath →ᵇ ℝ) : ℝ :=
  ∫ w, h (stepWordPath P (List.ofFn w)) ∂S12.normalizeRestriction
    (S08.rawWordLaw S03.cStar S03.f S03.gTilde n) {w | S12.integerEndpoint w = z}

theorem normalize_cases {X : Type*} [MeasurableSpace X] (μ : Measure X) (A : Set X) :
    IsFiniteMeasure (S12.normalizeRestriction μ A) ∧ S12.normalizeRestriction μ A univ ≤ 1 := by
  unfold S12.normalizeRestriction
  split_ifs with h
  · have e : ((μ A)⁻¹ • μ.restrict A) univ = 1 := by
      rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel h.1.ne' h.2.ne]
    exact ⟨⟨by rw [e]; exact ENNReal.one_lt_top⟩, e.le⟩
  · exact ⟨inferInstance, by simp⟩

theorem wordMean_le (P : ℝ) (n : ℕ) (z : ℤ × ℤ) (h : S12.SidePath →ᵇ ℝ) :
    |wordMean P n z h| ≤ ‖h‖ := by
  have hm := normalize_cases (S08.rawWordLaw S03.cStar S03.f S03.gTilde n)
    {w | S12.integerEndpoint w = z}
  have := hm.1
  have h1 := norm_integral_le_of_norm_le_const (μ := S12.normalizeRestriction
    (S08.rawWordLaw S03.cStar S03.f S03.gTilde n) {w | S12.integerEndpoint w = z})
    (f := fun w => h (stepWordPath P (List.ofFn w))) (C := ‖h‖)
    (ae_of_all _ fun w => h.norm_coe_le_norm _)
  refine h1.trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact ENNReal.toReal_mono ENNReal.one_ne_top hm.2

theorem wordMean_bridge {P : ℝ} (hP : 1 < P) (t : ℝ) (hn : 0 < S12.stepCount P t) (z : ℤ × ℤ)
    (h : S12.SidePath →ᵇ ℝ) :
    wordMean P (S12.stepCount P t) z h =
      ∫ p, h (stretch (Real.toNNReal (F05.peelingTime P / S12.stepCount P t)) p)
        ∂S12.endpointBridge P t z := by
  have hm : Measurable fun p : S12.SidePath =>
      h (stretch (Real.toNNReal (F05.peelingTime P / S12.stepCount P t)) p) :=
    h.continuous.measurable.comp (P443.measurable_blend _ _ _)
  unfold S12.endpointBridge
  rw [integral_map (measurable_of_countable _).aemeasurable hm.aestronglyMeasurable]
  simp only [stretch_unit hP hn]
  rfl

/-- The limiting mean of a path reading at duration t > 0 and endpoint ζ. -/
def bridgeMean (t : ℝ) (ζ : ℝ × ℝ) (h : S12.SidePath →ᵇ ℝ) : ℝ :=
  ∫ p, h (stretch (Real.toNNReal t⁻¹) p) ∂S12.pairBridge t ζ

theorem wordMean_tendsto {P t : ℕ → ℝ} {z : ℕ → ℤ × ℤ} {T : ℝ} {Z : ℝ × ℝ}
    (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop) (hT : 0 < T)
    (ht : Tendsto t atTop (𝓝 T))
    (hz : Tendsto (fun j => S12.scaledEndpoint (P j) (z j)) atTop (𝓝 Z))
    (h : S12.SidePath →ᵇ ℝ) :
    Tendsto (fun j => wordMean (P j) (S12.stepCount (P j) (t j)) (z j) h) atTop
      (𝓝 (bridgeMean T Z h)) := by
  have hb := P443.L7_8_bridges_of P73.E3_3_of P t z T Z hP1 hP hT ht hz
  have hprob := (P442.L7_8_kernel_of T hT Z).1.1
  have hw : S03.WeakLimit (fun j => S12.endpointBridge (P j) (t j) (z j)) (S12.pairBridge T Z) := by
    refine ⟨fun j => ?_, inferInstance, fun f => hb f f.continuous f.isBounded_range⟩
    have := (normalize_cases (S08.rawWordLaw S03.cStar S03.f S03.gTilde
      (S12.stepCount (P j) (t j))) {w | S12.integerEndpoint w = z j}).1
    unfold S12.endpointBridge
    infer_instance
  have hd : Tendsto (fun j => F05.peelingTime (P j) / S12.stepCount (P j) (t j)) atTop
      (𝓝 T⁻¹) := by
    refine ((P443.duration_tendsto hP1 hP hT ht).inv₀ hT.ne').congr fun j => ?_
    unfold P33.duration
    rw [inv_div]
  have hpos : ∀ᶠ j in atTop, 0 < F05.peelingTime (P j) / S12.stepCount (P j) (t j) :=
    hd.eventually (lt_mem_nhds (inv_pos.2 hT))
  let X := {c : ℝ≥0 // 0 < c}
  let x₀ : X := ⟨Real.toNNReal T⁻¹, Real.toNNReal_pos.2 (inv_pos.2 hT)⟩
  let x : ℕ → X := fun j =>
    if hj : 0 < F05.peelingTime (P j) / S12.stepCount (P j) (t j) then
      ⟨Real.toNNReal (F05.peelingTime (P j) / S12.stepCount (P j) (t j)), Real.toNNReal_pos.2 hj⟩
    else x₀
  have hx : Tendsto x atTop (𝓝 x₀) := by
    rw [tendsto_subtype_rng]
    refine ((continuous_real_toNNReal.tendsto _).comp hd).congr' ?_
    filter_upwards [hpos] with j hj
    simp only [x, dite_eq_left hj, Function.comp]
  have hc : Continuous fun q : X × S12.SidePath => h (stretch q.1.1 q.2) := by
    refine h.continuous.comp (continuous_iff_seqContinuous.2 fun q q₀ hq => ?_)
    exact stretch_tendsto ((continuous_snd.tendsto q₀).comp hq) q₀.1.2
      (((continuous_subtype_val.comp continuous_fst).tendsto q₀).comp hq)
  let G : X × S12.SidePath →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _ hc ‖h‖
    fun q => h.norm_coe_le_norm _
  have hm := P1298.moving_limit _ _ hw (by simp) x x₀ hx G
  refine hm.congr' ?_
  filter_upwards [hpos] with j hj
  have hn : 0 < S12.stepCount (P j) (t j) := by
    by_contra h0
    rw [Nat.pos_iff_ne_zero, not_not] at h0
    simp [h0] at hj
  rw [wordMean_bridge (hP1 j) _ hn]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change h (stretch (x j).1 p) = _
  simp only [x, dite_eq_left hj]

end CriticalFK.P1333

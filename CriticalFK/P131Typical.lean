import CriticalFK.P131Near
import CriticalFK.P131Whole

/-! P131: U4.7-typical. The second mark is integrated out: the essential infimum over it keeps the bound for the arcs, and at least
half of the second marks are good, so the tail only doubles. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal Classical
namespace CriticalFK.P131
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P91

variable {γ s : ℝ}

theorem measurable_lengthTurn : Measurable fun q : RootedState × ℂ => lengthTurn q.1.1.2.2 q.1.2 q.2 := by
  let κ : Kernel (RootedState × ℂ) ℂ := lenKer.comap (fun q => q.1.1.2.2) measurable_fst.fst.snd.snd
  have mE : MeasurableSet {p : (RootedState × ℂ) × ℂ | p.2 ∈ boundaryCircle ∧ turn p.1.1.2 p.2 < turn p.1.1.2 p.1.2} :=
    (measurableSet_circle.preimage measurable_snd).inter
      (measurableSet_lt (measurable_turn.comp (measurable_fst.fst.snd.prodMk measurable_snd))
        (measurable_turn.comp (measurable_fst.fst.snd.prodMk measurable_fst.snd)))
  have h : Measurable fun q => κ q (Prod.mk q ⁻¹' {p : (RootedState × ℂ) × ℂ | p.2 ∈ boundaryCircle ∧ turn p.1.1.2 p.2 < turn p.1.1.2 p.1.2}) :=
    Kernel.measurable_kernel_prodMk_left mE
  have e : (fun q : RootedState × ℂ => lengthTurn q.1.1.2.2 q.1.2 q.2) = fun q =>
      (κ q (Prod.mk q ⁻¹' {p : (RootedState × ℂ) × ℂ | p.2 ∈ boundaryCircle ∧ turn p.1.1.2 p.2 < turn p.1.1.2 p.1.2})).toReal := by
    funext q
    show _ = (lengthProbability (q.1.1.2.2 : Measure ℂ) (initialArc q.1.2 (turn q.1.2 q.2))).toReal
    rw [lengthTurn, ENNReal.div_eq_inv_mul, lengthProbability, Measure.smul_apply, smul_eq_mul]
  rw [e]; exact h.ennreal_toReal

/-- Bad second marks: too near to the first one, on one of the two sides. -/
def bad (δ : ℝ) : Set (RootedState × ℂ) := {q | lengthTurn q.1.1.2.2 q.1.2 q.2 ∉ Ioo δ (1 - δ)}

theorem bad_half {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) {p : RootedState} (hs : 0 < s) (H : CircleLength p.1.2.2 s)
    (hp : p.2 ∈ boundaryCircle) : markKer p (Prod.mk p ⁻¹' bad δ) ≤ 2⁻¹ := by
  have hm : Measurable (lengthTurn (p.1.2.2 : Measure ℂ) p.2) := by
    have e : lengthTurn (p.1.2.2 : Measure ℂ) p.2 = cdf p.1.2.2 s p.2 ∘ turn p.2 := funext fun y => coord_eq hs H p.2 y
    rw [e]; exact (cdf_cont hs H hp).measurable.comp (measurable_turn_right _)
  have e : markKer p (Prod.mk p ⁻¹' bad δ) = volume.restrict (Ioo (0 : ℝ) 1) (Ioo δ (1 - δ))ᶜ := by
    rw [← map_coord hs H hp, Measure.map_apply hm measurableSet_Ioo.compl]; rfl
  rw [e, Measure.restrict_apply measurableSet_Ioo.compl]
  have hsub : (Ioo δ (1 - δ))ᶜ ∩ Ioo (0 : ℝ) 1 ⊆ Icc 0 δ ∪ Icc (1 - δ) 1 := fun x hx => by
    by_cases h : x ≤ δ
    · exact Or.inl ⟨hx.2.1.le, h⟩
    · refine Or.inr ⟨not_lt.1 fun h' => hx.1 ⟨not_le.1 h, h'⟩, hx.2.2.le⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith [hδ.1]) (by linarith [hδ.1])]
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [h2]; exact ENNReal.ofReal_le_ofReal (by linarith [hδ.2])

/-- The bound read from one sample of the second mark. -/
def raw (K : StripField → ℝ≥0∞) (Φ : HField → ℝ × HField) (γ α δ : ℝ) (q : RootedState × ℂ) : ℝ≥0∞ :=
  K (toStrip γ (cent Φ γ (per q.1.1) q).2) * (ENNReal.ofReal (per q.1.1 ^ S06.beta γ) * ENNReal.ofReal δ ^ α)

theorem measurable_raw {K : StripField → ℝ≥0∞} (mK : Measurable K) {Φ : HField → ℝ × HField} (mΦ : Measurable Φ) (γ α δ : ℝ) :
    Measurable (raw K Φ γ α δ) := by
  have mp : Measurable fun q : RootedState × ℂ => per q.1.1 := measurable_per.comp measurable_fst.fst
  have ml : Measurable fun q : RootedState × ℂ => lev γ (per q.1.1) := (Real.measurable_log.comp mp).const_mul _
  have mc : Measurable fun q : RootedState × ℂ => cent Φ γ (per q.1.1) q :=
    mΦ.comp (S04C3.meas_shift (measurable_marked γ) ml.neg)
  exact (mK.comp ((measurable_toStrip γ).comp mc.snd)).mul ((mp.pow_const _).ennreal_ofReal.mul_const _)

/-- The same with no information at a bad mark. -/
def rawK (K : StripField → ℝ≥0∞) (Φ : HField → ℝ × HField) (γ α δ : ℝ) (p : RootedState) (a : ℂ) : ℝ≥0∞ :=
  if (p, a) ∈ bad δ then ⊤ else raw K Φ γ α δ (p, a)

theorem measurable_rawK {K : StripField → ℝ≥0∞} (mK : Measurable K) {Φ : HField → ℝ × HField} (mΦ : Measurable Φ) (γ α δ : ℝ) :
    Measurable fun q : RootedState × ℂ => rawK K Φ γ α δ q.1 q.2 :=
  Measurable.ite (measurable_lengthTurn measurableSet_Ioo.compl) measurable_const (measurable_raw mK mΦ γ α δ)

/-- The moment of the bound read from one second mark. -/
theorem raw_moment (D : Data γ s) {K : StripField → ℝ≥0∞} (mK : Measurable K) {Φ : HField → ℝ × HField} (mΦ : Measurable Φ)
    (hΦ : (twoLaw γ s).map (fun q => IGBlueprint.shift (cent Φ γ s q).2 (lev γ s)) = diskHalfLaw γ s) {M C : ℝ} (hM : 0 < M)
    (hK : ∫⁻ h, K (unitField γ s h) ^ M ∂fieldLaw γ s ≤ ENNReal.ofReal C) {α δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ q, raw K Φ γ α δ q ^ M ∂twoLaw γ s ≤ ENNReal.ofReal (C * s ^ (S06.beta γ * M) * δ ^ (α * M)) := by
  have hs := D.s_pos
  have mk : Measurable fun q => IGBlueprint.shift (cent Φ γ s q).2 (lev γ s) :=
    S04C3.meas_shift (measurable_cent mΦ γ s).snd measurable_const
  have mu : Measurable fun h => K (unitField γ s h) := mK.comp ((measurable_unitField γ).comp measurable_prodMk_left)
  let f : StripField → ℝ≥0∞ := fun h => (K (unitField γ s h) * ENNReal.ofReal (s ^ S06.beta γ)) ^ M
  have mf : Measurable f := (mu.mul_const _).pow_const M
  have e : ∀ᵐ q ∂twoLaw γ s, raw K Φ γ α δ q ^ M =
      f (toStrip γ (IGBlueprint.shift (cent Φ γ s q).2 (lev γ s))) * ENNReal.ofReal (δ ^ (α * M)) := by
    filter_upwards [D.nice] with q hq
    have hu : unitField γ s (toStrip γ (IGBlueprint.shift (cent Φ γ s q).2 (lev γ s))) = toStrip γ (cent Φ γ s q).2 := by
      show IGBlueprint.shift _ (-lev γ s) = _
      rw [← toStrip_shift, shift_neg'']
    show raw K Φ γ α δ q ^ M = (K (unitField γ s _) * _) ^ M * _
    rw [hu, raw, per_eq hs hq.1, ← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hM.le, ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos hδ]
  have h9 : ∫⁻ q, f (toStrip γ (IGBlueprint.shift (cent Φ γ s q).2 (lev γ s))) ∂twoLaw γ s = ∫⁻ h, f h ∂fieldLaw γ s := by
    rw [D.strip, ← hΦ, lintegral_map mf (measurable_toStrip γ), lintegral_map (f := fun h => f (toStrip γ h)) (mf.comp (measurable_toStrip γ)) mk]
  rw [lintegral_congr_ae e, lintegral_mul_const (f := fun q => f (toStrip γ (IGBlueprint.shift (cent Φ γ s q).2 (lev γ s)))) _
    (mf.comp ((measurable_toStrip γ).comp mk)), h9, ENNReal.ofReal_mul' (Real.rpow_nonneg hδ.le _)]
  exact mul_le_mul_left (moment_scale hs hM mu hK _) _

/-- Markov's inequality with a power. -/
theorem markov_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ≥0∞} (mX : Measurable X) {M B t : ℝ} (hM : 0 < M)
    (ht : 0 < t) (h : ∫⁻ ω, X ω ^ M ∂μ ≤ ENNReal.ofReal B) : μ {ω | ENNReal.ofReal t < X ω} ≤ ENNReal.ofReal (t ^ (-M) * B) := by
  have ht' := Real.rpow_pos_of_pos ht M
  have h1 : μ {ω | ENNReal.ofReal t < X ω} ≤ μ {ω | ENNReal.ofReal (t ^ M) ≤ X ω ^ M} := measure_mono fun ω (hω : ENNReal.ofReal t < X ω) => by
    show ENNReal.ofReal (t ^ M) ≤ X ω ^ M
    rw [← ENNReal.ofReal_rpow_of_pos ht]; exact ENNReal.rpow_le_rpow hω.le hM.le
  refine h1.trans ((meas_ge_le_lintegral_div (mX.pow_const M).aemeasurable (ENNReal.ofReal_pos.2 ht').ne' ENNReal.ofReal_ne_top).trans ?_)
  rw [Real.rpow_neg ht.le, ENNReal.ofReal_mul (inv_nonneg.2 ht'.le), ENNReal.ofReal_inv_of_pos ht', ENNReal.div_eq_inv_mul]
  exact mul_le_mul_right h _

/-- **U4.7-typical**, also at the end point `1/4`, together with the laws which are used. -/
theorem typical_core (e : S06.E4_1) (m : S06.U4_10_moments) (h6 : S06.U4_6_pullback_repaired) (h43 : S04.U4_3_intrinsic_version)
    (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) {M : ℝ} (hM : 0 < M) :
    ∃ θ ∈ Ioo (1/2 : ℝ) 1, ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ C > 0, ∀ γ ∈ Ioc γ₀ (2 : ℝ), (∀ s > 0, Data γ s) ∧
      ∀ δ ∈ Ioc (0 : ℝ) (1/4), ∃ T : RootedState → ℝ≥0∞, Measurable T ∧ ∀ s > 0,
        (∀ᵐ p ∂sampledRootLaw γ s, ∀ A : Set ℂ, IncidentArc p.1.2.2 p.2 δ A → ImageBound γ p.1.1 A (T p)) ∧
        ∀ t > 0, sampledRootLaw γ s {p | ENNReal.ofReal t < T p} ≤
          ENNReal.ofReal (C * t^(-M) * s^(S06.beta γ * M) * δ^(alpha γ θ * M)) := by
  obtain ⟨θ, hθ, γ₀, hγ₀, C, hC, H, mH, h⟩ := access e m h1 h2 hM
  refine ⟨θ, hθ, γ₀, hγ₀, 2 * C, by positivity, fun γ hγ => ⟨fun s hs => (h γ hγ s hs).1, fun δ hδ => ?_⟩⟩
  obtain ⟨Φ, mΦ, hΦ⟩ := centered (h γ hγ 1 one_pos).1
  let α := alpha γ θ
  have mK := measurable_rawK (mH γ) mΦ γ α δ
  refine ⟨low markKer (rawK (H γ) Φ γ α δ), measurable_low markKer mK, fun s hs => ?_⟩
  obtain ⟨D, a, b⟩ := h γ hγ s hs
  have := D.root
  have hP2 := hΦ s D
  constructor
  · have h3 : ∀ᵐ q ∂(sampledRootLaw γ s) ⊗ₘ markKer, ∀ A : Set ℂ, IncidentArc q.1.1.2.2 q.1.2 δ A →
        ImageBound γ q.1.1.1 A (rawK (H γ) Φ γ α δ q.1 q.2) := by
      have h4 := two_bound h6 h43 D ⟨hγ₀.1.trans hγ.1, hγ.2⟩ (by linarith [hθ.1]) b mΦ hP2
      filter_upwards [h4, D.nice] with q c1 c2 A hA
      unfold rawK
      split_ifs with hb
      · exact imageBound_top (arc_ball hA.1)
      · have := c1 δ hδ.1 (not_not.1 hb) A hA
        rw [raw, per_eq hs c2.1]; exact this
    filter_upwards [Measure.ae_ae_of_ae_compProd h3] with p hp
    exact low_spec (Q := fun T => ∀ A : Set ℂ, IncidentArc p.1.2.2 p.2 δ A → ImageBound γ p.1.1 A T) hp
      (fun T T' hT h A hA => imageBound_mono (h A hA) subset_rfl hT)
      (fun T h A hA => imageBound_closed (arc_ball hA.1) fun T' hT' => h T' hT' A hA)
  · intro t ht
    have h5 := low_tail markKer (μ := sampledRootLaw γ s) (K := rawK (H γ) Φ γ α δ) (K₀ := fun p a => raw (H γ) Φ γ α δ (p, a))
      (measurable_raw (mH γ) mΦ γ α δ) (B := bad δ) (fun p a hb => by unfold rawK; rw [ite_eq_right hb]) D.one
      ((sampled_good hs D.circle).mono fun p hp => bad_half hδ hs hp.1 hp.2) (ENNReal.ofReal t)
    refine h5.trans ?_
    have h6' := markov_pow (measurable_raw (mH γ) mΦ γ α δ) hM ht (raw_moment D (mH γ) mΦ hP2.1 hM a (α := α) hδ.1)
    calc _ ≤ 2 * ENNReal.ofReal (t ^ (-M) * (C * s ^ (S06.beta γ * M) * δ ^ (α * M))) := mul_le_mul_right h6' _
      _ = _ := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul two_pos.le]
        congr 1; ring

theorem U4_7_typical_of (e : S06.E4_1) (m : S06.U4_10_moments) (h6 : S06.U4_6_pullback_repaired) (h43 : S04.U4_3_intrinsic_version)
    (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) : S06.U4_7_typical := by
  intro M hM
  obtain ⟨θ, hθ, γ₀, hγ₀, C, hC, h⟩ := typical_core e m h6 h43 h1 h2 hM
  exact ⟨θ, hθ, γ₀, hγ₀, C, hC, fun γ hγ δ hδ => (h γ hγ).2 δ ⟨hδ.1, hδ.2.le⟩⟩

end CriticalFK.P131

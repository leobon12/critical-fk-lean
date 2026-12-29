import CriticalFK.P105Excursion
import CriticalFK.P103Law
import InteractingSLE.Spec.Sec7.CounterflowProbDilation

/-! P105: scale invariance of the branch: two samples with the law of the branch, one of which is the other in a new scale. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CriticalFK.P105
open CriticalFK.S05
open InteractingSLE.Sec7.Dilation (dilPath)

variable {c : ℝ≥0}

/-- The branch `g'` is the branch `g` in a new scale (only what the run reads). -/
structure Scal (c : ℝ≥0) (g g' : Geometry) : Prop where
  full : ∀ t, g'.full t = (((√(c : ℝ))⁻¹ : ℝ) : ℂ) * g.full (c * t)
  driver : ∀ t, g'.driver t = (√(c : ℝ))⁻¹ * g.driver (c * t)
  force : ∀ t, g'.force t = (√(c : ℝ))⁻¹ * g.force (c * t)
  exc : ∀ a b, (∃ n, g'.excursion n = some (a, b)) ↔ ∃ n, g.excursion n = some (c * a, c * b)

/-! ### The principal value -/

theorem pv_scale (hc : c ≠ 0) {b b' : BranchSample} (h : ∀ t, signedGap b' t = (√(c : ℝ))⁻¹ * signedGap b (c * t)) (ε : ℝ) (t : ℝ≥0) :
    pvApprox b' ε t = (√(c : ℝ))⁻¹ * pvApprox b (√(c : ℝ) * ε) (c * t) := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  have hs : 0 < √(c : ℝ) := Real.sqrt_pos.2 hc'
  set H : ℝ → ℝ := fun u => if √(c : ℝ) * ε < |signedGap b u.toNNReal| then (signedGap b u.toNNReal)⁻¹ else 0 with hH
  have e : ∀ u : ℝ, (if ε < |signedGap b' u.toNNReal| then (signedGap b' u.toNNReal)⁻¹ else 0) = √(c : ℝ) * H (c * u) := fun u => by
    have h1 : c * u.toNNReal = ((c : ℝ) * u).toNNReal := by
      rw [Real.toNNReal_mul (NNReal.coe_nonneg c), Real.toNNReal_coe]
    simp only [hH]
    rw [h, h1]
    have h2 : ε < |(√(c : ℝ))⁻¹ * signedGap b ((c : ℝ) * u).toNNReal| ↔ √(c : ℝ) * ε < |signedGap b ((c : ℝ) * u).toNNReal| := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hs), lt_inv_mul_iff₀ hs]
    by_cases h3 : √(c : ℝ) * ε < |signedGap b ((c : ℝ) * u).toNNReal|
    · rw [ite_eq_left (h2.2 h3), ite_eq_left h3, mul_inv, inv_inv]
    · rw [ite_eq_right (mt h2.1 h3), ite_eq_right h3, mul_zero]
  unfold pvApprox
  simp_rw [e]
  rw [← intervalIntegral.integral_of_le (NNReal.coe_nonneg t), ← intervalIntegral.integral_of_le (NNReal.coe_nonneg (c * t)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left H hc'.ne', mul_zero, smul_eq_mul, ← mul_assoc, NNReal.coe_mul]
  congr 1
  rw [eq_comm, inv_eq_iff_eq_inv, mul_inv, inv_inv, ← div_eq_inv_mul, eq_div_iff hs.ne', Real.mul_self_sqrt hc'.le]

theorem pvInt_scale (hc : c ≠ 0) {b b' : BranchSample} (h : ∀ t, signedGap b' t = (√(c : ℝ))⁻¹ * signedGap b (c * t))
    (hb : ∀ t, Tendsto (fun ε => pvApprox b ε t) (𝓝[>] 0) (𝓝 (pvIntegral b t))) (t : ℝ≥0) :
    pvIntegral b' t = (√(c : ℝ))⁻¹ * pvIntegral b (c * t) := by
  have hs : 0 < √(c : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))
  have h1 : Tendsto (fun ε : ℝ => √(c : ℝ) * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => √(c : ℝ) * ε) (𝓝 0) (𝓝 (√(c : ℝ) * 0)) := (continuous_const_mul _).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hs hε
  have h2 := ((hb (c * t)).comp h1).const_mul (√(c : ℝ))⁻¹
  unfold pvIntegral
  refine Tendsto.limUnder_eq (h2.congr fun ε => ?_)
  exact (pv_scale hc h ε t).symm

/-! ### The excursions -/

theorem start_congr {w : RadialPath} {s t : ℝ≥0} (h : sameExcursion w s t) : excursionStart w s = excursionStart w t := by
  unfold excursionStart
  congr 1
  ext r
  have key : ∀ s t : ℝ≥0, sameExcursion w s t → r ≤ s ∧ w r = 0 → r ≤ t ∧ w r = 0 := fun s t h h1 => by
    refine ⟨le_of_not_gt fun h2 => ?_, h1.2⟩
    have := h r ⟨(min_le_right _ _).trans h2.le, h1.1.trans (le_max_left _ _)⟩
    exact this.ne' h1.2
  exact ⟨key s t h, key t s (same_symm h)⟩

theorem end_congr {w : RadialPath} {s t : ℝ≥0} (h : sameExcursion w s t) : excursionEnd w s = excursionEnd w t := by
  unfold excursionEnd
  congr 1
  ext r
  have key : ∀ s t : ℝ≥0, sameExcursion w s t → s ≤ r ∧ w r = 0 → t ≤ r ∧ w r = 0 := fun s t h h1 => by
    refine ⟨le_of_not_gt fun h2 => ?_, h1.2⟩
    have := h r ⟨(min_le_left _ _).trans h1.1, h2.le.trans (le_max_right _ _)⟩
    exact this.ne' h1.2
  exact ⟨key s t h, key t s (same_symm h)⟩

theorem interval_iff (b : BranchSample) (x y : ℝ≥0) :
    (∃ n, excursionInterval b n = some (x, y)) ↔ ∃ t, 0 < b.1 t ∧ excursionStart b.1 t = x ∧ excursionEnd b.1 t = y := by
  constructor
  · rintro ⟨n, hn⟩
    unfold excursionInterval at hn
    simp only at hn
    split_ifs at hn with h
    have h1 := Option.some.inj hn
    exact ⟨rationalTime n, h.1, congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  · rintro ⟨t, ht, rfl, rfl⟩
    refine ⟨excursionIndex b.1 t, ?_⟩
    have h1 := label_mem ht
    unfold excursionInterval
    simp only
    rw [ite_eq_left ⟨h1.1, h1.2⟩, start_congr (label_same ht), end_congr (label_same ht)]

theorem coe_mul_sSup (c : ℝ≥0) (S : Set ℝ≥0) : c * sSup S = sSup ((c * ·) '' S) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, NNReal.coe_sSup, NNReal.coe_sSup, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg (NNReal.coe_nonneg c)]
  congr 1
  ext x
  simp [Set.mem_smul_set]

theorem coe_mul_sInf (c : ℝ≥0) (S : Set ℝ≥0) : c * sInf S = sInf ((c * ·) '' S) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, NNReal.coe_sInf, NNReal.coe_sInf, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg (NNReal.coe_nonneg c)]
  congr 1
  ext x
  simp [Set.mem_smul_set]

theorem scale_zero (hc : c ≠ 0) (w : RadialPath) (t : ℝ≥0) : scaleP c⁻¹ w t = 0 ↔ w (c * t) = 0 := by
  rw [scale_at, mul_eq_zero, inv_eq_zero]
  simp [hc]

theorem start_scale (hc : c ≠ 0) (w : RadialPath) (t : ℝ≥0) : c * excursionStart (scaleP c⁻¹ w) t = excursionStart w (c * t) := by
  have hc' : 0 < c := pos_iff_ne_zero.2 hc
  unfold excursionStart
  rw [coe_mul_sSup]
  congr 1
  ext r
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    exact ⟨mul_le_mul_right h1 c, (scale_zero hc w s).1 h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨c⁻¹ * r, ⟨(inv_mul_le_iff₀ hc').2 h1, (scale_zero hc w _).2 ?_⟩, mul_inv_cancel_left₀ hc r⟩
    rwa [mul_inv_cancel_left₀ hc]

theorem end_scale (hc : c ≠ 0) (w : RadialPath) (t : ℝ≥0) : c * excursionEnd (scaleP c⁻¹ w) t = excursionEnd w (c * t) := by
  have hc' : 0 < c := pos_iff_ne_zero.2 hc
  unfold excursionEnd
  rw [coe_mul_sInf]
  congr 1
  ext r
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    exact ⟨mul_le_mul_right h1 c, (scale_zero hc w s).1 h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨c⁻¹ * r, ⟨(le_inv_mul_iff₀ hc').2 h1, (scale_zero hc w _).2 ?_⟩, mul_inv_cancel_left₀ hc r⟩
    rwa [mul_inv_cancel_left₀ hc]

/-- An excursion is known from its end. -/
theorem interval_unique (b : BranchSample) {x x' y : ℝ≥0} (hy : 0 < y) (h : ∃ n, excursionInterval b n = some (x, y))
    (h' : ∃ n, excursionInterval b n = some (x', y)) : x = x' := by
  obtain ⟨t, ht, rfl, h1⟩ := (interval_iff b _ _).1 h
  obtain ⟨t', ht', rfl, h2⟩ := (interval_iff b _ _).1 h'
  have key : ∀ t, 0 < b.1 t → excursionEnd b.1 t = y → t < y ∧ ∀ u, t ≤ u → u < y → 0 < b.1 u ∨ b.1 u < 0 := fun t ht h => by
    have hne : {s | t ≤ s ∧ b.1 s = 0}.Nonempty := by
      by_contra h3
      unfold excursionEnd at h
      rw [not_nonempty_iff_eq_empty.1 h3, NNReal.sInf_empty] at h
      exact hy.ne h
    have hcl : IsClosed {s | t ≤ s ∧ b.1 s = 0} := isClosed_Ici.inter (isClosed_eq b.1.continuous continuous_const)
    have h4 : y ∈ {s | t ≤ s ∧ b.1 s = 0} := h ▸ hcl.csInf_mem hne (OrderBot.bddBelow _)
    refine ⟨lt_of_le_of_ne h4.1 fun h5 => ?_, fun u hu huy => ?_⟩
    · rw [h5, h4.2] at ht; exact lt_irrefl _ ht
    · refine (lt_or_gt_of_ne fun h5 => ?_).symm
      have : y ≤ u := h ▸ csInf_le (OrderBot.bddBelow _) ⟨hu, h5⟩
      exact not_lt.2 this huy
  obtain ⟨a1, a2⟩ := key t ht h1
  obtain ⟨b1, b2⟩ := key t' ht' h2
  have pos : ∀ t t' : ℝ≥0, 0 < b.1 t → t ≤ t' → t' < y → (∀ u, t ≤ u → u < y → 0 < b.1 u ∨ b.1 u < 0) → sameExcursion b.1 t t' := by
    intro t t' ht hle hlt h u hu
    rw [min_eq_left hle, max_eq_right hle] at hu
    by_contra h0
    have hcv : IsPreconnected (Icc t u) := isPreconnected_Icc
    obtain ⟨v, hv, hv0⟩ := hcv.intermediate_value ⟨hu.1, le_rfl⟩ ⟨le_rfl, hu.1⟩ b.1.continuous.continuousOn ⟨not_lt.1 h0, ht.le⟩
    rcases h v hv.1 ((hv.2.trans hu.2).trans_lt hlt) with h3 | h3 <;> rw [hv0] at h3 <;> exact lt_irrefl _ h3
  rcases le_total t t' with h3 | h3
  · exact start_congr (pos t t' ht h3 b1 a2)
  · exact (start_congr (pos t' t ht' h3 a1 b2)).symm

/-! ### The branch -/

/-- What `U4_4_exploration` says about the sample of the branch. -/
def Samples (κ : ℝ) : Prop :=
  IsSquaredBessel (3 - 8 / κ) (squaredBessel (3 - 8 / κ)) ∧ AEMeasurable (branchGeometry κ) (branchSampleLaw κ) ∧
  ∀ᵐ b ∂branchSampleLaw κ, (∀ t, Tendsto (fun ε => pvApprox b ε t) (𝓝[>] 0) (𝓝 (pvIntegral b t))) ∧
    Continuous (fullTrace κ b) ∧ InteractingSLE.IsGeneratingTrace (branchDriver κ b) ⊤ (fullTrace κ b)

theorem samples_of (h : U4_4_exploration) {γ : ℝ} (hγ : Subcritical γ) : Samples (kappa γ) := by
  obtain ⟨h1, -, h3, h4, -⟩ := h.2.2 γ hγ
  exact ⟨h1, h3, h4.mono fun b hb => ⟨hb.1, hb.2.1, hb.2.2.2.1⟩⟩

theorem scal_sample (hc : c ≠ 0) {κ : ℝ} {q : RadialPath × (ℕ → Bool) × (ℕ → Bool)} (h0 : q.1 0 = 0) (hq : ∀ t, 0 ≤ q.1 t)
    (hpv : ∀ t, Tendsto (fun ε => pvApprox (q.1, q.2.1) ε t) (𝓝[>] 0) (𝓝 (pvIntegral (q.1, q.2.1) t)))
    (hf : InteractingSLE.IsGeneratingTrace (branchDriver κ (q.1, q.2.1)) ⊤ (fullTrace κ (q.1, q.2.1))) :
    Scal c (branchGeometry κ (q.1, q.2.1)) (branchGeometry κ (newS c q)) := by
  have hg := gap_scale hc hq
  have hforce : ∀ t, branchForce κ (newS c q) t = (√(c : ℝ))⁻¹ * branchForce κ (q.1, q.2.1) (c * t) := fun t => by
    unfold branchForce
    rw [pvInt_scale hc hg hpv]
    ring
  have hdrv : branchDriver κ (newS c q) = dilPath c (branchDriver κ (q.1, q.2.1)) := by
    funext t
    show _ = (√(c : ℝ))⁻¹ * branchDriver κ (q.1, q.2.1) (c * t)
    unfold branchDriver
    rw [hforce, hg]
    ring
  have ht := hf.dilate hc
  rw [ENNReal.top_div_coe, ← hdrv] at ht
  refine ⟨fun t => ?_, fun t => congrFun hdrv t, hforce, fun a b => ?_⟩
  · have hex : ∃ η : ℝ≥0 → ℂ, Continuous η ∧ InteractingSLE.IsGeneratingTrace (branchDriver κ (newS c q)) ⊤ η :=
      ⟨_, continuousOn_univ.1 (ht.2.1.mono fun _ _ => (le_top : _ ≤ (⊤ : ℝ≥0∞))), ht⟩
    have e : fullTrace κ (newS c q) = hex.choose := dite_eq_left hex
    have hw : Continuous (branchDriver κ (newS c q)) := P103.driver_continuous ht
    have hw0 : branchDriver κ (newS c q) 0 = 0 := by
      rw [hdrv]
      show (√(c : ℝ))⁻¹ * branchDriver κ (q.1, q.2.1) (c * 0) = 0
      rw [mul_zero, P103.driver_zero κ (b := (q.1, q.2.1)) h0, mul_zero]
    show fullTrace κ (newS c q) t = _
    rw [e]
    exact InteractingSLE.IsGeneratingTrace.eq_of_le hex.choose_spec.2 ht hw.continuousOn hw0 le_top
  · show (∃ n, excursionInterval (newS c q) n = some (a, b)) ↔ ∃ n, excursionInterval (q.1, q.2.1) n = some (c * a, c * b)
    rw [interval_iff, interval_iff]
    constructor
    · rintro ⟨t, h1, rfl, rfl⟩
      exact ⟨c * t, (scale_pos hc q.1 t).1 h1, (start_scale hc q.1 t).symm, (end_scale hc q.1 t).symm⟩
    · rintro ⟨t, h1, h2, h3⟩
      refine ⟨c⁻¹ * t, (scale_pos hc q.1 _).2 (by rwa [mul_inv_cancel_left₀ hc]), ?_, ?_⟩
      · refine mul_left_cancel₀ hc ?_
        show c * excursionStart (scaleP c⁻¹ q.1) _ = _
        rw [start_scale hc, mul_inv_cancel_left₀ hc]; exact h2
      · refine mul_left_cancel₀ hc ?_
        show c * excursionEnd (scaleP c⁻¹ q.1) _ = _
        rw [end_scale hc, mul_inv_cancel_left₀ hc]; exact h3

/-- The law of the two samples. -/
def pairLaw (κ : ℝ) : Measure (RadialPath × (ℕ → Bool) × (ℕ → Bool)) := (squaredBessel (3 - 8 / κ)).prod (fairSigns.prod fairSigns)

/-- **Scale invariance of the branch.** -/
theorem scal_ae (hc : c ≠ 0) {κ : ℝ} (h : Samples κ) :
    ∀ᵐ q ∂pairLaw κ, Scal c (branchGeometry κ (q.1, q.2.1)) (branchGeometry κ (newS c q)) := by
  have := h.1.1
  have h1 := (oldS_law h.1).quasiMeasurePreserving.ae h.2.2
  have h2 : ∀ᵐ q ∂pairLaw κ, q.1 0 = 0 ∧ ∀ t, 0 ≤ q.1 t := Measure.quasiMeasurePreserving_fst.ae h.1.2.1
  filter_upwards [h1, h2] with q a1 a2
  exact scal_sample hc a2.1 a2.2 a1.1 a1.2.2

end CriticalFK.P105

import CriticalFK.P100Signs
import CriticalFK.P106Target
import CriticalFK.P112Pinch
import InteractingSLE.Spec.Sec7.CounterflowProbDilation
import QuantumZipper.Proofs.Zipper.B3dDet

/-! The branch geometry of the scaled sample is the scaled geometry. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05

variable {c : ℝ≥0} {κ : ℝ}

/-! ## Excursions -/

theorem start_congr {w : RadialPath} {s t : ℝ≥0} (h : sameExcursion w s t) :
    excursionStart w s = excursionStart w t := by
  unfold excursionStart
  congr 1
  ext u
  refine and_congr_left fun hu => ⟨fun k => ?_, fun k => ?_⟩ <;> by_contra hn
  · exact (h u ⟨(min_le_right _ _).trans (not_le.1 hn).le, k.trans (le_max_left _ _)⟩).ne' hu
  · exact (h u ⟨(min_le_left _ _).trans (not_le.1 hn).le, k.trans (le_max_right _ _)⟩).ne' hu

theorem end_congr {w : RadialPath} {s t : ℝ≥0} (h : sameExcursion w s t) :
    excursionEnd w s = excursionEnd w t := by
  unfold excursionEnd
  congr 1
  ext u
  refine and_congr_left fun hu => ⟨fun k => ?_, fun k => ?_⟩ <;> by_contra hn
  · exact (h u ⟨(min_le_left _ _).trans k, (not_le.1 hn).le.trans (le_max_right _ _)⟩).ne' hu
  · exact (h u ⟨(min_le_right _ _).trans k, (not_le.1 hn).le.trans (le_max_left _ _)⟩).ne' hu

/-- The excursions are those of all positive times. -/
theorem exc_iff {b : BranchSample} {p : ℝ≥0 × ℝ≥0} : (∃ n, excursionInterval b n = some p) ↔
    ∃ t, 0 < b.1 t ∧ p = (excursionStart b.1 t, excursionEnd b.1 t) := by
  constructor
  · rintro ⟨n, hn⟩
    unfold excursionInterval at hn
    dsimp only at hn
    split_ifs at hn with h
    exact ⟨_, h.1, (Option.some.inj hn).symm⟩
  · rintro ⟨t, ht, rfl⟩
    have hi := index_spec ht
    have hm := index_mem ht
    refine ⟨excursionIndex b.1 t, ?_⟩
    unfold excursionInterval
    dsimp only
    rw [ite_eq_left ⟨hm.1, hm.2⟩, start_congr hi, end_congr hi]

theorem start_scale (hc : 0 < c) (w : RadialPath) (t : ℝ≥0) :
    c * excursionStart (scaleP c w) t = excursionStart w (c * t) := by
  unfold excursionStart
  have e : {s | s ≤ c * t ∧ w s = 0} = (OrderIso.mulLeft₀ c hc) '' {s | s ≤ t ∧ scaleP c w s = 0} := by
    ext u
    simp only [mem_ofPred_eq, mem_image, OrderIso.mulLeft₀_apply, scaleP_apply]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨c⁻¹ * u, ⟨?_, ?_⟩, mul_inv_cancel_left₀ hc.ne' u⟩
      · rw [inv_mul_le_iff₀ hc]; exact h1
      · rw [mul_inv_cancel_left₀ hc.ne', h2, zero_div]
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      refine ⟨mul_le_mul_right h1 c, ?_⟩
      rcases div_eq_zero_iff.1 h2 with h | h
      · exact h
      · exact absurd h (by exact_mod_cast hc.ne')
  rw [e]
  rcases ({s | s ≤ t ∧ scaleP c w s = 0}).eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · exact (OrderIso.mulLeft₀ c hc).map_csSup' h ⟨t, fun _ hu => hu.1⟩

theorem end_scale (hc : 0 < c) (w : RadialPath) (t : ℝ≥0) :
    c * excursionEnd (scaleP c w) t = excursionEnd w (c * t) := by
  unfold excursionEnd
  have e : {s | c * t ≤ s ∧ w s = 0} = (OrderIso.mulLeft₀ c hc) '' {s | t ≤ s ∧ scaleP c w s = 0} := by
    ext u
    simp only [mem_ofPred_eq, mem_image, OrderIso.mulLeft₀_apply, scaleP_apply]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨c⁻¹ * u, ⟨?_, ?_⟩, mul_inv_cancel_left₀ hc.ne' u⟩
      · rw [le_inv_mul_iff₀ hc]; exact h1
      · rw [mul_inv_cancel_left₀ hc.ne', h2, zero_div]
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      refine ⟨mul_le_mul_right h1 c, ?_⟩
      rcases div_eq_zero_iff.1 h2 with h | h
      · exact h
      · exact absurd h (by exact_mod_cast hc.ne')
  rw [e]
  rcases ({s | t ≤ s ∧ scaleP c w s = 0}).eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · exact (OrderIso.mulLeft₀ c hc).map_csInf' h (OrderBot.bddBelow _)

theorem exc_scale (hc : 0 < c) (b : BranchSample) (s e : ℝ≥0) :
    (∃ n, excursionInterval (scaleB c b) n = some (s, e)) ↔ ∃ n, excursionInterval b n = some (c * s, c * e) := by
  rw [exc_iff, exc_iff]
  constructor
  · rintro ⟨t, ht, k⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 k
    exact ⟨c * t, (scale_pos hc _ _).1 ht, Prod.ext (start_scale hc _ _) (end_scale hc _ _)⟩
  · rintro ⟨t, ht, k⟩
    obtain ⟨k1, k2⟩ := Prod.ext_iff.1 k
    have et : c * (c⁻¹ * t) = t := mul_inv_cancel_left₀ hc.ne' t
    refine ⟨c⁻¹ * t, (scale_pos hc _ _).2 (by rwa [et]), Prod.ext ?_ ?_⟩
    · refine mul_left_cancel₀ hc.ne' (k1.trans ?_)
      show _ = c * excursionStart (scaleP c b.1) (c⁻¹ * t)
      rw [start_scale hc, et]
    · refine mul_left_cancel₀ hc.ne' (k2.trans ?_)
      show _ = c * excursionEnd (scaleP c b.1) (c⁻¹ * t)
      rw [end_scale hc, et]

/-! ## Driver and force -/

/-- the principal values converge at all times, the path starts at zero, there is a generating trace -/
def Conv (κ : ℝ) (b : BranchSample) : Prop :=
  b.1 0 = 0 ∧ (∀ t, Tendsto (fun ε => pvApprox b ε t) (𝓝[>] 0) (𝓝 (pvIntegral b t))) ∧
    ∃ η : ℝ≥0 → ℂ, Continuous η ∧ InteractingSLE.IsGeneratingTrace (branchDriver κ b) ⊤ η

theorem sqrt_pos' (hc : 0 < c) : 0 < Real.sqrt c := Real.sqrt_pos.2 (by exact_mod_cast hc)
theorem sqrt_sq' (c : ℝ≥0) : Real.sqrt c ^ 2 = c := Real.sq_sqrt c.2

theorem pvApprox_scale (hc : 0 < c) {b : BranchSample} (h0 : b.1 0 = 0) (ε : ℝ) (t : ℝ≥0) :
    pvApprox (scaleB c b) ε t = pvApprox b (Real.sqrt c * ε) (c * t) / Real.sqrt c := by
  have ha := sqrt_pos' hc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  unfold pvApprox
  have q1 := intervalIntegral.integral_of_le (μ := volume) (f := fun u : ℝ => if ε < |signedGap (scaleB c b) u.toNNReal| then
      (signedGap (scaleB c b) u.toNNReal)⁻¹ else 0) (NNReal.coe_nonneg t)
  have q2 := intervalIntegral.integral_of_le (μ := volume) (f := fun u : ℝ => if Real.sqrt c * ε < |signedGap b u.toNNReal| then
      (signedGap b u.toNNReal)⁻¹ else 0) (NNReal.coe_nonneg (c * t))
  refine q1.symm.trans (Eq.trans ?_ (congrArg (· / Real.sqrt c) q2))
  set G : ℝ → ℝ := fun v => if Real.sqrt c * ε < |signedGap b v.toNNReal| then (signedGap b v.toNNReal)⁻¹ else 0 with hG
  have e : ∀ u ∈ uIcc (0 : ℝ) t, (if ε < |signedGap (scaleB c b) u.toNNReal| then
      (signedGap (scaleB c b) u.toNNReal)⁻¹ else 0) = Real.sqrt c * G (c * u) := by
    intro u hu
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hu
    have h1 : ((c : ℝ) * u).toNNReal = c * u.toNNReal := by
      rw [Real.toNNReal_mul (NNReal.coe_nonneg c), Real.toNNReal_coe]
    simp only [hG, h1]
    rw [signedGap_scale hc h0, abs_div, abs_of_pos ha]
    have h2 : ε < |signedGap b (c * u.toNNReal)| / Real.sqrt c ↔ Real.sqrt c * ε < |signedGap b (c * u.toNNReal)| := by
      rw [lt_div_iff₀ ha, mul_comm]
    by_cases h : Real.sqrt c * ε < |signedGap b (c * u.toNNReal)|
    · simp only [h2, h, if_true]; rw [inv_div, div_eq_mul_inv]
    · simp only [h2, h, if_false, mul_zero]
  refine (intervalIntegral.integral_congr e).trans ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left G hc'.ne', mul_zero, smul_eq_mul, NNReal.coe_mul]
  have : (c : ℝ) = Real.sqrt c * Real.sqrt c := (Real.mul_self_sqrt c.2).symm
  have h3 : Real.sqrt c * (c : ℝ)⁻¹ = (Real.sqrt c)⁻¹ := by
    rw [eq_comm, inv_eq_iff_eq_inv]
    rw [mul_inv, inv_inv, inv_mul_eq_div, eq_div_iff ha.ne']; exact this.symm
  rw [← mul_assoc, h3, inv_mul_eq_div]

theorem pvIntegral_scale (hc : 0 < c) {b : BranchSample} (h : Conv κ b) (t : ℝ≥0) :
    pvIntegral (scaleB c b) t = pvIntegral b (c * t) / Real.sqrt c ∧
      Tendsto (fun ε => pvApprox (scaleB c b) ε t) (𝓝[>] 0) (𝓝 (pvIntegral b (c * t) / Real.sqrt c)) := by
  have k : Tendsto (fun ε => pvApprox (scaleB c b) ε t) (𝓝[>] 0) (𝓝 (pvIntegral b (c * t) / Real.sqrt c)) := by
    simp only [pvApprox_scale hc h.1]
    exact ((h.2.1 (c * t)).comp (QuantumZipper.RS.tendsto_mul_nhdsGT (sqrt_pos' hc))).div_const _
  exact ⟨k.limUnder_eq, k⟩

theorem force_scale (hc : 0 < c) {b : BranchSample} (h : Conv κ b) (t : ℝ≥0) :
    branchForce κ (scaleB c b) t = branchForce κ b (c * t) / Real.sqrt c := by
  unfold branchForce; rw [(pvIntegral_scale hc h t).1]; ring

theorem driver_scale (hc : 0 < c) {b : BranchSample} (h : Conv κ b) (t : ℝ≥0) :
    branchDriver κ (scaleB c b) t = branchDriver κ b (c * t) / Real.sqrt c := by
  unfold branchDriver; rw [force_scale hc h, signedGap_scale hc h.1]; ring

/-! ## The geometry -/

/-- `g'` is `g` scaled by `1 / √c` in space. -/
structure Scaled (c : ℝ≥0) (g g' : Geometry) : Prop where
  pos : 0 < c
  full : ∀ s, g'.full s = g.full (c * s) / (Real.sqrt c : ℂ)
  driver : ∀ s, g'.driver s = g.driver (c * s) / Real.sqrt c
  force : ∀ s, g'.force s = g.force (c * s) / Real.sqrt c
  exc : ∀ s e, (∃ n, g'.excursion n = some (s, e)) ↔ ∃ n, g.excursion n = some (c * s, c * e)

theorem gen_of (h : Conv κ b) : P106.Gen (branchGeometry κ b) := by
  have h3 := h.2.2
  have e : fullTrace κ b = h3.choose := dite_eq_left h3
  obtain ⟨h1, h2⟩ := h3.choose_spec
  rw [← e] at h1 h2
  have hd := P103.driver_continuous h2
  exact ⟨⟨h1, InteractingSLE.Theorem14.GW2aPiece.trace_mem_Hbar h2 hd (P103.driver_zero κ h.1)⟩, h2.1, hd,
    P103.driver_zero κ h.1, h2⟩

theorem scaled_gen (hc : 0 < c) {b : BranchSample} (h : Conv κ b) :
    InteractingSLE.IsGeneratingTrace (branchDriver κ (scaleB c b)) ⊤
      fun s => fullTrace κ b (c * s) / (Real.sqrt c : ℂ) := by
  have hd := (gen_of h).gen.dilate hc.ne'
  have e1 : InteractingSLE.Sec7.Dilation.dilPath c (branchGeometry κ b).driver = branchDriver κ (scaleB c b) :=
    funext fun t => ((driver_scale hc h t).trans (div_eq_inv_mul _ _)).symm
  have e2 : (⊤ : ℝ≥0∞) / (c : ℝ≥0∞) = ⊤ := ENNReal.top_div_of_ne_top ENNReal.coe_ne_top
  have e3 : (fun t => (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * (branchGeometry κ b).full (c * t)) =
      fun s => fullTrace κ b (c * s) / (Real.sqrt c : ℂ) := funext fun t => by
    rw [Complex.ofReal_inv, ← div_eq_inv_mul]; rfl
  rw [e1, e2, e3] at hd
  exact hd

theorem conv_scale (hc : 0 < c) {b : BranchSample} (h : Conv κ b) : Conv κ (scaleB c b) := by
  refine ⟨?_, fun t => ?_, _, ?_, scaled_gen hc h⟩
  · show scaleP c b.1 0 = 0
    rw [scaleP_apply, mul_zero, h.1, zero_div]
  · have := pvIntegral_scale hc h t
    rw [this.1]; exact this.2
  · exact ((gen_of h).tame.1.comp (continuous_const.mul continuous_id)).div_const _

/-- **The scaled geometry.** -/
theorem geo_scale (hc : 0 < c) {b : BranchSample} (h : Conv κ b) :
    Scaled c (branchGeometry κ b) (branchGeometry κ (scaleB c b)) := by
  refine ⟨hc, fun s => ?_, driver_scale hc h, force_scale hc h, exc_scale hc b⟩
  have h' := conv_scale hc h
  have g' := gen_of h'
  have e1 := g'.gen.trace_eq (w := branchDriver κ (scaleB c b)) g'.cont.continuousOn g'.zero (t := s) ENNReal.coe_lt_top
  have e2 := (scaled_gen hc h).trace_eq g'.cont.continuousOn g'.zero (t := s) ENNReal.coe_lt_top
  exact e1.symm.trans e2

theorem ae_conv (h : U4_4_exploration) {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ b ∂branchSampleLaw (kappa γ), Conv (kappa γ) b := by
  have h1 := ((h.2.2 γ hγ).2.2.2.1)
  have h0 : ∀ᵐ b ∂branchSampleLaw (kappa γ), b.1 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae (P112.bessel_zero _)
  filter_upwards [h0, h1] with b a k
  exact ⟨a, k.1, _, k.2.1, k.2.2.2.1⟩

end CriticalFK.P100
#print axioms CriticalFK.P100.geo_scale
#print axioms CriticalFK.P100.ae_conv

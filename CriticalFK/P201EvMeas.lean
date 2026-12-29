import CriticalFK.P201Touch
import CriticalFK.P201Sub
import CriticalFK.P201Pockets

/-! P201: measurability of the touching events; affine maps and the exchange `z ↦ -1/z`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N5_3Fin (shore shore_cases)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 S10

attribute [local instance] Lib.CurveBorel.sphMetric Lib.CurveBorel.sph_secondCountable
  Lib.PathMeasurable.sph_borel

/-- A chart touches a closed set if the images of a dense sequence come near to it. -/
theorem touch_iff {s : ℕ → ℂ} (hs : Dq s) {f : SphereMap} (hf : Gd f) {K : Set Sph} (hK : IsClosed K)
    (hne : K.Nonempty) : (f '' closure half ∩ K).Nonempty ↔
      ∀ k : ℕ, ∃ j, infDist (f (IGBlueprint.pt (s j))) K < 1 / ((k : ℝ) + 1) := by
  constructor
  · rintro ⟨p, hp, hpK⟩ k
    rw [← closure_V hf] at hp
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hp _ hε
    obtain ⟨j, hj1, hj2⟩ := hs.dense (H ∩ localCoord f ⁻¹' (IGBlueprint.pt ⁻¹' ball p (1 / ((k : ℝ) + 1))))
      (hf.diff.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
        (isOpen_ball.preimage OnePoint.continuous_coe)) inter_subset_left
      ⟨z, hz, by rw [mem_preimage, mem_preimage, mem_ball, dist_comm]; exact hd⟩
    exact ⟨j, by rw [(hf.coe hj1).2]; exact (infDist_le_dist_of_mem hpK).trans_lt hj2⟩
  · intro h
    have hc : IsCompact (f '' closure half) := isClosed_closure.isCompact.image_of_continuousOn hf.cont
    have hmem : ∀ j, f (IGBlueprint.pt (s j)) ∈ f '' closure half := fun j =>
      mem_image_of_mem _ (subset_closure ⟨_, hs.mem j, rfl⟩)
    obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn ⟨_, hmem 0⟩ (continuous_infDist_pt K).continuousOn
    refine ⟨p, hp, ?_⟩
    rw [hK.mem_iff_infDist_zero hne]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) infDist_nonneg
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨j, h2⟩ := h k
    have h3 : infDist p K ≤ infDist (f (IGBlueprint.pt (s j))) K := hmin (hmem j)
    linarith

theorem I_mem_H : Complex.I ∈ H := show (0 : ℝ) < Complex.I.im by simp

variable {T : Tr} {B : ℝ}

theorem meas_touch (h : T.Ok B) (ν : Nd) {K : Set Sph} (hK : IsClosed K) (hne : K.Nonempty) :
    MeasurableSet {ω : Om | (T.ch ν ω '' closure half ∩ K).Nonempty} := by
  obtain ⟨s, hs, -⟩ := exists_dq I_mem_H
  simp only [touch_iff hs (h.gd ν _) hK hne, ofPred_forall, ofPred_exists]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun j =>
    measurableSet_lt ((continuous_infDist_pt K).measurable.comp (h.mch ν _ (hs.mem j))) measurable_const

/-- The event is measurable in the curves and the point together. -/
theorem meas_Ev (h : T.Ok B) (N : Set Nd) (v : ℝ) {K : Set Sph} (hK : IsClosed K) (hne : K.Nonempty) :
    MeasurableSet {q : Om × ℂ | Ev (T.rg N q.1) (T.vf N q.1) q.2 v K} := by
  have e : {q : Om × ℂ | Ev (T.rg N q.1) (T.vf N q.1) q.2 v K} = ⋃ ν : Nd,
      (({_q | (Tr.tl N ν ∧ ν ∉ N) ∧ (T.vl ν).1 = v} ∩ (Prod.fst ⁻¹' T.ex ν)) ∩
        {q : Om × ℂ | q.2 ∈ localCoord (T.ch ν q.1) '' H}) ∩
        Prod.fst ⁻¹' {ω : Om | (T.ch ν ω '' closure half ∩ K).Nonempty} := by
    ext q
    simp only [mem_ofPred_eq, Ev_iff h, mem_iUnion, mem_inter_iff, mem_preimage, Tr.bd, V]
    refine exists_congr fun ν => ?_
    tauto
  rw [e]
  exact MeasurableSet.iUnion fun ν => (((MeasurableSet.const _).inter (measurable_fst (h.mex ν))).inter
    (meas_image (h.gd ν) (h.mch ν) QuantumZipper.isOpen_H.measurableSet subset_rfl)).inter
      (measurable_fst (meas_touch h ν hK hne))

/-- The preimage of a point under the chart of a node, as a measurable function of the curves. -/
def iw (T : Tr) (ν : Nd) (w : ℂ) (ω : Om) : ℂ :=
  ((V (T.ch ν ω)).indicator (fun z => (iv (T.ch ν ω) z).re) w : ℝ) +
    ((V (T.ch ν ω)).indicator (fun z => (iv (T.ch ν ω) z).im) w : ℝ) * Complex.I

theorem iw_eq {ν : Nd} {w : ℂ} {ω : Om} (hw : w ∈ V (T.ch ν ω)) : iw T ν w ω = iv (T.ch ν ω) w := by
  unfold iw
  rw [indicator_of_mem hw, indicator_of_mem hw]; exact Complex.re_add_im _

theorem meas_iw (h : T.Ok B) (ν : Nd) (w : ℂ) : Measurable (iw T ν w) := by
  have h1 := (meas_mean (h.gd ν) (h.mch ν) Complex.measurable_re).comp
    (measurable_id.prodMk (measurable_const (a := w)))
  have h2 := (meas_mean (h.gd ν) (h.mch ν) Complex.measurable_im).comp
    (measurable_id.prodMk (measurable_const (a := w)))
  exact (Complex.measurable_ofReal.comp h1).add ((Complex.measurable_ofReal.comp h2).mul_const _)

theorem Ev.mono {D : Set ℂ} {m : ℂ → ℝ} {w : ℂ} {v : ℝ} {K K' : Set Sph} (hK : K ⊆ K')
    (h : Ev D m w v K) : Ev D m w v K' := ⟨h.1, h.2.1, h.2.2.mono (inter_subset_inter_right _ hK)⟩

/-- Affine maps. -/
def aff (α β : ℝ) (hα : 0 < α) : ℂ ≃ₜ ℂ where
  toFun z := (α : ℂ) * z + β
  invFun z := (α : ℂ)⁻¹ * (z - β)
  left_inv z := by
    have : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    field_simp; ring
  right_inv z := by
    have : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
    field_simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem aff_im (α β : ℝ) (hα : 0 < α) (z : ℂ) : (aff α β hα z).im = α * z.im := by
  show ((α : ℂ) * z + β).im = _
  simp

theorem mb_aff (α β : ℝ) (hα : 0 < α) : Mb (aff α β hα).onePointCongr (aff α β hα) := by
  refine ⟨⟨?_, ?_, (aff α β hα).injective.injOn, ?_⟩, fun z _ => rfl⟩
  · show DifferentiableOn ℂ (fun z : ℂ => (α : ℂ) * z + β) _
    fun_prop
  · intro z hz
    show 0 < (aff α β hα z).im
    rw [aff_im]; exact mul_pos hα hz
  · intro z hz
    refine ⟨(aff α β hα).symm z, ?_, (aff α β hα).apply_symm_apply z⟩
    have h1 := aff_im α β hα ((aff α β hα).symm z)
    rw [(aff α β hα).apply_symm_apply] at h1
    have h2 : 0 < z.im := hz
    show 0 < ((aff α β hα).symm z).im
    rw [h1] at h2; exact (pos_iff_pos_of_mul_pos h2).1 hα

/-- A point with a smaller argument is moved to a point with a larger one such that the left ray is
mapped into itself. -/
theorem exists_aff {w w' : ℂ} (hw : w ∈ H) (hw' : w' ∈ H) (h : w'.arg ≤ w.arg) :
    ∃ α β, ∃ hα : 0 < α, aff α β hα w' = w ∧
      (aff α β hα).onePointCongr '' shore .left ⊆ shore .left := by
  have h1 : 0 < w.im := hw
  have h2 : 0 < w'.im := hw'
  have hn1 : 0 < ‖w‖ := norm_pos_iff.2 fun e => by rw [e] at h1; simp at h1
  have hn2 : 0 < ‖w'‖ := norm_pos_iff.2 fun e => by rw [e] at h2; simp at h2
  have hα : 0 < w.im / w'.im := div_pos h1 h2
  have hβ : w.re - w.im / w'.im * w'.re ≤ 0 := by
    have m1 := arg_mem hw
    have m2 := arg_mem hw'
    have hs : 0 ≤ Real.sin (w.arg - w'.arg) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [m1.2, m2.1])
    rw [Real.sin_sub, Complex.sin_arg, Complex.sin_arg, Complex.cos_arg (norm_pos_iff.1 hn1),
      Complex.cos_arg (norm_pos_iff.1 hn2)] at hs
    have h3 : 0 ≤ w.im * w'.re - w.re * w'.im := by
      have : w.im / ‖w‖ * (w'.re / ‖w'‖) - w.re / ‖w‖ * (w'.im / ‖w'‖) =
          (w.im * w'.re - w.re * w'.im) / (‖w‖ * ‖w'‖) := by field_simp
      rw [this] at hs
      by_contra hneg
      exact absurd (div_neg_of_neg_of_pos (not_le.1 hneg) (mul_pos hn1 hn2)) (not_lt.2 hs)
    have h4 : w.re - w.im / w'.im * w'.re = -(w.im * w'.re - w.re * w'.im) / w'.im := by field_simp; ring
    rw [h4]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le
  refine ⟨w.im / w'.im, w.re - w.im / w'.im * w'.re, hα, ?_, ?_⟩
  · show ((w.im / w'.im : ℝ) : ℂ) * w' + ((w.re - w.im / w'.im * w'.re : ℝ) : ℂ) = w
    apply Complex.ext
    · simp
    · simp only [Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
      field_simp
  · rintro _ ⟨p, hp, rfl⟩
    rcases shore_cases hp with rfl | ⟨x, hx, rfl⟩
    · exact Lib.N14_1.pole_mem_closure_ray _
    · have e : (aff (w.im / w'.im) (w.re - w.im / w'.im * w'.re) hα).onePointCongr (realPt x) =
          realPt (w.im / w'.im * x + (w.re - w.im / w'.im * w'.re)) := by
        show IGBlueprint.pt (((w.im / w'.im : ℝ) : ℂ) * (x : ℂ) + ((w.re - w.im / w'.im * w'.re : ℝ) : ℂ)) = _
        rw [realPt]; push_cast; rfl
      rw [e]
      refine MoT.S12G.ray_shore ?_
      simp only [Side.sign] at hx ⊢
      nlinarith [mul_nonneg hα.le (show 0 ≤ -x by linarith)]

/-- The exchange as a homeomorphism. -/
def exH : Sph ≃ₜ Sph where
  toFun := exchange
  invFun := exchange
  left_inv := Lib.N3_2.exchange_exchange
  right_inv := Lib.N3_2.exchange_exchange
  continuous_toFun := Lib.N17_2Rev.continuous_exchange
  continuous_invFun := Lib.N17_2Rev.continuous_exchange

theorem mb_ex : Mb exH fun z => -z⁻¹ := by
  have hm : MapsTo (fun z : ℂ => -z⁻¹) H H := fun z hz => by
    have h1 : 0 < z.im := hz
    have h2 : z ≠ 0 := fun e => by rw [e] at h1; simp at h1
    show 0 < (-z⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos h1 (Complex.normSq_pos.2 h2)
  have hne : ∀ z ∈ H, z ≠ 0 := fun z (hz : 0 < z.im) e => by rw [e] at hz; simp at hz
  refine ⟨⟨fun z hz => ((differentiableAt_inv (hne z hz)).neg).differentiableWithinAt, hm,
    fun x _ y _ e => inv_injective (neg_injective e), fun z hz => ⟨-z⁻¹, hm hz, by simp⟩⟩, fun z hz => ?_⟩
  exact Lib.N6_3.exchange_pt (hne z hz)

theorem exH_shore : exH '' shore .left = shore .right := by
  have h : ∀ s : Side, exH '' s.physicalRay ⊆ s.opp.physicalRay := by
    rintro s _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx' : 0 < s.sign * x := hx
    have h0 : x ≠ 0 := by rintro rfl; simp at hx'
    refine ⟨-x⁻¹, ?_, ?_⟩
    · show 0 < s.opp.sign * -x⁻¹
      have e : s.opp.sign * -x⁻¹ = (s.sign * x) * (x⁻¹ * x⁻¹) := by
        cases s <;> simp only [Side.sign, Side.opp] <;> field_simp
      rw [e]; exact mul_pos hx' (mul_self_pos.2 (inv_ne_zero h0))
    · show _ = exchange (IGBlueprint.pt (x : ℂ))
      rw [Lib.N6_3.exchange_pt (Complex.ofReal_ne_zero.2 h0)]
      simp [realPt]
  have h1 : exH '' Side.left.physicalRay = Side.right.physicalRay := by
    refine Subset.antisymm (h .left) fun y hy => ⟨exH y, h .right (mem_image_of_mem _ hy), ?_⟩
    exact Lib.N3_2.exchange_exchange y
  show exH '' closure _ = closure _
  rw [exH.image_closure, h1]

end CriticalFK.P201

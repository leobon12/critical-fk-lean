import CriticalFK.ST3Sphere
import IGBlueprint.Lib.N74_1Sph
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! P2009: plane sets which almost every circle round every point meets in a countable set (`Thin`); the images of differentiable curves are
such sets (Sard on the line). A connected part of a circle contains one of the two arcs between any two of its points. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real
namespace CriticalFK.P2009
open IGBlueprint.Lib.N74_1Area (pz)

/-- Almost every circle round each point meets `E` in a countable set. -/
def Thin (E : Set ℂ) : Prop := ∀ ζ : ℂ, ∀ᵐ r ∂(volume : Measure ℝ), (E ∩ sphere ζ r).Countable

theorem Thin.mono {E F : Set ℂ} (h : Thin F) (hE : E ⊆ F) : Thin E := fun ζ => (h ζ).mono fun _ hr => hr.mono (inter_subset_inter_left _ hE)

theorem Thin.of_countable {E : Set ℂ} (h : E.Countable) : Thin E := fun _ => .of_forall fun _ => h.mono inter_subset_left

theorem Thin.iUnion {ι : Type*} [Countable ι] {E : ι → Set ℂ} (h : ∀ i, Thin (E i)) : Thin (⋃ i, E i) := fun ζ => by
  filter_upwards [ae_all_iff.2 fun i => h i ζ] with r hr
  rw [iUnion_inter]; exact countable_iUnion hr

theorem Thin.union {E F : Set ℂ} (h : Thin E) (h' : Thin F) : Thin (E ∪ F) := fun ζ => by
  filter_upwards [h ζ, h' ζ] with r h1 h2
  rw [union_inter_distrib_right]; exact h1.union h2

/-- Sard on the line. -/
theorem crit_null {F : ℝ → ℝ} {T : Set ℝ} (h : ∀ s ∈ T, HasDerivAt F 0 s) : volume (F '' T) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) (fun s hs => ?_) fun s _ => ?_
  · have := (h s hs).hasFDerivAt.hasFDerivWithinAt (s := T)
    rwa [show ContinuousLinearMap.toSpanSingleton ℝ (0:ℝ) = 0 by ext; simp] at this
  · simp [ContinuousLinearMap.det]

theorem level_countable {F : ℝ → ℝ} {T : Set ℝ} {r : ℝ} (h : ∀ s ∈ T, F s = r ∧ ∃ d, d ≠ 0 ∧ HasDerivAt F d s) : T.Countable := by
  have : DiscreteTopology T := by
    rw [discreteTopology_subtype_iff]
    intro s hs
    obtain ⟨h1, d, hd, h2⟩ := h s hs
    rw [← disjoint_iff, Filter.disjoint_principal_right]
    filter_upwards [h2.eventually_ne (c := r) hd] with z hz hzT
    exact hz (h z hzT).1
  exact countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

theorem thin_curve {σ : ℝ → ℂ} {I : Set ℝ} (hd : ∀ s ∈ I, DifferentiableAt ℝ σ s) : Thin (σ '' I) := fun ζ => by
  set F : ℝ → ℝ := fun s => ‖σ s - ζ‖
  have h1 : ∀ s ∈ I, σ s ≠ ζ → DifferentiableAt ℝ F s := fun s hs hne => ((hd s hs).sub_const ζ).norm ℝ (sub_ne_zero.2 hne)
  have h2 := crit_null (F := F) (T := {s | s ∈ I ∧ σ s ≠ ζ ∧ deriv F s = 0}) fun s hs => by
    have := (h1 s hs.1 hs.2.1).hasDerivAt; rwa [hs.2.2] at this
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2, measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0:ℝ))] with r hr hr0
  have h3 : ({s | s ∈ I ∧ F s = r}).Countable := by
    refine level_countable (F := F) (r := r) fun s hs => ⟨hs.2, deriv F s, fun h0 => ?_, ?_⟩
    · exact hr ⟨s, ⟨hs.1, fun he => hr0 (by rw [mem_singleton_iff, ← hs.2]; simp [F, he]), h0⟩, hs.2⟩
    · exact (h1 s hs.1 fun he => hr0 (by rw [mem_singleton_iff, ← hs.2]; simp [F, he])).hasDerivAt
  refine (h3.image σ).mono ?_
  rintro w ⟨⟨s, hs, rfl⟩, hw⟩
  exact ⟨s, ⟨hs, by rw [mem_sphere, dist_eq_norm] at hw; exact hw⟩, rfl⟩

/-! ### Arcs -/

theorem pz_sphere (ζ : ℂ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pz ζ r θ - ζ‖ = r := by
  have h : ‖(Real.cos θ : ℂ) + Real.sin θ * Complex.I‖ = 1 := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, Complex.norm_exp_ofReal_mul_I]
  rw [pz, add_sub_cancel_left, norm_mul, h, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

theorem exists_angle {ζ w : ℂ} {r : ℝ} (h : ‖w - ζ‖ = r) : ∃ θ ∈ Ioc (-π) π, pz ζ r θ = w := by
  refine ⟨Complex.arg (w - ζ), ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, ?_⟩
  have := Complex.norm_mul_cos_add_sin_mul_I (w - ζ)
  unfold pz
  rw [← h, Complex.ofReal_cos, Complex.ofReal_sin, this]; ring

theorem pz_inj (ζ : ℂ) {r : ℝ} (hr : 0 < r) : InjOn (pz ζ r) (Ioc (-π) π) := by
  intro a ha b hb h
  unfold pz at h
  have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') (add_left_cancel h)
  rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_mul_I] at h1
  have h2 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := a * Complex.I) (y := b * Complex.I)
    (by simpa using ha.1) (by simpa using ha.2) (by simpa using hb.1) (by simpa using hb.2) h1
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h2)

theorem pz_period (ζ : ℂ) (r : ℝ) : pz ζ r (-π) = pz ζ r π := by simp [pz]

/-- A connected part of a circle contains one of the two arcs between two of its points. -/
theorem arc_or {T : Set ℂ} (hT : IsPreconnected T) {ζ : ℂ} {r : ℝ} (hr : 0 < r) (hTr : ∀ w ∈ T, ‖w - ζ‖ = r) {a b : ℝ} (ha : -π < a)
    (hab : a ≤ b) (hb : b ≤ π) (hA : pz ζ r a ∈ T) (hB : pz ζ r b ∈ T) :
    (∀ θ ∈ Icc a b, pz ζ r θ ∈ T) ∨ (∀ θ ∈ Icc (-π) a, pz ζ r θ ∈ T) ∧ ∀ θ ∈ Icc b π, pz ζ r θ ∈ T := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1
  obtain ⟨u, hu, huT⟩ := h1
  have hua : a < u := lt_of_le_of_ne hu.1 (by rintro rfl; exact huT hA)
  have hub : u < b := lt_of_le_of_ne hu.2 (by rintro rfl; exact huT hB)
  obtain ⟨v, hv, hvT⟩ : ∃ v, (-π < v ∧ v < a ∨ b < v ∧ v ≤ π) ∧ pz ζ r v ∉ T := by
    rw [not_and_or] at h2
    rcases h2 with h2 | h2 <;> push Not at h2 <;> obtain ⟨v, hv, hvT⟩ := h2
    · have hva : v < a := lt_of_le_of_ne hv.2 (by rintro rfl; exact hvT hA)
      rcases hv.1.eq_or_lt with h | h
      · subst h
        rw [pz_period] at hvT
        exact ⟨π, .inr ⟨lt_of_le_of_ne hb (by rintro rfl; exact hvT hB), le_rfl⟩, hvT⟩
      · exact ⟨v, .inl ⟨h, hva⟩, hvT⟩
    · exact ⟨v, .inr ⟨lt_of_le_of_ne hv.1 (by rintro rfl; exact hvT hB), hv.2⟩, hvT⟩
  -- the line through the two missing points
  set m := (u + v) / 2 with hm
  let L : ℂ → ℝ := fun w => (w - ζ).re * Real.cos m + (w - ζ).im * Real.sin m
  have hL : Continuous L := by fun_prop
  have hLθ : ∀ θ, L (pz ζ r θ) = r * Real.cos (θ - m) := fun θ => by
    simp only [L, pz, add_sub_cancel_left, Real.cos_sub]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  set c := r * Real.cos ((u - v) / 2) with hc
  have key : ∀ θ, L (pz ζ r θ) - c = -(2 * r) * (Real.sin ((θ - v) / 2) * Real.sin ((θ - u) / 2)) := fun θ => by
    rw [hLθ, hc, ← mul_sub, Real.cos_sub_cos]
    rw [show (θ - m + (u - v) / 2) / 2 = (θ - v) / 2 by rw [hm]; ring, show (θ - m - (u - v) / 2) / 2 = (θ - u) / 2 by rw [hm]; ring]
    ring
  have hsp : ∀ x, 0 < x → x < 2 * π → 0 < Real.sin (x / 2) := fun x h1 h2 => Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsn : ∀ x, x < 0 → -(2 * π) < x → Real.sin (x / 2) < 0 := fun x h1 h2 => Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have hsep : c ∈ L '' T := by
    have hI := hT.image L hL.continuousOn
    rcases hv with ⟨v1, v2⟩ | ⟨v1, v2⟩
    · have ea : c ≤ L (pz ζ r a) := by
        have := mul_pos (hsp (a - v) (by linarith) (by linarith)) (neg_pos.2 (hsn (a - u) (by linarith) (by linarith)))
        nlinarith [key a]
      have eb : L (pz ζ r b) ≤ c := by
        have := mul_pos (hsp (b - v) (by linarith) (by linarith)) (hsp (b - u) (by linarith) (by linarith))
        nlinarith [key b]
      exact hI.Icc_subset (mem_image_of_mem L hB) (mem_image_of_mem L hA) ⟨eb, ea⟩
    · have ea : L (pz ζ r a) ≤ c := by
        have := mul_pos (neg_pos.2 (hsn (a - v) (by linarith) (by linarith))) (neg_pos.2 (hsn (a - u) (by linarith) (by linarith)))
        nlinarith [key a]
      have eb : c ≤ L (pz ζ r b) := by
        have := mul_pos (neg_pos.2 (hsn (b - v) (by linarith) (by linarith))) (hsp (b - u) (by linarith) (by linarith))
        nlinarith [key b]
      exact hI.Icc_subset (mem_image_of_mem L hA) (mem_image_of_mem L hB) ⟨ea, eb⟩
  obtain ⟨w, hw, hwc⟩ := hsep
  obtain ⟨θ, hθ, rfl⟩ := exists_angle (hTr w hw)
  have h3 := key θ
  rw [hwc, sub_self, eq_comm, mul_eq_zero, mul_eq_zero] at h3
  have hvv : -π < v ∧ v ≤ π := by rcases hv with h | h <;> constructor <;> linarith [h.1, h.2]
  have hz : ∀ x, -π < x → x ≤ π → Real.sin ((θ - x) / 2) = 0 → θ = x := fun x h1 h2 h0 => by
    rcases lt_trichotomy (θ - x) 0 with h | h | h
    · exact absurd h0 (hsn _ h (by linarith [hθ.1])).ne
    · linarith
    · exact absurd h0 (hsp _ h (by linarith [hθ.2])).ne'
  rcases h3 with h3 | h3 | h3
  · linarith
  · exact hvT (hz v hvv.1 hvv.2 h3 ▸ hw)
  · exact huT (hz u (by linarith) (by linarith) h3 ▸ hw)

end CriticalFK.P2009
#print axioms CriticalFK.P2009.arc_or
#print axioms CriticalFK.P2009.thin_curve

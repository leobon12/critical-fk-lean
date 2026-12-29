import CriticalFK.P201Green

/-! P201: the Green variance on disjoint pieces, exhaustion and cutoffs. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovExt
  LQGMetric.MarkovGauss LQGMetric.MarkovHarm QuantumZipper.GermZeroOne InteractingSLE.GFF
open scoped RealInnerProductSpace ENNReal

namespace CriticalFK.P201

/-- A smooth function with compact support in the union of two disjoint open sets splits. -/
theorem zs_split {A B : Set ℂ} (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B) {f : ℂ → ℝ}
    (hf : f ∈ zeroSpace (A ∪ B)) :
    A.indicator f ∈ zeroSpace A ∧ B.indicator f ∈ zeroSpace B ∧
      f = A.indicator f + B.indicator f ∧
      dirichletEnergyOn (A ∪ B) f =
        dirichletEnergyOn A (A.indicator f) + dirichletEnergyOn B (B.indicator f) := by
  have hz : ∀ z ∉ A ∪ B, f z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.2 h)
  have key : ∀ {A B : Set ℂ}, IsOpen A → IsOpen B → Disjoint A B → f ∈ zeroSpace (A ∪ B) →
      A.indicator f ∈ zeroSpace A := by
    intro A B hA hB hd hf
    have hK : IsCompact (tsupport f \ B) := hf.2.1.isCompact.diff hB
    have hKA : tsupport f \ B ⊆ A := fun z hz => (hf.2.2 hz.1).resolve_right hz.2
    have hsub : tsupport (A.indicator f) ⊆ tsupport f \ B := by
      refine closure_minimal (fun z hz => ?_) hK.isClosed
      have hzA : z ∈ A := by by_contra h; exact hz (indicator_of_notMem h f)
      refine ⟨subset_tsupport f fun h => hz (by rw [indicator_of_mem hzA, h]), fun h => ?_⟩
      exact hd.le_bot ⟨hzA, h⟩
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, hK.of_isClosed_subset (isClosed_tsupport _) hsub,
      hsub.trans hKA⟩
    by_cases hzA : z ∈ A
    · exact hf.1.contDiffAt.congr_of_eventuallyEq (by
        filter_upwards [hA.mem_nhds hzA] with w hw using indicator_of_mem hw f)
    · have : A.indicator f =ᶠ[𝓝 z] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.1 fun h => hzA (hKA (hsub h))
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hd' : ∀ z, z ∈ A → z ∉ B := fun z h1 h2 => hd.le_bot ⟨h1, h2⟩
  refine ⟨key hA hB hd hf, key hB hA hd.symm (by rwa [union_comm]), ?_, ?_⟩
  · funext z
    by_cases h1 : z ∈ A
    · simp [h1, hd' z h1]
    · by_cases h2 : z ∈ B
      · simp [h1, h2]
      · simp [h1, h2, hz z (by simp [h1, h2])]
  · unfold dirichletEnergyOn
    rw [← mul_add]
    congr 1
    have hi : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 :=
      Lib.N25_2.integrable_norm_fderiv_sq (hf.1.of_le (by exact_mod_cast le_top)) hf.2.1
    rw [setIntegral_union hd hB.measurableSet hi.integrableOn hi.integrableOn]
    congr 1
    · refine setIntegral_congr_fun hA.measurableSet fun z hz => ?_
      have : A.indicator f =ᶠ[𝓝 z] f := by
        filter_upwards [hA.mem_nhds hz] with w hw using indicator_of_mem hw f
      simp only [this.fderiv_eq]
    · refine setIntegral_congr_fun hB.measurableSet fun z hz => ?_
      have : B.indicator f =ᶠ[𝓝 z] f := by
        filter_upwards [hB.mem_nhds hz] with w hw using indicator_of_mem hw f
      simp only [this.fderiv_eq]

theorem zs_int {A : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace A) {φ : ℂ → ℝ} (hφ : Continuous φ) :
    Integrable fun z => f z * φ z :=
  (hf.1.continuous.mul hφ).integrable_of_hasCompactSupport hf.2.1.mul_right

section
variable {U : Window} (hU : ZBAdmissible U)
include hU

/-- Continuity from below in the domain. -/
theorem Adm.gv_iSup {W : ℕ → Window} (hm : Monotone W) (hW : ∀ n, W n ≤ U) (φ : Test U) :
    Tendsto (fun n => gv (W n : Set ℂ) φ) atTop (𝓝 (gv (⋃ n, (W n : Set ℂ)) φ)) := by
  have hS : (⨆ n, W n) ≤ U := iSup_le hW
  have e : ((⨆ n, W n : Window) : Set ℂ) = ⋃ n, (W n : Set ℂ) := by simp
  rw [← e, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨f, hf, h⟩ := Adm.dual_ge hU hS φ (half_pos hε)
  obtain ⟨N, hN⟩ : ∃ N, tsupport f ⊆ (W N : Set ℂ) := by
    obtain ⟨F, hF⟩ := hf.2.1.isCompact.elim_directed_cover (fun n => (W n : Set ℂ))
      (fun n => (W n).isOpen) (by rw [← e]; exact hf.2.2)
      (directed_of_isDirected_le fun a b hab => hm hab)
    exact ⟨F, hF⟩
  refine ⟨N, fun n hn => ?_⟩
  have hfn : f ∈ zeroSpace (W n : Set ℂ) := ⟨hf.1, hf.2.1, hN.trans (hm hn)⟩
  have i1 := Adm.dual_le hU (hW n) φ hfn
  rw [← energy_sub (show (W n : Set ℂ) ⊆ ((⨆ n, W n : Window) : Set ℂ) from le_iSup W n) hfn] at i1
  have i2 := Adm.gv_mono hU (le_iSup W n) hS φ
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The Green variance is a quadratic form; the triangle inequality with a parameter. -/
theorem Adm.gv_add_le {W : Window} (hW : W ≤ U) (φ ψ : Test U) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    gv (W : Set ℂ) (φ + ψ) ≤ gv (W : Set ℂ) φ / s + gv (W : Set ℂ) ψ / (1 - s) := by
  have key : ∀ (φ : Test U) {s : ℝ}, 0 < s → ∀ f ∈ zeroSpace (W : Set ℂ),
      2 * ∫ z, f z * φ z ≤ s * dirichletEnergyOn W f + gv (W : Set ℂ) φ / s := by
    intro φ s hs f hf
    have := Adm.dual_le hU hW φ ((isDNSpace_zeroSpace (W : Set ℂ)).smul_mem s f hf)
    rw [energy_smul _ hf] at this
    have e : ∫ z, (s • f) z * φ z = s * ∫ z, f z * φ z := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp [mul_assoc])
    rw [e] at this
    rw [← mul_le_mul_iff_right₀ hs, mul_add, mul_div_cancel₀ _ hs.ne']
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, hf, h⟩ := Adm.dual_ge hU hW (φ + ψ) hε
  have i1 := key φ h0 f hf
  have i2 := key ψ (sub_pos.2 h1) f hf
  have e : ∫ z, f z * (φ + ψ) z = (∫ z, f z * φ z) + ∫ z, f z * ψ z := by
    rw [← integral_add (zs_int hf φ.continuous) (zs_int hf ψ.continuous)]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      show f z * (φ z + ψ z) = _; ring)
  rw [e] at h
  nlinarith

end

section
variable {U : Window} (hU : Bornology.IsBounded (points U))
include hU

/-- **Disjoint pieces are independent.** -/
theorem gv_union {A B : Window} (hd : Disjoint (A : Set ℂ) (B : Set ℂ)) (hA : A ≤ U) (hB : B ≤ U)
    (φ : Test U) : gv ((A : Set ℂ) ∪ B) φ = gv (A : Set ℂ) φ + gv (B : Set ℂ) φ := by
  have hAB : A ⊔ B ≤ U := sup_le hA hB
  have hc := φ.continuous
  have e : ((A ⊔ B : Window) : Set ℂ) = (A : Set ℂ) ∪ B := rfl
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_of_forall_pos_le_add fun ε hε => ?_)
  · obtain ⟨f, hf, h⟩ := dual_ge hU hAB φ hε
    rw [e] at hf h
    obtain ⟨h1, h2, h3, h4⟩ := zs_split A.isOpen B.isOpen hd hf
    have i1 := dual_le hU hA φ h1
    have i2 := dual_le hU hB φ h2
    have i3 : ∫ z, f z * φ z = (∫ z, (A : Set ℂ).indicator f z * φ z) +
        ∫ z, (B : Set ℂ).indicator f z * φ z := by
      rw [← integral_add (zs_int h1 hc) (zs_int h2 hc)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show f z * φ z = _
      conv_lhs => rw [h3]
      simp [add_mul]
    linarith
  · obtain ⟨f, hf, h⟩ := dual_ge hU hA φ (half_pos hε)
    obtain ⟨g, hg, h'⟩ := dual_ge hU hB φ (half_pos hε)
    have hDN := isDNSpace_zeroSpace ((A : Set ℂ) ∪ B)
    have hf' := zs_mono (subset_union_left (t := (B : Set ℂ))) hf
    have hg' := zs_mono (subset_union_right (s := (A : Set ℂ))) hg
    have hfg : f + g ∈ zeroSpace ((A : Set ℂ) ∪ B) := hDN.add_mem _ hf' _ hg'
    have i1 := dual_le (W := A ⊔ B) hU hAB φ hfg
    obtain ⟨-, -, -, h4⟩ := zs_split A.isOpen B.isOpen hd hfg
    have zf : ∀ z ∉ (A : Set ℂ), f z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.2 h)
    have zg : ∀ z ∉ (B : Set ℂ), g z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hg.2.2 h)
    have hd' : ∀ z, z ∈ (A : Set ℂ) → z ∉ (B : Set ℂ) := fun z h1 h2 => hd.le_bot ⟨h1, h2⟩
    have e1 : (A : Set ℂ).indicator (f + g) = f := by
      funext z; by_cases h1 : z ∈ (A : Set ℂ)
      · simp [h1, zg z (hd' z h1)]
      · simp [h1, zf z h1]
    have e2 : (B : Set ℂ).indicator (f + g) = g := by
      funext z; by_cases h1 : z ∈ (B : Set ℂ)
      · simp [h1, zf z fun h => hd' z h h1]
      · simp [h1, zg z h1]
    rw [e1, e2] at h4
    have i3 : ∫ z, (f + g) z * φ z = (∫ z, f z * φ z) + ∫ z, g z * φ z := by
      rw [← integral_add (zs_int hf hc) (zs_int hg hc)]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp [add_mul])
    rw [e] at i1
    rw [h4, i3] at i1
    linarith

theorem gv_iSup {W : ℕ → Window} (hm : Monotone W) (hW : ∀ n, W n ≤ U) (φ : Test U) :
    Tendsto (fun n => gv (W n : Set ℂ) φ) atTop (𝓝 (gv (⋃ n, (W n : Set ℂ)) φ)) :=
  Adm.gv_iSup (adm hU) hm hW φ

theorem gv_add_le {W : Window} (hW : W ≤ U) (φ ψ : Test U) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    gv (W : Set ℂ) (φ + ψ) ≤ gv (W : Set ℂ) φ / s + gv (W : Set ℂ) ψ / (1 - s) :=
  Adm.gv_add_le (adm hU) hW φ ψ h0 h1

end
end CriticalFK.P201

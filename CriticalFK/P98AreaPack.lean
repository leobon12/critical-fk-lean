import CriticalFK.P98Bounds
import CriticalFK.P98Values
import CriticalFK.P98Local

/-! P98: the area of the disk up to the critical value: moments, tails and convergence of all bounded tests. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P98
open CriticalFK.S04 (drift stripNoiseLaw StripNoise StripField stripShape slab)

/-- The size of a moment which makes a probability small. -/
def eta (q ε δ : ℝ) : ℝ≥0∞ := ENNReal.ofReal δ * ENNReal.ofReal ε ^ q

theorem eta_pos {q ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : 0 < eta q ε δ :=
  ENNReal.mul_pos (ENNReal.ofReal_pos.2 hδ).ne' (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hε) ENNReal.ofReal_ne_top).ne'

theorem prob_eta {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) {q ε δ : ℝ}
    (hq : 0 < q) (hε : 0 < ε) (h : ∫⁻ ω, X ω ^ q ∂P ≤ eta q ε δ) : P {ω | ENNReal.ofReal ε < X ω} ≤ ENNReal.ofReal δ := by
  refine (markov_rpow hX hq hε).trans (ENNReal.div_le_of_le_mul h)

theorem split_prob {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X Y Z : Ω → ℝ≥0∞} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (h : ∀ ω, X ω ≤ Y ω + Z ω) (hY : P {ω | ENNReal.ofReal (ε / 2) < Y ω} ≤ ENNReal.ofReal (δ / 2))
    (hZ : P {ω | ENNReal.ofReal (ε / 2) < Z ω} ≤ ENNReal.ofReal (δ / 2)) : P {ω | ENNReal.ofReal ε < X ω} ≤ ENNReal.ofReal δ := by
  have e : ∀ a : ℝ, 0 < a → ENNReal.ofReal a = ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) := fun a ha => by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  refine le_trans (measure_mono (t := {ω | ENNReal.ofReal (ε / 2) < Y ω} ∪ {ω | ENNReal.ofReal (ε / 2) < Z ω}) fun ω hω => ?_)
    ((measure_union_le _ _).trans ((add_le_add hY hZ).trans (e δ hδ).ge))
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc
  have h1 : ENNReal.ofReal ε < X ω := hω
  rw [e ε hε] at h1
  exact absurd (h1.trans_le ((h ω).trans (add_le_add hc.1 hc.2))) (lt_irrefl _)

/-- The area measure of the disk. -/
abbrev areaM (γ : ℝ) (ω : StripNoise) : Measure ℂ := S04.stripArea γ (stripShape γ ω)

theorem measurable_areaM (γ : ℝ) {A : Set ℂ} (hA : MeasurableSet A) : Measurable fun ω => areaM γ ω A :=
  (Measure.measurable_coe hA).comp (measurable_area γ)

theorem Ioo_near {γ₀ : ℝ} (h : γ₀ < 2) : ∀ᶠ γ in 𝓝[<] (2 : ℝ), γ ∈ Ioo γ₀ 2 := Ioo_mem_nhdsLT h

theorem area_pack (hW : S04.U4_2_whitney) : ∃ q γ₀ : ℝ, 0 < q ∧ S04.Subcritical γ₀ ∧
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioc γ₀ 2, ∫⁻ ω, areaM γ ω univ ^ q ∂stripNoiseLaw ≤ C) ∧
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ K : ℕ, ∀ γ ∈ Ioc γ₀ 2,
      stripNoiseLaw {ω | ENNReal.ofReal ε < areaM γ ω (slab (-(K : ℝ)) K)ᶜ} ≤ ENNReal.ofReal δ) ∧
    ∀ F : ℂ → ℝ, ContinuousOn F (points quantumStrip) → Measurable F → ∀ B : ℝ, 0 ≤ B → (∀ x, |F x| ≤ B) →
      S04.InProbability stripNoiseLaw (𝓝[<] (2 : ℝ)) (fun γ ω => ∫ x, F x ∂areaM γ ω) (fun ω => ∫ x, F x ∂areaM 2 ω) := by
  obtain ⟨q, γ₀, hq, hq1, hγ₀, ⟨C, hC, h1⟩, h2, h3⟩ := area_moments hW
  have hD : IsOpen (points quantumStrip) := quantumStrip.isOpen
  have hf₂ : ∀ᵐ ω ∂stripNoiseLaw, ∀ K, IsCompact K → K ⊆ points quantumStrip → areaM 2 ω K < ⊤ :=
    ae_of_all _ fun ω K hK hKU => area_fin₂ _ hK hKU
  have hev := Ioo_near hγ₀.2
  have hfarm : ∀ K : ℝ, MeasurableSet (Complex.exp ⁻¹' far ℂ K) := fun K => Complex.measurable_exp (measurableSet_far ℂ K)
  have hflatm : ∀ θ : ℝ, MeasurableSet (Complex.exp ⁻¹' flat θ) := fun K => Complex.measurable_exp (measurableSet_flat K)
  refine ⟨q, γ₀, hq, hγ₀, ⟨C, hC, fun γ hγ => ?_⟩, fun ε δ hε hδ => ?_, fun F hF hFm B hB0 hB => ?_⟩
  · rcases hγ.2.lt_or_eq with h | rfl
    · exact h1 γ ⟨hγ.1, h⟩
    · have h4 := moment_limit hD Subset.rfl area_local hf₂
        (Eventually.of_forall fun γ => (measurable_areaM γ hD.measurableSet).aemeasurable) hq (C := C)
        (hev.mono fun γ hγ => (lintegral_mono fun ω => ENNReal.rpow_le_rpow (measure_mono (subset_univ _)) hq.le).trans (h1 γ hγ))
      refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h4
      rw [inter_eq (area_off 2 _ le_rfl) univ, univ_inter]
  · obtain ⟨K, hK⟩ := h2 (eta q ε δ) (eta_pos hε hδ)
    refine ⟨K, fun γ hγ => ?_⟩
    let G : Set ℂ := {z | (K : ℝ) < |z.re|} ∩ points quantumStrip
    have hG : IsOpen G := (isOpen_lt continuous_const Complex.continuous_re.abs).inter hD
    have hGf : G ⊆ Complex.exp ⁻¹' far ℂ K := fun z hz => by
      show (K : ℝ) < |Real.log ‖Complex.exp z‖|
      rw [Complex.norm_exp, Real.log_exp]; exact hz.1
    have hlt : ∀ γ ∈ Ioo γ₀ 2, stripNoiseLaw {ω | ENNReal.ofReal ε < areaM γ ω G} ≤ ENNReal.ofReal δ := fun γ hγ =>
      (measure_mono fun ω hω => lt_of_lt_of_le hω (measure_mono hGf)).trans
        (prob_eta (measurable_areaM γ (hfarm K)).aemeasurable hq hε (hK γ hγ))
    have hle : stripNoiseLaw {ω | ENNReal.ofReal ε < areaM γ ω G} ≤ ENNReal.ofReal δ := by
      rcases hγ.2.lt_or_eq with h | rfl
      · exact hlt γ ⟨hγ.1, h⟩
      · exact prob_limit hG inter_subset_right area_local hf₂ (hev.mono hlt)
    refine le_trans (measure_mono fun ω hω => ?_) hle
    have h5 : ENNReal.ofReal ε < areaM γ ω (slab (-(K : ℝ)) K)ᶜ := hω
    refine h5.trans_le ?_
    rw [inter_eq (area_off γ _ hγ.2)]
    exact measure_mono fun z hz => ⟨slab_compl K hz, hz.2⟩
  · refine weak_of_local hD area_local (hev.mono fun γ hγ => ae_of_all _ fun ω K hK hKU => area_fin hγ.2 _ hK hKU) hf₂
      (fun ε δ hε hδ => ?_) hF hFm hB0 hB
    obtain ⟨K, hK⟩ := h2 (eta q (ε / 2) (δ / 2)) (eta_pos (half_pos hε) (half_pos hδ))
    obtain ⟨θ, hθ, hT⟩ := h3 (eta q (ε / 2) (δ / 2)) (eta_pos (half_pos hε) (half_pos hδ))
    let G : Set ℂ := (core K θ)ᶜ ∩ points quantumStrip
    have hG : IsOpen G := (core_closed K θ).isOpen_compl.inter hD
    have hlt : ∀ γ ∈ Ioo γ₀ 2, stripNoiseLaw {ω | ENNReal.ofReal ε < areaM γ ω G} ≤ ENNReal.ofReal δ := fun γ hγ =>
      split_prob hε hδ (Y := fun ω => areaM γ ω (Complex.exp ⁻¹' far ℂ K)) (Z := fun ω => areaM γ ω (Complex.exp ⁻¹' flat θ))
        (fun ω => (measure_mono core_compl).trans (measure_union_le _ _))
        (prob_eta (measurable_areaM γ (hfarm K)).aemeasurable hq (half_pos hε) (hK γ hγ))
        (prob_eta (measurable_areaM γ (hflatm θ)).aemeasurable hq (half_pos hε) (hT γ hγ))
    refine ⟨core K θ, core_compact K θ, core_strip hθ, hev.mono fun γ hγ => ?_, ?_⟩
    · refine le_trans (measure_mono fun ω hω => ?_) (hlt γ hγ)
      have h5 : ENNReal.ofReal ε < areaM γ ω (core K θ)ᶜ := hω
      rwa [inter_eq (area_off γ _ hγ.2.le)] at h5
    · refine le_trans (measure_mono fun ω hω => ?_) (prob_limit hG inter_subset_right area_local hf₂ (hev.mono hlt))
      have h5 : ENNReal.ofReal ε < areaM 2 ω (core K θ)ᶜ := hω
      rwa [inter_eq (area_off 2 _ le_rfl)] at h5

end CriticalFK.P98

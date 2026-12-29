import CriticalFK.P208CountWindows
import CriticalFK.P208LayerNoiseProduct

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric
namespace CriticalFK.P208
open S10 Lib.N22_1 P202 P209

/-- A further restriction read from the retained mark preserves the
noise product, even when the initial law was already restricted. -/
theorem noise_product_subobservation {X E Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace E]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} [SFinite μ] {γ : Measure E} [SFinite γ]
    {e : X → E} {r : X → Y} {g : X → Z}
    (he : Measurable e) (hr : Measurable r) (hg : Measurable g)
    {S A : Set Z} (hS : MeasurableSet S) (hsub : S ⊆ A)
    (hp : (μ.restrict (g ⁻¹' A)).map (fun x => (e x, (r x, g x))) =
      γ.prod ((μ.restrict (g ⁻¹' A)).map (fun x => (r x, g x)))) :
    (μ.restrict (g ⁻¹' S)).map (fun x => (e x, (r x, g x))) =
      γ.prod ((μ.restrict (g ⁻¹' S)).map (fun x => (r x, g x))) := by
  have h := noise_product_restrict_observation he (hr.prodMk hg) hp
    (measurable_snd hS)
  have hi : (fun x => (r x, g x)) ⁻¹' (Prod.snd ⁻¹' S) = g ⁻¹' S := rfl
  rw [hi, Measure.restrict_restrict (hg hS),
    inter_eq_left.2 (preimage_mono hsub)] at h
  exact h

/-- On the event that the layer avoids a whole domain, compact noise
identities recover the original field character. The original field law
is used only before restriction, through absolute continuity. -/
theorem avoiding_layer_character {U D : Window}
    (hD : ZBAdmissible D) (hDU : D ≤ U) (hne : (points D).Nonempty)
    {κ : Measure (Fld D)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points D))
    (hH : InnerProductSpace.HarmonicOnNhd m (points D))
    (hκ : P201.Chars κ m D)
    {Z : Type*} [MeasurableSpace Z] {μ : Measure (Fld D × Z)} [SFinite μ]
    {a : Z → Layer} (ha : Measurable a) (hac : μ.map Prod.fst ≪ κ)
    (φ : Test D)
    (hp : ∀ F : Finset (ℕ × ℕ), kb F ⊆ points D →
      (points (fb F)).Nonempty →
      let ν := μ.restrict (Prod.snd ⁻¹' {z | fb F ≤ P201.off U (a z)})
      let E := energyReader (U := D) (fb F) (ambientVector (fb F) φ)
      ν.map (fun x => (E x.1, (x.1 φ - E x.1, x.2))) =
        (gaussianReal 0 (greenCov (points (fb F)) φ φ).toNNReal).prod
          (ν.map (fun x => (x.1 φ - E x.1, x.2))))
    {Ψ : Z → ℂ} (hΨ : Measurable Ψ)
    (hi : Integrable (fun x : Fld D × Z => Ψ x.2)
      (μ.restrict (Prod.snd ⁻¹' {z | D ≤ P201.off U (a z)}))) :
    (∫ x, cis (x.1 φ) * Ψ x.2
      ∂μ.restrict (Prod.snd ⁻¹' {z | D ≤ P201.off U (a z)})) =
      charGaussian (∫ z, m z * φ z) (greenCov (points D) φ φ) *
        ∫ x, Ψ x.2 ∂μ.restrict (Prod.snd ⁻¹' {z | D ≤ P201.off U (a z)}) := by
  obtain ⟨N, hN, hex⟩ := nonempty_rational_exhaustion hne
  have hS : MeasurableSet {z | D ≤ P201.off U (a z)} :=
    ha (measurable_layer_avoids hDU)
  have hac' : (μ.restrict (Prod.snd ⁻¹' {z | D ≤ P201.off U (a z)})).map
      Prod.fst ≪ κ :=
    (Measure.map_mono Measure.restrict_le_self measurable_fst).absolutelyContinuous.trans hac
  apply gaussian_character_of_exhausting_noise hD le_rfl hm hH hκ φ
    (fun n => fb (wq D (n + N))) (fun n => fb_wq_le D (n + N)) hN hex
    measurable_fst measurable_snd hac' _ hΨ hi
  intro n
  let F := wq D (n + N)
  have hB : fb F ≤ D := fb_wq_le D (n + N)
  exact noise_product_subobservation
    ((measurable_energyReader _ _).comp measurable_fst)
    ((((measurable_distOn_apply φ).sub (measurable_energyReader _ _))).comp measurable_fst)
    measurable_snd hS (fun z hz => hB.trans hz) (hp F (kb_wq D (n + N)) (hN n))

/-- With finite observation mass, all test characters identify the full
uncut field law, jointly with every retained mark. -/
theorem avoiding_layer_product {U D : Window}
    (hD : ZBAdmissible D) (hDU : D ≤ U) (hne : (points D).Nonempty)
    {κ : Measure (Fld D)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points D))
    (hH : InnerProductSpace.HarmonicOnNhd m (points D))
    (hκ : P201.Chars κ m D)
    {Z : Type*} [MeasurableSpace Z] {μ : Measure (Fld D × Z)} [IsFiniteMeasure μ]
    {a : Z → Layer} (ha : Measurable a) (hac : μ.map Prod.fst ≪ κ)
    (hp : ∀ (φ : Test D) (F : Finset (ℕ × ℕ)), kb F ⊆ points D →
      (points (fb F)).Nonempty →
      let ν := μ.restrict (Prod.snd ⁻¹' {z | fb F ≤ P201.off U (a z)})
      let E := energyReader (U := D) (fb F) (ambientVector (fb F) φ)
      ν.map (fun x => (E x.1, (x.1 φ - E x.1, x.2))) =
        (gaussianReal 0 (greenCov (points (fb F)) φ φ).toNNReal).prod
          (ν.map (fun x => (x.1 φ - E x.1, x.2)))) :
    let ν := μ.restrict (Prod.snd ⁻¹' {z | D ≤ P201.off U (a z)})
    ν = κ.prod ν.snd := by
  dsimp only
  apply field_mark_product_of_char
  intro φ S hS
  let ν := μ.restrict (Prod.snd ⁻¹' {z | D ≤ P201.off U (a z)})
  let Ψ : Z → ℂ := S.indicator (fun _ => 1)
  have hΨ : Measurable Ψ := measurable_const.indicator hS
  have hi : Integrable (fun x : Fld D × Z => Ψ x.2) ν :=
    Integrable.of_bound (hΨ.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun x => by by_cases hx : x.2 ∈ S <;> simp [Ψ, hx])
  have hc := avoiding_layer_character hD hDU hne hm hH hκ ha hac φ (hp φ) hΨ hi
  have he : (fun x : Fld D × Z => cis (x.1 φ) * Ψ x.2) =
      (Prod.snd ⁻¹' S).indicator (fun x : Fld D × Z => cis (x.1 φ)) := by
    funext x
    by_cases hx : x.2 ∈ S <;> simp [Ψ, hx]
  have hw : (fun x : Fld D × Z => Ψ x.2) =
      (Prod.snd ⁻¹' S).indicator (fun _ => (1 : ℂ)) := rfl
  rw [he, hw, integral_indicator (measurable_snd hS),
    integral_indicator (measurable_snd hS), integral_const] at hc
  rw [hκ φ]
  change _ = charGaussian (∫ z, m z * φ z) (greenCov (points D) φ φ) * _
  simpa only [measureReal_def, Measure.restrict_apply_univ, smul_eq_mul,
    Complex.real_smul, mul_one] using hc

end CriticalFK.P208

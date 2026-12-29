import CriticalFK.P62Weights
import CriticalFK.P62Extraction

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62
open S01 MoT.S03A2

theorem normalized_restrict {U V : Window} (hVU : V ≤ U) {γ : ℝ} {h : Fld U}
    (H : AreaGood γ h) :
    normalizedChaos γ (restrictField V h) = (normalizedChaos γ h).restrict (points V) := by
  simp only [normalizedChaos, (area_loc hVU H).2, Measure.restrict_smul]

theorem normalized_add {U : Window} {γ : ℝ} {h : Fld U}
    (H : AreaGood γ h) {w : ℂ → ℝ} (hw : ContinuousOn w (points U)) :
    normalizedChaos γ (h + regular U w) =
      (normalizedChaos γ h).withDensity (fun x => ENNReal.ofReal (Real.exp (γ * w x))) := by
  simp only [normalizedChaos, (area_weyl H hw).2, withDensity_smul_measure]

theorem vague_restrict_source {V : Set ℂ} {m : ℕ → Measure ℂ} {μ : Measure ℂ} :
    Vg V (fun n => (m n).restrict V) μ ↔ Vg V m μ := by
  constructor <;> rintro ⟨h0, hf, ht⟩ <;> refine ⟨h0, hf, fun f hc hs hV => ?_⟩
  · simpa only [integral_restrict_tsupport hV] using ht f hc hs hV
  · simpa only [integral_restrict_tsupport hV] using ht f hc hs hV

theorem chaos_restrict {U V : Window} (hVU : V ≤ U) {a : ℕ → ℕ} {h : Fld U}
    {μ : Measure ℂ} (H : ChaosSequenceLimit a h μ)
    (hgood : ∀ k, AreaGood (nearParameter k) h) :
    ChaosSequenceLimit a (restrictField V h) (μ.restrict (points V)) := by
  apply (chaos_vg_iff _ _ _).2
  have H' := ((chaos_vg_iff _ _ _).1 H).restrict V.isOpen hVU
  have he : (fun n => normalizedChaos (nearParameter (a n)) (restrictField V h)) =
      (fun n => (normalizedChaos (nearParameter (a n)) h).restrict (points V)) :=
    funext fun n => normalized_restrict hVU (hgood (a n))
  rw [he]
  exact vague_restrict_source.mpr H'

theorem chaos_add {U : Window} {a : ℕ → ℕ} (ha : StrictMono a) {h : Fld U}
    {μ : Measure ℂ} (H : ChaosSequenceLimit a h μ)
    (hgood : ∀ k, AreaGood (nearParameter k) h)
    {w : ℂ → ℝ} (hw : ContinuousOn w (points U)) :
    ChaosSequenceLimit a (h + regular U w)
      (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (2 * w x)))) := by
  apply (chaos_vg_iff _ _ _).2
  have HH := vague_exp ((chaos_vg_iff _ _ _).1 H)
    (fun n => normalized_local (nearParameter_mem (a n)).2 h) hw
    ((tendsto_nhds_of_tendsto_nhdsWithin nearParameter_tendsto).comp ha.tendsto_atTop)
  have he : (fun n => normalizedChaos (nearParameter (a n)) (h + regular U w)) =
      (fun n => (normalizedChaos (nearParameter (a n)) h).withDensity
        (fun x => ENNReal.ofReal (Real.exp (nearParameter (a n) * w x)))) :=
    funext fun n => normalized_add (hgood (a n)) hw
  rw [he]
  exact HH

theorem chaos_subseq {U : Window} {a b : ℕ → ℕ} {h : Fld U} {μ : Measure ℂ}
    (H : ChaosSequenceLimit a h μ) (hb : StrictMono b) :
    ChaosSequenceLimit (a ∘ b) h μ :=
  ⟨H.1, fun f hf => (H.2 f hf).comp hb.tendsto_atTop⟩

/-- Existence of a plane limit forces existence of a disk limit along the same indices. -/
theorem disk_limit_exists {a : ℕ → ℕ} (ha : StrictMono a)
    (H : ∀ᵐ h ∂wholePlaneLaw, ∃ μ, ChaosSequenceLimit a h μ) (z : ℂ) (r : ℝ) :
    ∀ᵐ h ∂diskLaw z r, ∃ μ, ChaosSequenceLimit a h μ := by
  obtain ⟨Z, hZ, hLaw, hsplit⟩ := plane_disk_split z r
  have HH : ∀ᵐ h ∂wholePlaneLaw, ∃ μ, ChaosSequenceLimit a (Z h) μ := by
    filter_upwards [H, plane_area_good, hsplit] with h ⟨μ, hμ⟩ hg ⟨w, hw, he⟩
    have hl := chaos_restrict le_top hμ hg (V := diskWindow z r)
    have hgood : ∀ k, AreaGood (nearParameter k) (restrictField (diskWindow z r) h) :=
      fun k => (area_loc le_top (hg k)).1
    rw [MoT.S03A8.fld_cancel hw he]
    exact ⟨_, chaos_add ha hl hgood hw.neg⟩
  rw [← hLaw]
  exact (ae_map_iff hZ.aemeasurable (chaos_exists_measurable _ a)).2 HH

end CriticalFK.P62

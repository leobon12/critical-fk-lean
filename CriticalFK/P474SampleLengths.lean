import CriticalFK.P474InverseCode
import CriticalFK.P474PostSplits
import CriticalFK.P474NullCadlag
import CriticalFK.P474Lifetime
import CriticalFK.P474AEPath

/-! Measurability of the complete length path on varying good raw samples. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S05

namespace RawSamples
variable {X : Type} [MeasurableSpace X] (P : RawSamples X)

theorem rawSplit_version (γ : ℝ) (μ : Measure X) [SFinite μ] :
    ∃ F : X → ℝ≥0 → Split, Measurable (Function.uncurry F) ∧
      ∀ᵐ x ∂μ, F x = P475.rawSplit γ (P.disk x) (P.geo x) := by
  obtain ⟨C, hC, heC⟩ := P.complete_version γ μ
  have hζ := P.duration_aemeasurable γ μ
  let Q : RawSamples (X × ℝ≥0) := {
    disk := fun p => P.disk p.1
    geo := fun p => P.geo p.1
    disk_meas := P.disk_meas.comp measurable_fst
    geo_meas := P.geo_meas.comp measurable_fst
    marks := fun p => P.marks p.1
    gen := fun p => P.gen p.1 }
  let F : X → ℝ≥0 → ℝ × ℝ := fun x t =>
    if (t : ℝ≥0∞) < hζ.mk _ x then splitAt γ (P.disk x) (P.geo x) (C x t) else 0
  have hF : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt measurable_snd.coe_nnreal_ennreal
      (hζ.measurable_mk.comp measurable_fst)) (Q.splitAt_meas γ hC) measurable_const
  refine ⟨F, hF, ?_⟩
  filter_upwards [heC, hζ.ae_eq_mk] with x hx hζx
  funext t
  simp only [F, P475.rawSplit, ← hζx, hx t]

theorem pathReadout_aemeasurable (γ : ℝ) (μ : Measure X) [SFinite μ] :
    AEMeasurable (fun x => P475.pathReadout γ (P.disk x) (P.geo x)) μ := by
  obtain ⟨F, hF, heF⟩ := P.rawSplit_version γ μ
  apply (aemeasurable_aePath μ hF).congr
  filter_upwards [heF] with x hx
  change aePath (F x) = aePath (P475.rawSplit γ (P.disk x) (P.geo x))
  rw [hx]

theorem lengthReadout_two_aemeasurable
    (lengthReadout_two : ∀ d g, lengthReadout 2 d g = P475.pathReadout 2 d g)
    (μ : Measure X) [SFinite μ] :
    AEMeasurable (fun x => lengthReadout 2 (P.disk x) (P.geo x)) μ := by
  simpa only [lengthReadout_two] using P.pathReadout_aemeasurable 2 μ

/-- Measurability of both branches of the total length reader. -/
theorem lengthReadout_aemeasurable (γ : ℝ) (μ : Measure X) [SFinite μ] :
    AEMeasurable (fun x => lengthReadout γ (P.disk x) (P.geo x)) μ := by
  by_cases hγ : γ = 2
  · subst γ
    exact P.lengthReadout_two_aemeasurable S05.lengthReadout_two μ
  obtain ⟨F, hF, heF⟩ := P.rawSplit_version γ μ
  apply (aemeasurable_cadOrZero μ hF).congr
  filter_upwards [heF] with x hx
  change cadOrZero (F x) = lengthReadout γ (P.disk x) (P.geo x)
  rw [hx, lengthReadout_ne_two hγ]
  rfl

end RawSamples

theorem rawSamples_version {X : Type} [MeasurableSpace X]
    (μ : Measure X) [NeZero μ] (d : X → MarkedD) (g : X → Geometry)
    (hd : Measurable d) (hg : Measurable g)
    (h : ∀ᵐ x ∂μ, P112.Marks (d x) ∧ P106.Gen (g x)) :
    ∃ P : RawSamples X, ∀ᵐ x ∂μ, P.disk x = d x ∧ P.geo x = g x := by
  obtain ⟨x₀, hx₀⟩ := h.exists
  let N := toMeasurable μ {x | ¬ (P112.Marks (d x) ∧ P106.Gen (g x))}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hzero : μ N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 h
  have ha : ∀ᵐ x ∂μ, x ∉ N := by rw [ae_iff]; simpa using hzero
  have good : ∀ x, x ∉ N → P112.Marks (d x) ∧ P106.Gen (g x) := by
    intro x hx
    by_contra hh
    exact hx (subset_toMeasurable _ _ hh)
  let P : RawSamples X := {
    disk := fun x => if x ∈ N then d x₀ else d x
    geo := fun x => if x ∈ N then g x₀ else g x
    disk_meas := Measurable.ite hN measurable_const hd
    geo_meas := Measurable.ite hN measurable_const hg
    marks := fun x => by
      split_ifs with hn
      · exact hx₀.1
      · exact (good x hn).1
    gen := fun x => by
      split_ifs with hn
      · exact hx₀.2
      · exact (good x hn).2 }
  refine ⟨P, ha.mono fun x hx => ?_⟩
  simp only [P, ite_eq_right hx, and_self]

theorem lengthReadout_aemeasurable_of_ae {X : Type} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (γ : ℝ) (d : X → MarkedD) (g : X → Geometry)
    (hd : Measurable d) (hg : Measurable g)
    (h : ∀ᵐ x ∂μ, P112.Marks (d x) ∧ P106.Gen (g x)) :
    AEMeasurable (fun x => lengthReadout γ (d x) (g x)) μ := by
  by_cases hμ : μ = 0
  · subst μ; exact aemeasurable_zero_measure
  have : NeZero μ := ⟨hμ⟩
  obtain ⟨P, hP⟩ := rawSamples_version μ d g hd hg h
  apply (P.lengthReadout_aemeasurable γ μ).congr
  filter_upwards [hP] with x hx
  rw [hx.1, hx.2]

theorem cutMix_branchPath_aemeasurable (h : S44.P5_3)
    {ρ : Measure (ℝ × ℝ)} (hρ : S44.SplitLaw ρ) :
    AEMeasurable (fun p => S07.branchPath (S07.cutReadout 2 p)) (S44.cutMix ρ) := by
  have := cutMix_prob hρ
  exact (cutMix_duration_aemeasurable h hρ).prodMk
    (lengthReadout_aemeasurable_of_ae _ 2 Prod.fst Prod.snd measurable_fst measurable_snd
      ((cutMix_marks hρ).and (cutMix_gen h hρ)))

end CriticalFK.P474

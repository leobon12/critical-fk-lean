import CriticalFK.S01DefsLocal
import IGBlueprint.Lib.N76_1VagueCertificate
import MoT.S03A1BZB

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P42
open CriticalFK.S01 Lib.N76_1VagueCertificate Lib.N76_1VagueLocal MoT.S03A1B

theorem tendsto_mix_integral {a b : ℕ → Measure ℂ} {f : ℂ → ℝ} {v : ℝ}
    (ha : Tendsto (fun n => ∫ z, f z ∂a n) atTop (𝓝 v))
    (hb : Tendsto (fun n => ∫ z, f z ∂b n) atTop (𝓝 v)) :
    Tendsto (fun n => ∫ z, f z ∂mix a b n) atTop (𝓝 v) := by
  rw [Metric.tendsto_nhds] at ha hb ⊢
  intro ε hε
  exact mix_ev (a := a) (b := b) (p := fun μ => dist (∫ z, f z ∂μ) v < ε)
    (ha ε hε) (hb ε hε)

/-- A countable determining family for locally finite measures in an open window. -/
theorem exists_test_certificate (U : Window) :
    ∃ D : Set (ℂ → ℝ), D.Countable ∧ (∀ f ∈ D, LocalTest (points U) f) ∧
      ∀ (m : ℕ → Measure ℂ) (μ : Measure ℂ),
        (∀ n, LocalMeasure U (m n)) → LocalMeasure U μ →
        (∀ f ∈ D, Tendsto (fun n => ∫ z, f z ∂m n) atTop (𝓝 (∫ z, f z ∂μ))) →
        ∀ f, LocalTest (points U) f →
          Tendsto (fun n => ∫ z, f z ∂m n) atTop (𝓝 (∫ z, f z ∂μ)) := by
  obtain ⟨K, hK, hKU, -, -, -, hcover⟩ := exists_compact_cover U.isOpen
  choose D hDc hDt hDa using fun n => exists_dense_compact (U := points U) (hK n)
  choose φ hφ1 hφc hφU hφr using fun n =>
    exists_continuousMap_one_of_isCompact_subset_isOpen (hK n) U.isOpen (hKU n)
  let E : Set (ℂ → ℝ) := (⋃ n, D n) ∪ range (fun n => (φ n : ℂ → ℝ))
  have hDE : ∀ n, D n ⊆ E := fun n f hf => Or.inl (mem_iUnion.2 ⟨n, hf⟩)
  have hφE : ∀ n, (φ n : ℂ → ℝ) ∈ E := fun n => Or.inr ⟨n, rfl⟩
  refine ⟨E, (countable_iUnion hDc).union (countable_range _), ?_, ?_⟩
  · intro f hf
    rcases hf with hf | ⟨n, rfl⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hf
      exact (hDt n f hn).1
    · exact ⟨(φ n).continuous, hφc n, hφU n⟩
  · intro m μ hm hμ hconv f hf
    let ms := mix m (fun _ => μ)
    have hfin (A : Set ℂ) (hA : IsCompact A) (hAU : A ⊆ points U) :
        ∀ᶠ n in atTop, ms n A < ⊤ :=
      mix_ev (a := m) (b := fun _ => μ) (p := fun ν => ν A < ⊤)
        (Eventually.of_forall fun n => (hm n).2 A hA hAU)
        (Eventually.of_forall fun _ => hμ.2 A hA hAU)
    have hE (g : ℂ → ℝ) (hg : g ∈ E) :
        Tendsto (fun n => ∫ z, g z ∂ms n) atTop (𝓝 (∫ z, g z ∂μ)) :=
      tendsto_mix_integral (hconv g hg) tendsto_const_nhds
    obtain ⟨n, hn⟩ := hcover (tsupport f) hf.2.2 hf.2.1
    obtain ⟨l, hl⟩ := tendsto_of_approx (hK n) (hfin _ (hK n) (hKU n))
      hf.1 hf.2.1 hn (φ n).continuous (hφc n) (hfin _ (hφc n) (hφU n))
      (fun z => (hφr n z).1) (fun z hz => by rw [hφ1 n hz]; exact le_rfl)
      ⟨_, hE _ (hφE n)⟩ (fun η hη => by
        obtain ⟨g, hg, hfg⟩ := hDa n f hf hn η hη
        exact ⟨g, (hDt n g hg).1.1, (hDt n g hg).1.2.1,
          (hDt n g hg).2, hfg, _, hE g (hDE n hg)⟩)
    have ho : Tendsto (fun _ : ℕ => ∫ z, f z ∂μ) atTop (𝓝 l) := by
      simpa only [Function.comp_def, ms, mix_odd] using hl.comp odd_top
    have he : Tendsto (fun n => ∫ z, f z ∂m n) atTop (𝓝 l) := by
      simpa only [Function.comp_def, ms, mix_even] using hl.comp even_top
    have el : l = ∫ z, f z ∂μ := tendsto_nhds_unique ho tendsto_const_nhds
    rwa [el] at he

end CriticalFK.P42

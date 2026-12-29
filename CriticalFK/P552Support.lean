import CriticalFK.I01StatementsChartCompiler
import CriticalFK.I01StatementsBlockExtraction
import CriticalFK.I01DefsProjections

/-! Support facts for the repaired, buffer-sensitive chart restriction. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CriticalFK.P552

/-- The proposed support repair is now the owner's definition. -/
abbrev CoveredRetainedChart := @I01.RetainedChart

theorem coveredRetainedChart_retained {Ω : Type} [MeasurableSpace Ω]
    (p : I01.PrimaryData Ω) {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (c : I01.FiniteChartCode) (z : Ω × I01.MosaicMarks)
    (h : CoveredRetainedChart p b c z) : I01.RetainedChart p b c z := h

/-- The compiler now keeps limit completeness as well as finite completeness. -/
theorem compilation_keeps_finite_support (hc : I01.FiniteChartCompilation)
    (Ω : Type) [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    (hp : I01.IsMarkedPrimaryExtraction p) (B : ℕ)
    (b : S12.PrivateBuffers B ST1.Sphere) (hb : b.Separated) :
    ∀ᵐ ω ∂p.law, I01.CleanAt p b ω → ∃ h : ℕ, ∃ E : Set I01.MosaicMarks,
      MeasurableSet E ∧ S12.positiveChartSupport I01.mosaicMarkLaw E ∧
      ∀ m ∈ E, ∃ c : I01.FiniteChartCode, c.Compilable ∧ c.key.requests = h ∧
        I01.RetainedChart p b c (ω,m) ∧
        ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m := by
  filter_upwards [hc Ω p (Or.inl hp.1) hp.2 B b hb] with ω hω hclean
  obtain ⟨h, E, hE, hpos, H⟩ := hω hclean
  refine ⟨h, E, hE, hpos, fun m hm => ?_⟩
  obtain ⟨c, hcomp, -, hcomplete, hcover, H⟩ := H m hm
  obtain ⟨j, hj⟩ := H.exists
  have hk : c.key.requests = h := by
    rw [← hj.2.2.2]
    rfl
  refine ⟨c, hcomp, hk, ?_, H.mono fun _ hj => hj.2.2.1⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hk] using hcomplete
  · simpa only [hk] using hcover
  · filter_upwards [H] with j hj
    rw [hk]
    refine ⟨hj.1, hj.2.1, ?_⟩
    exact congrArg I01.FiniteChartCode.groups hj.2.2.2

/-- Null measurability makes the repaired restriction an actual support. -/
theorem compiledChartLaw_support (hm : I01.RetainedChartMeasurable)
    {Ω : Type} [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    (F : I01.LocalReaders) (L : I01.BlockLimits Ω)
    (hp : I01.IsBlockExtraction p F L) {B : ℕ}
    (b : S12.PrivateBuffers B ST1.Sphere) (hb : b.Separated)
    (c : I01.FiniteChartCode) (bound : ℕ) (hc : c.Compilable) :
    ∀ᵐ z ∂I01.compiledChartLaw p b (Encodable.encode (c,bound)),
      I01.RetainedChart p b c z ∧
      ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := by
  have hi : I01.chartIndex (Encodable.encode (c,bound)) = (c,bound) := by
    simp [I01.chartIndex]
  rw [I01.compiledChartLaw, hi, ite_eq_left hc]
  by_cases ha : c.Absorbs
  swap
  · simp [ha]
  simp only [ha, true_and]
  have hs := (hp.2.2.2.2.2 c bound).1
  have ht := hm Ω p hp.1 hp.2.1.2 B b hb c
  have ht' : NullMeasurableSet {z | I01.RetainedChart p b c z}
      (I01.limitChartMeasure p c bound) :=
    (nullMeasurableSet_restrict hs).mpr (ht.inter hs)
  filter_upwards [ae_restrict_mem₀ ht',
    ae_restrict_of_ae (ae_restrict_mem₀ hs)] with z hz hs
  exact ⟨hz, hs.mono fun _ hj => hj.2⟩

#print axioms compilation_keeps_finite_support
#print axioms compiledChartLaw_support

end CriticalFK.P552

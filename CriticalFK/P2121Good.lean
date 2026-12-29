import CriticalFK.P2121Near
import CriticalFK.P1755
import CriticalFK.P1926Limit

/-! P2121: a code which has positive mass in the limit has a good chart (`Fine`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2121
open I01

theorem fine_exists (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : IsMarkedPrimaryExtraction p) (c : FiniteChartCode) (bound : ℕ) (h0 : limitChartMeasure p c bound ≠ 0) :
    ∃ x P m, Fine c P m x := by
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  have := P1402.marks_sfinite
  have hT := P1514.typical_ae h1 h3 (.inl hp.1) hp.2
  have hQ := P1160.quiet_ae (p := p) hp.1.2.2.1.2.1 (hT.mono fun ω h => h.2)
  have hA : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P1755.Apart z.2 := Measure.quasiMeasurePreserving_snd.ae P1341.marks_apart
  have hB : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P1374.Base p z.1 ∧ ∀ A, _ :=
    Measure.quasiMeasurePreserving_fst.ae hT
  have h := hB.and (hQ.and hA)
  have h5 : (p.law.prod mosaicMarkLaw) (stableChartEvent p c bound) ≠ 0 := by
    intro h; exact h0 (Measure.restrict_eq_zero.2 h)
  obtain ⟨z, hz, ⟨g, hG⟩, hq, ha⟩ : ∃ z, z ∈ stableChartEvent p c bound ∧ _ := by
    by_contra hcon
    push Not at hcon
    refine h5 (measure_mono_null (fun z hz => ?_) (ae_iff.1 h))
    exact hcon z hz
  have hz : ∀ᶠ j in atTop, z ∈ finiteChartEvent p c bound j := hz
  obtain ⟨j, e1, e2, e3, e4, e5⟩ := (hz.and ((P1755.noGap_ev g hG hq c).and ((P1755.linked_ev g hG hq ha c).and
    ((P1926.closed_ev g hG hq c).and (P1926.tight_ev g hG hq c))))).exists
  have hx := e1.2
  exact ⟨_, _, _, hx, apart_all hx, e3 hx, e2 hx, e4 hx, e5 hx⟩

end CriticalFK.P2121

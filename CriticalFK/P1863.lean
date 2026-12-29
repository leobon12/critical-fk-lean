import CriticalFK.P1832Plan
import CriticalFK.P1863Off

/-! P1863: **`P1832.Gap6`**. Lengths and areas of one caller are the same in two explorations of one real field; touching point, source number and
labels determine source and targets of a fresh visit; no fresh caller starts where it was touched. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
namespace CriticalFK.P1863
open K13 P1832

theorem Gap6_of (h5 : CriticalFK.S44.P5_3) (hl : CriticalFK.S44.Q13_loops) (hm : CriticalFK.S44.Q13_meet) (hd : CriticalFK.S44.Q13_dense)
    (hc : CriticalFK.S44.Q17_clock) : CriticalFK.P1832.Gap6 := by
  intro Λ q hΛ _ hq
  have hg : ∀ᵐ r ∂(Λ ⊗ₘ q), GoodTour r := by
    have h1 : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n k, Met r.2.1 n → Fair (seen r.2.1 n k) := ae_all_iff.2 fun n => ae_all_iff.2 fun k => by
      obtain ⟨Y, -, hY⟩ := exists_version hq n k (ae_fair h5 hl hm hd hc)
      exact hY.mono fun r h m => (h m).2
    filter_upwards [hq.shown, h1] with r a b using ⟨a, b⟩
  refine ⟨{r | GoodTour r ∧ Apart r}, hg.and (ae_apart h5 hq hg), fun r hr r' hr' => ⟨off_of hr.1 hr.2, fun hv => ⟨fun n n' h => ?_, ?_⟩⟩⟩
  · exact same_size hr.1.charts hr'.1.charts hv.1 h
  · exact same_start hr.1 hr'.1 hv.1

end CriticalFK.P1863
#print axioms CriticalFK.P1863.Gap6_of

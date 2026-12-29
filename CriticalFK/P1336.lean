import CriticalFK.P1336Walk
import CriticalFK.P1336Late

/-! P1336: the history of every caller of a stable chart. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1336
open S08 I01 P1153 P1374 P1160 P865 P1514 P1683

/-- **`P881.Gap3`**, from the existence of the tree and the fan theorem of Section 4.8. -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P881.Gap3 := by
  intro Ω _ p hp c _ bound
  have pp : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have mt : Measurable fun ω => (p.limit ω).tree := hp.1.2.2.1.2.1
  have hT := typical_ae h1 h3 (.inl hp.1) hp.2
  have hT' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Base p z.1 ∧ ∀ A, P1160.Good (P1160.val (p.limit z.1) A) :=
    Measure.quasiMeasurePreserving_fst.ae hT
  filter_upwards [hT', quiet_ae mt (hT.mono fun ω h => h.2)] with z a1 a2 hz a _
  have hR : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := (hz : ∀ᶠ j in atTop, _).mono fun j hj => hj.2
  have H : Typ p z.1 z.2 c.key.requests := ⟨a1.1, a1.2, a2, hR.mono fun j hj => hj.1.2.1⟩
  obtain ⟨sd, hs⟩ := jumps_ev H
  obtain ⟨R, hE⟩ := same_ev H
  have hL : ∀ᶠ j in atTop, Late (p.finite j z.1) (p.scale j) z.2 c sd := by
    filter_upwards [hR, sit_ev H, clean_ev H, hs] with j k1 k2 k3 k4
    exact ⟨adm_of k1.1, k2, k3, k4.1, k4.2.1, k4.2.2⟩
  obtain ⟨j0, L0, E0⟩ := (hL.and hE).exists
  exact walk_of L0 ((hL.and hE).mono fun j hj => ⟨hj.1, fun n hn u w hu hw =>
    (E0 n hn u hu w hw).trans (hj.2 n hn u hu w hw).symm⟩) a

end CriticalFK.P1336
#print axioms CriticalFK.P1336.Gap3_of

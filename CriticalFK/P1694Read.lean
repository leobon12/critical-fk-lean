import CriticalFK.P1694
import CriticalFK.P1694Typical
import CriticalFK.P560Plan
import CriticalFK.P560Shared
import CriticalFK.P1691
import CriticalFK.P1692
import CriticalFK.P1693

/-! P1694: the statements for which `P560.Gap5` is needed, `I01.TreeChartRead` and `P594.PairRead`, proved WITHOUT `P560.Gap5`: almost every limit tree
lies in the Borel set `properSet`, and there `Repaired_of` is enough. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open I01 P1163 P560

/-- **The tree and the axes of a run determine its cut**, for limit trees with the two clauses. -/
theorem readUnique_proper {c : FiniteChartCode} (hc : c.Separable) {P x m P' x' m' t C C'} (ht : Proper t) (r : Run c P x m t C)
    (r' : Run c P' x' m' t C') (ha : C.1 = C'.1) : C = C' := by
  have key : ∀ b i, C.2.1 b i = C'.2.1 b i ∧ C.2.2 b i = C'.2.2 b i := fun b i => by
    by_cases hT : TermIndex c b i
    · exact Repaired_of P560.Gap1_of_shared c hc P x m P' x' m' t C C' ht r r' ha b i hT
    · exact P1693.Gap4_of c hc P x m P' x' m' t C C' r r' ha b i hT
  exact Prod.ext ha (Prod.ext (funext fun b => funext fun i => (key b i).1) (funext fun b => funext fun i => (key b i).2))

theorem read_proper {c : FiniteChartCode} (hc : c.Separable) {R : Set (S12.PrimaryInput × ChartCut c)} (mR : MeasurableSet R)
    (hR : ∀ v ∈ R, ∃ P x m, Run c P x m v.1 v.2) :
    ∃ g : ChartInput → OutsideData × (Fin c.blocks → TreeArray), Measurable g ∧ ∀ v ∈ R, v.1 ∈ properSet → g (v.1, v.2.1) = packCut c v.2 := by
  have : Nonempty (S12.PrimaryInput × ChartCut c) :=
    ⟨S12.emptyPrimary, (fun _ => 0, fun _ => 0, fun _ => stepWordPath 0 []), fun _ _ => freshMode, fun _ _ => S12.emptyPrimary⟩
  obtain ⟨g, mg, hg⟩ := inverse_of_injOn (a := fun v : S12.PrimaryInput × ChartCut c => ((v.1, v.2.1) : ChartInput))
    (mR.inter (measurable_fst properSet_measurable)) (measurable_fst.prodMk measurable_snd.fst) fun v hv w hw e => by
      obtain ⟨P, x, m, r⟩ := hR v hv.1
      obtain ⟨P', x', m', r'⟩ := hR w hw.1
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [← e1] at r'
      exact Prod.ext e1 (readUnique_proper hc (properSet_proper hv.2) r r' e2)
  exact ⟨fun u => packCut c (g u).2, (measurable_packCut c).comp mg.snd, fun v hv h => by simp only [hg v ⟨hv, h⟩]⟩

theorem proper_charts {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem)
    (hp : Kind p) (L : BlockLimits Ω) (c : FiniteChartCode) : ∀ᵐ z ∂allChartMeasure p c, (limitTreeCut p L c z).1 ∈ properSet := by
  have := P599.Cut.markLaw_sfinite
  refine (ae_allCharts p c _).2 fun bound => ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (properSet_ae k1 k2 hp))

/-- **`I01.TreeChartRead`**, without `P560.Gap5`. -/
theorem TreeChartRead_of (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (k3 : CriticalFK.I01.ChartCutBorel)
    (k4 : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.I01.TreeChartRead := by
  intro Ω _ p F L hp hm hb _ _ hL c hc
  have hk : Kind p := hp.imp_left fun h => ⟨h, hm⟩
  obtain ⟨R, mR, r1, r2⟩ := reached hk hb hL k3 k4 k1 k2 (P1691.Gap2_of k1 k2) (P1692.Gap3_of k1 k2 P560.Gap1_of_shared) hc
  obtain ⟨g, mg, hg⟩ := read_proper hc mR r1
  exact ⟨g, mg, (r2.and (proper_charts k1 k2 hk L c)).mono fun z hz => hg _ hz.1 hz.2⟩

/-- **`P594.PairRead`** (`P594.Gap8`), without `P560.Gap5`. -/
theorem PairRead_of (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (k3 : CriticalFK.I01.ChartCutBorel)
    (k4 : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.P594.PairRead := by
  intro n Ω Ω' _ _ x y T T' F L N hx hy _ c hc
  obtain ⟨R, mR, r1, r2, r3⟩ := pair_reached k3 k4 k1 k2 (P1691.Gap2_of k1 k2) (P1692.Gap3_of k1 k2 P560.Gap1_of_shared) hx hy hc
  obtain ⟨g, mg, hg⟩ := read_proper hc mR r1
  exact ⟨g, mg, (r2.and (proper_charts k1 k2 (Or.inl hx.1.1.1) L c)).mono fun z hz => hg _ hz.1 hz.2,
    (r3.and (proper_charts k1 k2 (Or.inr ⟨n, hy.1.1⟩) N c)).mono fun z hz => hg _ hz.1 hz.2⟩

end CriticalFK.P1694
#print axioms CriticalFK.P1694.TreeChartRead_of
#print axioms CriticalFK.P1694.PairRead_of

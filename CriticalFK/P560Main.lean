import CriticalFK.P560Reach
import CriticalFK.P594Gaps
import CriticalFK.P560Readers

/-! P560: the two recovery statements, and the same for maps of random and of exact size with one common map, from rules for runs. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P560
open I01 P1163

/-- The tree and the axes of a run determine its cut. -/
def ReadUnique : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ P x m P' x' m' t C C', Run c P x m t C → Run c P' x' m' t C' → C.1 = C'.1 → C = C'

/-- The cut of a run determines its tree. -/
def RebuildUnique : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ P x m P' x' m' t t' C, Run c P x m t C → Run c P' x' m' t' C → t = t'


theorem read_set (h : ReadUnique) {c : FiniteChartCode} (hc : c.Separable) {R : Set (S12.PrimaryInput × ChartCut c)} (mR : MeasurableSet R)
    (hR : ∀ v ∈ R, ∃ P x m, Run c P x m v.1 v.2) :
    ∃ g : ChartInput → OutsideData × (Fin c.blocks → TreeArray), Measurable g ∧ ∀ v ∈ R, g (v.1, v.2.1) = packCut c v.2 := by
  have : Nonempty (S12.PrimaryInput × ChartCut c) :=
    ⟨S12.emptyPrimary, (fun _ => 0, fun _ => 0, fun _ => stepWordPath 0 []), fun _ _ => freshMode, fun _ _ => S12.emptyPrimary⟩
  obtain ⟨g, mg, hg⟩ := inverse_of_injOn (a := fun v : S12.PrimaryInput × ChartCut c => ((v.1, v.2.1) : ChartInput)) mR
    (measurable_fst.prodMk measurable_snd.fst) fun v hv w hw e => by
      obtain ⟨P, x, m, r⟩ := hR v hv
      obtain ⟨P', x', m', r'⟩ := hR w hw
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [← e1] at r'
      exact Prod.ext e1 (h c hc P x m P' x' m' _ _ _ r r' e2)
  exact ⟨fun u => packCut c (g u).2, (measurable_packCut c).comp mg.snd, fun v hv => by simp only [hg v hv]⟩

theorem rebuild_set (h : RebuildUnique) {c : FiniteChartCode} (hc : c.Separable) {R : Set (S12.PrimaryInput × ChartCut c)} (mR : MeasurableSet R)
    (hR : ∀ v ∈ R, ∃ P x m, Run c P x m v.1 v.2) :
    ∃ g : OutsideData × (Fin c.blocks → TreeArray) → ChartInput, Measurable g ∧ ∀ v ∈ R, g (packCut c v.2) = (v.1, v.2.1) := by
  have : Nonempty (S12.PrimaryInput × ChartCut c) :=
    ⟨S12.emptyPrimary, (fun _ => 0, fun _ => 0, fun _ => stepWordPath 0 []), fun _ _ => freshMode, fun _ _ => S12.emptyPrimary⟩
  obtain ⟨g, mg, hg⟩ := inverse_of_injOn (a := fun v : S12.PrimaryInput × ChartCut c => v.2) mR measurable_snd fun v hv w hw e => by
      obtain ⟨P, x, m, r⟩ := hR v hv
      obtain ⟨P', x', m', r'⟩ := hR w hw
      change v.2 = w.2 at e
      rw [← e] at r'
      exact Prod.ext (h c hc P x m P' x' m' _ _ _ r r') e
  refine ⟨fun u => ((g (unpackCut c u)).1, u.1.1), (mg.comp (measurable_unpackCut c)).fst.prodMk measurable_fst.fst, fun v hv => ?_⟩
  simp only [unpackCut_packCut, hg v hv]
  rfl

theorem TreeChartRead_main (hB : ChartCutBorel) (hR : BlockReadoutBorel) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hF : FineTrees) (hQ : Quality) (h : ReadUnique) : CriticalFK.I01.TreeChartRead := by
  intro Ω _ p F L hp hm hb _ _ hL c hc
  have hk : Kind p := hp.imp_left fun h => ⟨h, hm⟩
  obtain ⟨R, mR, r1, r2⟩ := reached hk hb hL hB hR h1 h3 hF hQ hc
  obtain ⟨g, mg, hg⟩ := read_set h hc mR r1
  exact ⟨g, mg, r2.mono fun z hz => hg _ hz⟩

theorem TreeChartReconstruct_main (hB : ChartCutBorel) (hR : BlockReadoutBorel) (h1 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem) (hF : FineTrees) (hQ : Quality) (h : RebuildUnique) : CriticalFK.I01.TreeChartReconstruct := by
  intro Ω _ p F L hp c hc
  obtain ⟨R, mR, r1, r2⟩ := reached (Or.inl hp.1) hp.2.1.1 hp.2.2.2 hB hR h1 h3 hF hQ hc
  obtain ⟨g, mg, hg⟩ := rebuild_set h hc mR r1
  exact ⟨g, mg, r2.mono fun z hz => hg _ hz⟩

/-- The sets for a map of random size and for maps of exact sizes, put together. -/
theorem pair_reached (hB : ChartCutBorel) (hR : BlockReadoutBorel) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hF : FineTrees) (hQ : Quality) {n : ℕ → ℕ} {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
    {y : RawSurfaceData Ω'} {T T' : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} {N : BlockLimits Ω'}
    (hx : IsSurfaceBlocks .free x T F L) (hy : IsSurfaceBlocks (.unit n) y T' F N) {c : FiniteChartCode} (hc : c.Separable) :
    ∃ R : Set (S12.PrimaryInput × ChartCut c), MeasurableSet R ∧ (∀ v ∈ R, ∃ P x m, Run c P x m v.1 v.2) ∧
      (∀ᵐ z ∂allChartMeasure x.primary c, limitTreeCut x.primary L c z ∈ R) ∧
      ∀ᵐ z ∂allChartMeasure y.primary c, limitTreeCut y.primary N c z ∈ R := by
  obtain ⟨R, mR, r1, r2⟩ := reached (Or.inl hx.1.1.1) hx.2.2.2.1 hx.2.2.2.2.2.1 hB hR h1 h3 hF hQ hc
  obtain ⟨R', mR', r1', r2'⟩ := reached (Or.inr ⟨n, hy.1.1⟩) hy.2.2.2.1 hy.2.2.2.2.2.1 hB hR h1 h3 hF hQ hc
  exact ⟨R ∪ R', mR.union mR', fun v hv => hv.elim (r1 v) (r1' v), r2.mono fun z => Or.inl, r2'.mono fun z => Or.inr⟩

theorem PairRead_main (hB : ChartCutBorel) (hR : BlockReadoutBorel) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hF : FineTrees) (hQ : Quality) (h : ReadUnique) : P594.PairRead := by
  intro n Ω Ω' _ _ x y T T' F L N hx hy _ c hc
  obtain ⟨R, mR, r1, r2, r3⟩ := pair_reached hB hR h1 h3 hF hQ hx hy hc
  obtain ⟨g, mg, hg⟩ := read_set h hc mR r1
  exact ⟨g, mg, r2.mono fun z hz => hg _ hz, r3.mono fun z hz => hg _ hz⟩

theorem PairReconstruct_main (hB : ChartCutBorel) (hR : BlockReadoutBorel) (h1 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem) (hF : FineTrees) (hQ : Quality) (h : RebuildUnique) : P594.PairReconstruct := by
  intro n Ω Ω' _ _ x y T T' F L N hx hy _ c hc
  obtain ⟨R, mR, r1, r2, r3⟩ := pair_reached hB hR h1 h3 hF hQ hx hy hc
  obtain ⟨g, mg, hg⟩ := rebuild_set h hc mR r1
  exact ⟨g, mg, r2.mono fun z hz => hg _ hz, r3.mono fun z hz => hg _ hz⟩

end CriticalFK.P560
#print axioms CriticalFK.P560.TreeChartRead_main
#print axioms CriticalFK.P560.TreeChartReconstruct_main
#print axioms CriticalFK.P560.PairRead_main
#print axioms CriticalFK.P560.PairReconstruct_main

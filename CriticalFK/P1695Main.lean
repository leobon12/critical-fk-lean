import CriticalFK.P1695Reach

/-! P1695: the two reconstruction statements from the repaired pieces, as `P560.TreeChartReconstruct_plan` and `P560.P594_Gap7_plan`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1695
open I01 P1163 P560

/-- The cut of a repaired run determines its tree. -/
def RebuildUnique' : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ P x m P' x' m' t t' C, Run' c P x m t C → Run' c P' x' m' t' C → t = t'

theorem rebuild_set' (h : RebuildUnique') {c : FiniteChartCode} (hc : c.Separable) {R : Set (S12.PrimaryInput × ChartCut c)} (mR : MeasurableSet R)
    (hR : ∀ v ∈ R, ∃ P x m, Run' c P x m v.1 v.2) :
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

theorem rebuildUnique'_plan (h1 : Gap1) (h6 : Gap6') (h7 : Gap7) (h8 : Gap8) : RebuildUnique' :=
  fun _ hc _ _ _ _ _ _ _ _ _ r r' => rebuild_unique' (h6 h1) (.of (h7 h1)) (.of (h8 h1)) hc r r'

theorem TreeChartReconstruct_repaired (h1 : Gap1) (h2 : FineTrees') (h3 : Gap3) (h6 : Gap6') (h7 : Gap7) (h8 : Gap8)
    (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (k3 : CriticalFK.I01.ChartCutBorel)
    (k4 : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.I01.TreeChartReconstruct := by
  intro Ω _ p F L hp c hc
  obtain ⟨R, mR, r1, r2⟩ := reached' (Or.inl hp.1) hp.2.1.1 hp.2.2.2 k3 k4 k1 k2 h2 (h3 h1) hc
  obtain ⟨g, mg, hg⟩ := rebuild_set' (rebuildUnique'_plan h1 h6 h7 h8) hc mR r1
  exact ⟨g, mg, r2.mono fun z hz => hg _ hz⟩

theorem PairReconstruct_repaired (h1 : Gap1) (h2 : FineTrees') (h3 : Gap3) (h6 : Gap6') (h7 : Gap7) (h8 : Gap8)
    (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) (k3 : CriticalFK.I01.ChartCutBorel)
    (k4 : CriticalFK.I01.BlockReadoutBorel) : CriticalFK.P594.PairReconstruct := by
  intro n Ω Ω' _ _ x y T T' F L N hx hy _ c hc
  obtain ⟨R, mR, r1, r2⟩ := reached' (Or.inl hx.1.1.1) hx.2.2.2.1 hx.2.2.2.2.2.1 k3 k4 k1 k2 h2 (h3 h1) hc
  obtain ⟨R', mR', r1', r2'⟩ := reached' (Or.inr ⟨n, hy.1.1⟩) hy.2.2.2.1 hy.2.2.2.2.2.1 k3 k4 k1 k2 h2 (h3 h1) hc
  obtain ⟨g, mg, hg⟩ := rebuild_set' (rebuildUnique'_plan h1 h6 h7 h8) hc (mR.union mR') fun v hv => hv.elim (r1 v) (r1' v)
  exact ⟨g, mg, r2.mono fun z hz => hg _ (Or.inl hz), r2'.mono fun z hz => hg _ (Or.inr hz)⟩

end CriticalFK.P1695
#print axioms CriticalFK.P1695.TreeChartReconstruct_repaired
#print axioms CriticalFK.P1695.PairReconstruct_repaired

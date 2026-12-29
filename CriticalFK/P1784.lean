import CriticalFK.P1162Local
import CriticalFK.P1157Final
import CriticalFK.P1158Plan
import CriticalFK.P1159
import CriticalFK.P1160
import CriticalFK.P1161
import CriticalFK.P1386Main
import CriticalFK.P1612
import CriticalFK.P1613
import CriticalFK.P1614Gap3
import CriticalFK.P1615
import CriticalFK.P1616Gap5
import CriticalFK.P1620
import CriticalFK.P445
import CriticalFK.P887Plan

/-! P1784: `P887.Gap7`, the free partner of a surface with exactly n edges. A free surface on the scales of y
(`SurfaceFamilyExists` for a constant family), its blocks for the readings of y, everything along one subsequence s
(`P1620.blocks_restrict`), then `P1162.local_ac`, pushed forward by the Borel map which reads an entry. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1784
open I01 P594

/-- The entry of block b read from what the blocks read; the slots outside of the blocks are filled with constants. -/
def entryOf (c : FiniteChartCode) (b : Fin c.blocks) (v : LocalPart c) : EntryData :=
  entryData c b (v.1.1,(fun o i => o.elim freshMode fun b' => v.1.2.1 b' i),
    fun o i => o.elim S12.emptyPrimary fun b' => v.1.2.2 b' i)

theorem entryOf_measurable (c : FiniteChartCode) (b : Fin c.blocks) : Measurable (entryOf c b) := by
  refine (P599.entryData_measurable c b).comp (measurable_fst.fst.prodMk (Measurable.prodMk ?_ ?_))
  · refine measurable_pi_iff.2 fun o => measurable_pi_iff.2 fun i => ?_
    cases o with
    | none => exact measurable_const
    | some b' => exact (measurable_pi_apply i).comp ((measurable_pi_apply b').comp measurable_fst.snd.fst)
  · refine measurable_pi_iff.2 fun o => measurable_pi_iff.2 fun i => ?_
    cases o with
    | none => exact measurable_const
    | some b' => exact (measurable_pi_apply i).comp ((measurable_pi_apply b').comp measurable_fst.snd.snd)

theorem entryOf_limLocal {Ω : Type} (L : BlockLimits Ω) (c : FiniteChartCode) (b : Fin c.blocks) :
    (fun z => entryData c b (L.cut c z)) = entryOf c b ∘ limLocal L c := rfl

/-- `P887.Gap7` from the five pieces of P594 and named steps. -/
theorem freePartner (t : S48.TreeExists) (f : S48.FanTheorem) (hfam : SurfaceFamilyExists)
    (hblk : SurfaceBlockExtractionExists) (hb : HoleBorel) (hf : FreshHole) (hl : HoleLimits) (he : HoleExists)
    (hz : SizeLimits) (hR : S13.U7_4_reservoir) : P887.FreePartner := by
  intro n Ω _ y T F N hF hy
  obtain ⟨sp, st⟩ := P1386.scale_spec hy.1
  obtain ⟨Ω₀, _, -, x, r, hr, hx, hsc⟩ := hfam (fun _ => y.primary.scale) (fun _ => T) fun _ => ⟨sp, st, hy.2.1⟩
  obtain ⟨r', Ω₁, m₁, x₁, L, hr', hst, -, hL⟩ := hblk .free Ω₀ (x 0) (T.restrict r) (fun j => F (r j))
    (hx 0).1 (hx 0).2.1 (hx 0).2.2.1 fun j => hy.2.2.2.1 (r j)
  have hs : StrictMono (r ∘ r') := hr.comp hr'
  have hN : IsSurfaceBlocks (.unit (n ∘ (r ∘ r'))) (y.restrict (r ∘ r')) (T.restrict (r ∘ r'))
    (fun j => F ((r ∘ r') j)) N := P1620.blocks_restrict t f hy hs
  replace hL : IsSurfaceBlocks .free x₁ (T.restrict (r ∘ r')) (fun j => F ((r ∘ r') j)) L := hL
  have hscale : x₁.primary.scale = (y.restrict (r ∘ r')).primary.scale := by
    rw [hst.1, (hsc 0).1]; rfl
  refine ⟨Ω₁, m₁, x₁, T.restrict (r ∘ r'), fun j => F ((r ∘ r') j), L, fun j c b c' b' h => hF _ c b c' b' h, hL, ?_, fun c hc hres b bound => ?_⟩
  · funext c b
    have h1 := (hL.2.2.2.2.1 c b).2
    rw [hscale] at h1
    exact P596.weak_congr h1 (hN.2.2.2.2.1 c b).2
  · have h := P1162.local_ac hb hf hl he hz hR hL hN hscale hc (noOverlap c) hres bound
    rw [P1620.limitMeasure_restrict hy hs] at h
    have h' := h.map (entryOf_measurable c b)
    rwa [Measure.map_map (entryOf_measurable c b) (measurable_limLocal (facts_of hN).blocks),
      Measure.map_map (entryOf_measurable c b) (measurable_limLocal (facts_of hL).blocks)] at h'

/-- `P594.Gap2` from the three pieces of P1158 which are still open. -/
theorem freshHole_of (h6 : CriticalFK.P1158.Gap6) (h7 : CriticalFK.P1158.Gap7) (h8 : CriticalFK.P1158.Gap8) :
    CriticalFK.P594.Gap2 :=
  P1158.FreshHole_plan P967.readout_borel P967.cut_borel P1612.Gap1_of P1613.Gap2_of P1614.Gap3_of P1615.Gap4_of
    P1616.Gap5_of h6 h7 h8

/-- **`P887.Gap7`**, from named steps and `P594.Gap2`. -/
theorem Gap7_of (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem)
    (hfam : CriticalFK.I01.SurfaceFamilyExists) (hblk : CriticalFK.I01.SurfaceBlockExtractionExists)
    (h2 : CriticalFK.P594.Gap2) : CriticalFK.P887.Gap7 :=
  freePartner t f hfam hblk (P1157.Gap1_of P967.readout_borel P967.cut_borel) h2
    (P1159.Gap3_of t f P967.cut_borel P967.readout_borel) (P1160.Gap4_of t f) P1161.Gap5_of P445.U7_4_reservoir_of

end CriticalFK.P1784

#print axioms CriticalFK.P1784.Gap7_of
#print axioms CriticalFK.P1784.freshHole_of

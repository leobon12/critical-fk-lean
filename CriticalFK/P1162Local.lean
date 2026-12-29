import CriticalFK.P594Main

/-! P1162: whatever the blocks read of the map with n edges has, in the limit, a law which is
absolutely continuous with respect to the one of random size, when a hole is left. So every
almost sure relation between payloads, modes and continuations carries over. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1162
open I01 P594

section Two
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
  {y : RawSurfaceData Ω'} {T T' : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}
  {N : BlockLimits Ω'} {n : ℕ → ℕ} {c : FiniteChartCode}

theorem local_ac (hb : HoleBorel) (hf : FreshHole) (hl : HoleLimits) (he : HoleExists)
    (hz : SizeLimits) (hR : S13.U7_4_reservoir)
    (hx : IsSurfaceBlocks .free x T F L) (hy : IsSurfaceBlocks (.unit n) y T' F N)
    (hs : x.primary.scale = y.primary.scale) (hc : c.Separable) (hno : NoOverlap c)
    (hres : HasReservoir c) (bound : ℕ) :
    (limitChartMeasure y.primary c bound).map (limLocal N c) ≪
      (limitChartMeasure x.primary c bound).map (limLocal L c) := by
  have fx := facts_of hx
  have fy := facts_of hy
  obtain ⟨A, B, hA⟩ := holes_of hl hx hc hno
  obtain ⟨A', B', hA'⟩ := holes_of hl hy hc hno
  have mx := measurable_limLocal (c := c) fx.blocks
  have my := measurable_limLocal (c := c) fy.blocks
  have rx := fx.reading.restrict (s := stableChartEvent x.primary c bound)
  have ry := fy.reading.restrict (s := stableChartEvent y.primary c bound)
  refine Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_
  rw [Measure.map_apply mx hS] at h0
  rw [Measure.map_apply my hS]
  let E : Finset S12.Address := ∅
  have hE : ∀ a, Active E a := fun a e h => absurd h (Finset.notMem_empty e)
  have hw : ∀ m k : ℕ, AEMeasurable (fun z =>
      ENNReal.ofReal (firstWeight (limCut E (m+1) A' (primaryReading y.primary z)) k))
      (limitChartMeasure y.primary c bound) := fun m k =>
    ((measurable_limWeight E (m+1) hA'.1 k).comp_aemeasurable ry).ennreal_ofReal
  have hS' : MeasurableSet (Prod.snd ⁻¹' S : Set ((E → Node) × LocalPart c)) := measurable_snd hS
  -- each weight vanishes on the exceptional set
  have key : ∀ m k : ℕ, ∀ᵐ z ∂limitChartMeasure y.primary c bound, limLocal N c z ∈ S →
      firstWeight (limCut E (m+1) A' (primaryReading y.primary z)) k ≤ 0 := by
    intro m k
    obtain ⟨b, K, -, -, hall⟩ := one_hole hb hf hz hR hx hy hs hA hA' bound m.succ_pos
    have e := congrArg (fun μ => μ (Prod.snd ⁻¹' S)) (hall E k (hE _))
    have hqx : AEMeasurable (fun z => (limFilled E (addr k) (x.primary.limit z.1).tree,limLocal L c z))
        (limitChartMeasure x.primary c bound) :=
      ((measurable_limFilled E (addr k)).comp_aemeasurable
        (measurable_fst.fst.comp_aemeasurable rx)).prodMk mx.aemeasurable
    have hqy : AEMeasurable (fun z => (limNodes E (y.primary.limit z.1).tree,limLocal N c z))
        (limitChartMeasure y.primary c bound) :=
      ((measurable_limNodes E).comp_aemeasurable
        (measurable_fst.fst.comp_aemeasurable ry)).prodMk my.aemeasurable
    have z1 : freeLaw x L c bound A E (m+1) k K (Prod.snd ⁻¹' S) = 0 := by
      rw [freeLaw, Measure.map_apply_of_aemeasurable
        (hqx.mono_ac (withDensity_absolutelyContinuous _ _)) hS']
      exact withDensity_absolutelyContinuous _ _ h0
    have z2 : unitLaw y N c bound A' E (m+1) k (Prod.snd ⁻¹' S) = 0 := by
      refine e.trans ?_
      simp only [Measure.smul_apply, z1, smul_zero]
    rw [unitLaw, Measure.map_apply_of_aemeasurable
      (hqy.mono_ac (withDensity_absolutelyContinuous _ _)) hS'] at z2
    have z3 := (withDensity_apply_eq_zero' (hw m k)).1 z2
    rw [ae_iff]
    refine measure_mono_null (fun z hz => ?_) z3
    simp only [mem_ofPred_eq, Classical.not_imp, not_le] at hz
    exact ⟨(ENNReal.ofReal_pos.2 hz.2).ne', hz.1⟩
  have hall : ∀ᵐ z ∂limitChartMeasure y.primary c bound, limLocal N c z ∉ S := by
    filter_upwards [ae_all_iff.2 fun m => ae_all_iff.2 fun k => key m k,
      holes_found he hy hc hno hres hA' (bound := bound) E] with z h1 h2 h3
    obtain ⟨m, hm, hm'⟩ := (h2.and (eventually_gt_atTop 0)).exists
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm'.ne'
    have := Finset.sum_nonpos fun k (_ : k ∈ Finset.range (m+1)) => h1 m k h3
    simp only [Nat.succ_eq_add_one] at hm
    linarith
  rw [ae_iff] at hall
  simp only [not_not] at hall
  exact hall

/-- The projector of the map of random size works for the map with n edges. -/
theorem project_both (hac : ∀ bound, (limitChartMeasure y.primary c bound).map (limLocal N c) ≪
      (limitChartMeasure x.primary c bound).map (limLocal L c))
    (hx : IsSurfaceBlocks .free x T F L) (hy : IsSurfaceBlocks (.unit n) y T' F N)
    (hc : c.Separable) (hg : I01.L7_15_projector_exists_actual) (b : Fin c.blocks) :
    ∃ g : BlockPayload × (ℕ → EntryMode) → TreeArray, Measurable g ∧
      (∀ᵐ z ∂allChartMeasure x.primary c,
        g ((L.actual c b z).2,(L.cut c z).2.1 (some b)) = (L.cut c z).2.2 (some b)) ∧
      ∀ᵐ z ∂allChartMeasure y.primary c,
        g ((N.actual c b z).2,(N.cut c z).2.1 (some b)) = (N.cut c z).2.2 (some b) := by
  have fx := facts_of hx
  have fy := facts_of hy
  choose g hgm hge using fun i => hg Ω x.primary F L (extraction_of hx) c hc b i
  have hm : Measurable fun v i => g i v := measurable_pi_iff.2 hgm
  have hall : ∀ᵐ z ∂allChartMeasure x.primary c,
      (fun i => g i ((L.actual c b z).2,(L.cut c z).2.1 (some b))) = (L.cut c z).2.2 (some b) := by
    filter_upwards [ae_all_iff.2 hge] with z hz
    exact funext hz
  refine ⟨fun v i => g i v, hm, hall, (ae_allCharts _ c _).2 fun bound => ?_⟩
  let S : Set (LocalPart c) := {v | (fun i => g i (v.2 b,v.1.2.1 b)) = v.1.2.2 b}
  have hS : MeasurableSet S := by
    refine measurableSet_eq_fun (hm.comp ?_) ?_ <;> fun_prop
  have h1 : ∀ᵐ v ∂(limitChartMeasure x.primary c bound).map (limLocal L c), v ∈ S :=
    (ae_map_iff (measurable_limLocal fx.blocks).aemeasurable hS).2
      ((ae_allCharts _ c _).1 hall bound)
  exact ae_of_ae_map (measurable_limLocal fy.blocks).aemeasurable ((hac bound).ae_le h1)

end Two
end CriticalFK.P1162

import CriticalFK.P1941Redraw
import CriticalFK.P1854Plan

/-! P1941: **`P1854.Gap2`**: a tree of critical disks and a fan over it which read the germ and the tape. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1941
open S48 (StepData LoopDisk)
open P1854 (seedLaw ChainAt IsWorld)

theorem std_om : StandardBorelSpace Om := by
  have := std_code
  have a4 : StandardBorelSpace Grow := StandardBorelSpace.pi_countable
  have a5 : StandardBorelSpace Nz := StandardBorelSpace.pi_countable
  exact StandardBorelSpace.prod

theorem fan_isFan (F : Facts) (C : ∀ a, ChainAt a) {S : Code → StepData} (h : Steps S) {f : LoopDisk → I → Code} (hf : Draws S f)
    {M : List ℕ → Sd → P650.Smp} (R : Reads M) : S48.IsFan (fanOf S f M) := by
  obtain ⟨g, hg⟩ := exists_noise
  have hZ := fineZ_ae F C h hf R
  exact ⟨tree_isDisk F h hf, tree_free F h hf, fun w hw => (by cases hw), inferInstanceAs (IsProbabilityMeasure (seedLaw.prod vsLaw)), node_meas_at R,
    measurable_fst.snd.fst, root_law F C h hf R, hZ.mono fun z hz => hz.given, hZ.mono fun z hz => hz.first, redrawK g hg.meas, redrawK_is F h hf hg,
    fun d T _ _ hT mA mB => redraw_law F C h hf R hg d T hT mA mB⟩

theorem world_of (F : Facts) : CriticalFK.P1854.Gap2 := by
  intro C
  obtain ⟨S, h⟩ := exists_steps F
  obtain ⟨f, hf⟩ := exists_draws h
  obtain ⟨M, R⟩ := exists_reads C
  refine ⟨Om, Zw, om_space, std_om, zw_space, std_zw, treeOf S f, fanOf S f M, Prod.fst, ?_⟩
  exact ⟨tree_isDisk F h hf, fan_isFan F C h hf R, rfl, measurable_fst, (measurePreserving_fst (μ := seedLaw) (ν := vsLaw)).map_eq, ae_of_all _ fun _ => rfl,
    (fineZ_ae F C h hf R).mono fun z hz => hz.step⟩

/-- **World: tree space and fan which read germ and tape.** The hypotheses are the earlier statements behind `P650.StepExists_of`. -/
theorem Gap2_of (h1 : CriticalFK.S44.P5_3) (h2 : CriticalFK.S44.TourUnique) (h3 : CriticalFK.S44.Q13_fresh) (h4 : CriticalFK.S44.Q17_return)
    (h5 : CriticalFK.S44.Q17_clock) (h7 : CriticalFK.S44.Q13_dense) (h8 : CriticalFK.S44.R_coupling) (h9 : CriticalFK.S44.R_marked)
    (h10 : CriticalFK.S44.P5_3_mixed) (h11 : CriticalFK.S44.Q13_grid) (h12 : CriticalFK.S09.LabelInput_critical)
    (h13 : CriticalFK.S44.Q16_source) : CriticalFK.P1854.Gap2 :=
  world_of (facts_of h1 h2 h3 h4 h5 P1719.critMap h7 h8 h9 h10 h11 h12 h13)

end CriticalFK.P1941
#print axioms CriticalFK.P1941.Gap2_of

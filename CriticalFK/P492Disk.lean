import CriticalFK.P492ResolveFull
import CriticalFK.P492FiniteLaw

/-! The one-disk coupling, with every unresolved cell removed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P492
open S48

theorem DiskTheorem_of (hcap : S48.CapSphere) (hstart : S48.Start)
    (hstep : S48.InductionStep) (hmesh : S48.TreeMesh) : S48.DiskTheorem := by
  intro Ω _ _ T hT d ε hε
  haveI := hT.1
  let η := ε / 8
  have hη : 0 < η := by dsimp [η]; positivity
  have hsmall : 4 * η < ε := by dsimp [η]; linarith
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨N, hNd, hNδ, hNg⟩ := ((eventually_ge_atTop d).and
    ((radius_tendsto.eventually (eventually_lt_nhds hη)).and
      ((resolveGood_bad_tendsto hmesh hT hη).eventually_lt_const (ENNReal.ofReal_pos.2 hhalf)))).exists
  have hcouple := (coupled_all hT hstart hstep N) (radius N) (radius_pos N)
  filter_upwards [hcouple, eventually_ge_atTop N,
    ring_area_tendsto.eventually (eventually_lt_nhds hη)] with k hcouple hk hring
  obtain ⟨Q, hQ, hQ1, hQ2, hbad⟩ := hcouple
  haveI := hQ
  refine ⟨Q, hQ, hQ1, hQ2, ?_⟩
  have hgeo : ∀ᵐ z ∂Q, Her T N z.2 := ae_of_ae_map measurable_snd.aemeasurable
    (hQ2.symm ▸ ae_her hT N)
  have hper : ∀ᵐ z ∂Q, z.1.1.1 = k := ae_of_ae_map measurable_fst.aemeasurable
    (hQ1.symm ▸ finiteLaw_perimeter k)
  have hinc : {z | ¬ FullNear T d ε z.1 z.2} ≤ᵐ[Q]
      {z | ¬ Near T N (radius N) z.1 z.2} ∪ {z | ¬ ResolveGood T η N z.2} := by
    filter_upwards [hgeo, hper] with z hz hp
    intro hnot
    by_contra h
    have hn : Near T N (radius N) z.1 z.2 ∧ ResolveGood T η N z.2 := by
      simpa only [mem_union, mem_setOf_eq, not_or, not_not] using h
    exact hnot (resolve_full hcap hη hNδ hsmall hNd hz (hp ▸ hk) (hp ▸ hring) hn.2 hn.1)
  have hbadG : Q {z | ¬ ResolveGood T η N z.2} = T.law {ω | ¬ ResolveGood T η N ω} := by
    have hm : MeasurableSet {ω | ¬ ResolveGood T η N ω} := (resolveGood_measurable hT η N).compl
    rw [← hQ2, Measure.map_apply measurable_snd hm]
    rfl
  calc
    _ ≤ Q ({z | ¬ Near T N (radius N) z.1 z.2} ∪ {z | ¬ ResolveGood T η N z.2}) :=
      measure_mono_ae hinc
    _ ≤ Q {z | ¬ Near T N (radius N) z.1 z.2} + Q {z | ¬ ResolveGood T η N z.2} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (radius N) + ENNReal.ofReal (ε / 2) :=
      add_le_add hbad (hbadG ▸ hNg.le)
    _ ≤ ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (radius_pos N).le hhalf.le]
      apply ENNReal.ofReal_le_ofReal
      dsimp [η] at hNδ
      linarith

#print axioms DiskTheorem_of
end CriticalFK.P492

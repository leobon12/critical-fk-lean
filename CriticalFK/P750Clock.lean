import CriticalFK.P471DenseCuts
import CriticalFK.P471ClockContinuous
import CriticalFK.P471MixSource
import CriticalFK.P471Tours

/-! P750: a negative cut is not inside a tour, and the quantum clock returns to its raw time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P750
open S05 S44 P230 P471
open S07 (MatchedJumps IntrinsicClock CornerRegular cutReadout branchPath)

/-- No tour is running at `T`; a tour which starts at `T` counts as running. -/
def Off (g : Geometry) (T : ℝ≥0) : Prop :=
  ∀ j a b, g.excursion j = some (a, b) → a ≤ T → b ≤ T

/-- Positive cuts accumulate after each time off the tours, and each tour ends with one. -/
def Rich (d : MarkedD) (g : Geometry) : Prop :=
  (∀ T, Off g T → ∀ t, T < t → {n | n ∈ posi d g ∧ rawT d g n ∈ Icc T t}.Infinite) ∧
  ∀ j a b, g.excursion j = some (a, b) → ∃ n ∈ posi d g, rawT d g n = b

theorem rich_congr {d : MarkedD} {g g' : Geometry} (hf : g'.full = g.full)
    (he : g'.excursion = g.excursion) (H : Rich d g) : Rich d g' := by
  have hp : posi d g ⊆ posi d g' := by
    rintro n ⟨c, hc, hp⟩
    obtain ⟨c', hc', hcc⟩ := P155.rel_some (P155.g_cut hf he n) hc
    exact ⟨c', hc', hcc.pos.trans hp⟩
  have ht : rawT d g' = rawT d g := by
    funext n
    unfold rawT
    rw [P155.g_birth hf]
  refine ⟨fun T hT t htt => ?_, fun j a b hj => ?_⟩
  · refine (H.1 T (fun j a b hj => hT j a b (he ▸ hj)) t htt).mono fun n hn => ⟨hp hn.1, ?_⟩
    rw [ht]; exact hn.2
  · obtain ⟨n, hn, h⟩ := H.2 j a b (he ▸ hj)
    exact ⟨n, hp hn, by rw [ht, h]⟩

theorem rich_of_tour {h : HField} {g : Geometry} {d : MarkedD} (H : IsTour h g)
    (hcont : Continuous g.trunk) (hd : P112.Marks d)
    (hD : ∀ u v : ℝ≥0, u < v → ∃ n, Met h n ∧ contact h n ∈ Ioo u v) : Rich d g := by
  refine ⟨fun T hT t ht => infinite_cuts_between_clocks H hcont hd hD
    (lt_of_le_of_ne (H.clock.2.1 ht.le) fun he => ?_), fun j a b hj => ?_⟩
  · obtain ⟨j, a, b, hj, ha, hb⟩ := H.pause T t ht he
    exact ht.not_ge (hb.trans (hT j a b hj ha))
  · obtain ⟨i, ch, hi, ht, hp⟩ := tour_raw_cut_of_trunk H hcont hd hj
    exact ⟨i, ⟨ch, hi, hp⟩, (raw_fields hi).2.1.symm.trans ht⟩

theorem cutLaw_rich (hcrit : CritMap_exists) (hdense : Q13_dense) {z : ℝ × ℝ}
    (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ p ∂cutLaw z, Rich p.1 p.2 := by
  have hρ := splitLaw_dirac hz
  have := mixedField_probability hρ
  have := P155.marked_standard
  have hR : ∀ᵐ w ∂mixedField (Measure.dirac z), Rich (fieldSample w).1 (fieldSample w).2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (markedMix_marks hρ),
      Measure.quasiMeasurePreserving_snd.ae (((crit_spec hcrit).2.2).and hdense)] with w hm hf
    exact rich_of_tour hf.1 (steady_crit w.2).2.1 hm hf.2
  have h : ∀ᵐ p ∂cutMix (Measure.dirac z), Rich p.1 p.2 := by
    rw [← mixedField_map hρ]
    exact P155.push measurable_fieldSample.aemeasurable hR
      (ae_of_all _ fun w => ⟨(steady_crit w.2).1, half_crit w.2⟩)
      (fun _ _ _ hf he h => rich_congr hf he h)
  simpa only [S44.cutMix_dirac] using h

variable {d : MarkedD} {g : Geometry}

theorem offspring_of_raw {n : ℕ} {ch : PinchDisk S05.D} (h : rawCut 2 d g n = some ch) :
    (cutReadout 2 (d, g)).exploration.offspring n = some (pinchChild 2 d g ch) := by
  show (rawCut 2 d g n).map _ = _
  rw [h]; rfl

theorem side_of_jump {v : S07.CornerPath} (hr : CornerRegular v) {t : ℝ≥0} {a b : S07.Side}
    (ha : S07.IsJump v (t, a)) (hb : S07.IsJump v (t, b)) : a = b := by
  have h := hr.2.2.2.2.2.2 t
  cases a <;> cases b <;> first | rfl | exact (h.elim ha.2.2 hb.2.2).elim | exact (h.elim hb.2.2 ha.2.2).elim

/-- **A negative cut is off the tours**: otherwise the positive jump of the running tour would
come at the same quantum time. -/
theorem negative_off (hM : MatchedJumps (cutReadout 2 (d, g)))
    (hI : IntrinsicClock (branchPath (cutReadout 2 (d, g)))) (hL : Late d g) (hT : Toured g)
    (hreg : CornerRegular (branchPath (cutReadout 2 (d, g)))) (hR : Rich d g)
    {n : ℕ} {ch : PinchDisk S05.D} (hn : rawCut 2 d g n = some ch) (hp : ch.positive = false) :
    Off g ch.time := by
  intro j a b hj ha
  by_contra hb
  have hb := not_le.1 hb
  have hK := dyadicKey_of hM hI hL
  have hconst : ∀ r, ch.time ≤ r → r < b → quantumClock 2 d g r = quantumClock 2 d g ch.time := by
    intro r h1 h2
    have e : born (posi d g) (rawT d g) r = born (posi d g) (rawT d g) ch.time := by
      refine Subset.antisymm (fun m hm => ⟨hm.1, hm.2.1, not_lt.1 fun k => ?_⟩) (born_mono h1)
      obtain ⟨c, hc, hcp⟩ := hm.1
      have hc' : isPositiveBirth g (rawT d g m) := by
        rw [← (raw_fields hc).2.1]
        obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hc
        exact of_decide_eq_true hcp
      obtain ⟨i, a', b', hi, he⟩ := hc'
      exact (hT.endpoints i a' b' hi).2.2
        (he ▸ ⟨j, a, b, hj, ha.trans_lt k, hm.2.2.trans_lt h2⟩)
    have h3 := hK r
    rw [e] at h3
    exact tendsto_nhds_unique h3 (hK ch.time)
  have hclock : quantumClock 2 d g b = quantumClock 2 d g ch.time := by
    have : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨_, hb⟩
    refine tendsto_nhds_unique (l := 𝓝[<] b)
      ((clock_continuous hM hI hL).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hb] with r hr
    exact (hconst r hr.1.le hr.2).symm
  obtain ⟨m, hm, hmb⟩ := hR.2 j a b hj
  obtain ⟨a1, c1, h1, h2, h3, h4, -⟩ := posi_jump hM hm
  have hq : qT d g m = (pinchChild 2 d g ch).time := by
    show (quantumClock 2 d g (rawT d g m)).toNNReal = (quantumClock 2 d g ch.time).toNNReal
    rw [hmb, hclock]
  obtain ⟨a2, k1, k2, -⟩ := hM.1 n _ (offspring_of_raw hn)
  rw [hq] at h4 h2
  have ea := side_of_jump hreg h4 k2
  have e := jump_unique hM h1 (offspring_of_raw hn) h2 (by rw [h3, ea, k1])
  obtain ⟨c, hc, hcp⟩ := hm
  rw [e, hn] at hc
  rw [← Option.some.inj hc, hp] at hcp
  exact Bool.false_ne_true hcp

theorem negative_return (hM : MatchedJumps (cutReadout 2 (d, g)))
    (hI : IntrinsicClock (branchPath (cutReadout 2 (d, g)))) (hL : Late d g) (hT : Toured g)
    (hreg : CornerRegular (branchPath (cutReadout 2 (d, g)))) (hR : Rich d g)
    {n : ℕ} {ch : PinchDisk S05.D} (hn : rawCut 2 d g n = some ch) (hp : ch.positive = false) :
    completeAt 2 d g (quantumClock 2 d g ch.time).toNNReal = ch.time :=
  complete_of_cuts (dyadicKey_of hM hI hL) hM hL _
    (hR.1 _ (negative_off hM hI hL hT hreg hR hn hp))

#print axioms negative_return
#print axioms cutLaw_rich
end CriticalFK.P750

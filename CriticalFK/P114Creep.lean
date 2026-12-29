import CriticalFK.P114Born
import CriticalFK.P114Negative
import CriticalFK.P114Fields
import CriticalFK.P112Pinch
import CriticalFK.P107Good

/-! P114: **no creeping.** Almost surely no interval of the real line has strictly increasing swallowing times, from the
start or from any restart at a zero of the gap. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open P112 (Marks)
open MoT.S15A1 (aft)

theorem splits_ne : NeBot (ae ((volume : Measure Split).restrict positiveSplits)) := by
  rw [ae_neBot, Ne, Measure.restrict_eq_zero]
  have ho : IsOpen positiveSplits := (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  exact (ho.measure_pos volume ⟨(1, 1), one_pos, one_pos⟩).ne'

open scoped Classical in
theorem raw_data {γ : ℝ} {d : MarkedD} {g : Geometry} {n : ℕ} {c : PinchDisk S05.D} (h : (pinchRun γ d g).offspring n = some c) :
    Off d g (rationalPoint n) ∧ c.side = birthSide d g (rationalPoint n) ∧
      (c.positive = true ↔ isPositiveBirth g (birthTime d g (rationalPoint n)).toNNReal) ∧
      c.time = (quantumClock γ d g (birthTime d g (rationalPoint n)).toNNReal).toNNReal := by
  change (rawCut γ d g n).map (pinchChild γ d g) = some c at h
  obtain ⟨c', h1, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold rawCut at h1
  dsimp only at h1
  split_ifs at h1 with h2
  all_goals
    rw [← Option.some.inj h1]
    exact ⟨⟨h2.2.2.1, h2.2.2.2.2⟩, rfl, decide_eq_true_iff, rfl⟩

theorem J_prob {γ : ℝ} (hγ : Subcritical γ) {z : Split} (hz : z ∈ positiveSplits) : IsProbabilityMeasure (J γ z) := by
  have h1 : K γ (total z) = (J γ z).map Prod.fst := (P91.prescribed_fst _).symm
  have h2 := (P107.K_probability (P107.sub4 hγ) (show 0 < total z from add_pos hz.1 hz.2)).measure_univ
  rw [h1, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h2
  exact ⟨h2⟩

/-- **No creeping from the start.** -/
theorem no_creep (h1 : U4_4_exploration) (hR : IndependentFieldRestart) (h2 : ExplorationRegularity) (h3 : U4_4_stable)
    {γ : ℝ} (hγ : Subcritical γ) (i : Bool) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∀ᵐ g ∂branchLaw (kappa γ), (pr i g).1 ∉ StrQ a b := by
  have L := law_of h1 hR hγ
  refine (L.dicho i).resolve_right (fun hall => ?_) a b ha hab
  have hall' := L.all_restarts i hall
  have hprob := L.prob
  have hsp := splits_ne
  have hms : MeasurableSet positiveSplits := MeasurableSet.inter (measurableSet_lt measurable_const measurable_fst)
    (measurableSet_lt measurable_const measurable_snd)
  obtain ⟨z, hz, hr, hneg⟩ := ((ae_restrict_mem hms).and ((h2 γ hγ).and (ae_negative h3 hγ))).exists
  obtain ⟨r1, r2, r3⟩ := hr
  have hm := P112.ae_marks hγ hz
  have hneg' := ae_of_ae_map r1 hneg
  have hJ : IsProbabilityMeasure ((J γ z).prod (branchLaw (kappa γ))) := ⟨by
    have := r2.measure_univ
    rwa [pinchExplorationLaw, Measure.map_apply_of_aemeasurable r1 MeasurableSet.univ, preimage_univ] at this⟩
  have hJs := J_prob hγ hz
  obtain ⟨p, p1, p2, p3, p4, p5, p6⟩ := (r3.and (hneg'.and ((Measure.quasiMeasurePreserving_fst.ae hm).and
    ((Measure.quasiMeasurePreserving_snd.ae L.nice).and ((Measure.quasiMeasurePreserving_snd.ae hall).and
      (Measure.quasiMeasurePreserving_snd.ae hall')))))).exists
  obtain ⟨-, q1, -, -, -, -, -, q2, q3⟩ := p1
  obtain ⟨t, ht0, ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 q1
  obtain ⟨u, hu, hj⟩ := p2 t (by exact_mod_cast ht0) ht i
  have hsu : Survives (pinchRun γ p.1 p.2) u := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu.2) ht
  obtain ⟨c, ⟨⟨n, hn⟩, c1, c2⟩, -⟩ := q2 u i hsu hj.ne
  obtain ⟨-, k2, -⟩ := q3 n c hn
  obtain ⟨o1, o2, o3, -⟩ := raw_data hn
  have hnp : ¬ isPositiveBirth p.2 (birthTime p.1 p.2 (rationalPoint n)).toNNReal := fun k => by
    have := k2.1 (o3.2 k)
    rw [c1, c2] at this; linarith
  rw [c2] at o2
  exact no_negative_cut p3 p4 o1 hnp (by rw [← o2]; exact p5) (by rw [← o2]; exact p6)

/-- What is used later: no creeping from the start and from all restarts, for all intervals. -/
def Calm (g : Geometry) : Prop := ∀ i a b, 0 ≤ a → a < b → (pr i g).1 ∉ StrQ a b ∧
  ∀ m, aft (zt i g (rationalTime m)) (pr i g).1 ∉ StrQ a b

theorem ae_calm (h1 : U4_4_exploration) (hR : IndependentFieldRestart) (h2 : ExplorationRegularity) (h3 : U4_4_stable)
    {γ : ℝ} (hγ : Subcritical γ) : ∀ᵐ g ∂branchLaw (kappa γ), Calm g := by
  have L := law_of h1 hR hγ
  have := L.prob
  have h4 : ∀ i, ∀ a b : ℚ, (0 : ℝ) ≤ a → (a : ℝ) < b → ∀ᵐ g ∂branchLaw (kappa γ), (pr i g).1 ∉ StrQ a b ∧
      ∀ m, aft (zt i g (rationalTime m)) (pr i g).1 ∉ StrQ a b := fun i a b ha hab =>
    (no_creep h1 hR h2 h3 hγ i ha hab).and (ae_all_iff.2 fun m =>
      restart_zt L.rst L.lo L.hi L.nice i _ (strQ_meas a b).compl (no_creep h1 hR h2 h3 hγ i ha hab))
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun a : ℚ => ae_all_iff.2 fun b : ℚ => ae_all_iff.2 fun ha => ae_all_iff.2 fun hab => h4 i a b ha hab]
    with g hg i a b ha hab
  obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn hab
  obtain ⟨b', hb1, hb2⟩ := exists_rat_btwn ha2
  have h5 := hg i a' b' (ha.trans ha1.le) hb1
  exact ⟨fun k => h5.1 (strQ_mono ha1.le hb2.le k), fun m k => h5.2 m (strQ_mono ha1.le hb2.le k)⟩

end CriticalFK.P114

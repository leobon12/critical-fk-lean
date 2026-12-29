import CriticalFK.P207PairWindows
import CriticalFK.P204ArmMeas
import LQGMetric.Meas.UM

/-! Universal measurability of valid records. Simplicity of an unrooted
loop is an existential statement about a circle representative. We use
its analytic image, rather than assume that the chosen representative is
measurable or that every geometric predicate is Borel. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint

namespace CriticalFK.P207
open S10

theorem measurableSet_injective_circle :
    MeasurableSet {f : ST3.ParametrizedLoop | Function.Injective f} := by
  let E (n : ℕ) : Set (ST3.ParametrizedLoop × (ST3.LoopCircle × ST3.LoopCircle)) :=
    {p | 1 / ((n : ℝ) + 1) ≤ dist p.2.1 p.2.2 ∧ p.1 p.2.1 = p.1 p.2.2}
  have hE (n : ℕ) : IsClosed (E n) :=
    (isClosed_le continuous_const (continuous_snd.fst.dist continuous_snd.snd)).inter
      (isClosed_eq (continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst))
        (continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd)))
  have he : {f : ST3.ParametrizedLoop | Function.Injective f} =
      (⋃ n : ℕ, Prod.fst '' E n)ᶜ := by
    ext f
    constructor
    · intro hf hh
      obtain ⟨n, ⟨g, x, y⟩, hxy, hg⟩ := mem_iUnion.mp hh
      change g = f at hg
      subst g
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have heq : x = y := hf hxy.2
      have hh : 1 / ((n : ℝ) + 1) ≤ dist x y := hxy.1
      rw [heq, dist_self] at hh
      exact (not_le.mpr hpos) hh
    · intro hf
      by_contra hh
      obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hh
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
      exact hf (mem_iUnion.mpr ⟨n, (f, x, y), ⟨hn.le, hxy⟩, rfl⟩)
  rw [he]
  exact (MeasurableSet.iUnion fun n =>
    (isClosedMap_fst_of_compactSpace _ (hE n)).measurableSet).compl

theorem uMeasurableSet_simple_loop :
    LQGMetric.UMeasurableSet {a : ST3.Loop | a.IsSimple} := by
  let := P12.loop_complete
  let := P12.loop_secondCountable
  have he : {a : ST3.Loop | a.IsSimple} =
      ST3.loopOf '' {f : ST3.ParametrizedLoop | Function.Injective f} := by
    ext a
    exact ⟨fun ⟨f, he, hf⟩ => ⟨f, hf, he⟩,
      fun ⟨f, hf, he⟩ => ⟨f, he, hf⟩⟩
  rw [he]
  exact LQGMetric.UMeasurableSet.image ST3.loopOf_continuous.measurable
    measurableSet_injective_circle

theorem uMeasurableSet_valid_wall :
    LQGMetric.UMeasurableSet {W : S10.Wall | W.Valid} := by
  have hs := uMeasurableSet_simple_loop.preimage P206.measurable_wallCode.fst
  have hp : MeasurableSet {W : S10.Wall | W.leftPoint ∉ W.loop.trace} :=
    ((P206.measurable_wallCode.fst.prodMk P206.measurable_wallCode.snd.fst)
      P170.measurableSet_trace).compl
  exact hs.inter (LQGMetric.UMeasurableSet.of_measurableSet hp)

theorem measurableSet_point_mem_wall_side (s : Side) :
    MeasurableSet {x : S10.Wall × Sph | x.2 ∈ x.1.side s} := by
  let := P12.loop_secondCountable
  have hl : MeasurableSet {x : S10.Wall × Sph | x.2 ∈ x.1.left} :=
    ((P206.measurable_wallCode.fst.comp measurable_fst).prodMk
      ((P206.measurable_wallCode.snd.fst.comp measurable_fst).prodMk measurable_snd))
        P205.isOpen_component.measurableSet
  cases s
  · exact hl
  · exact (((P206.measurable_wallCode.fst.comp measurable_fst).prodMk measurable_snd)
      P170.measurableSet_trace).compl.inter hl.compl

theorem uMeasurableSet_pairDisjoint (s : Side) :
    LQGMetric.UMeasurableSet {r : PairRecord | PairDisjoint (r.1, r.2.1) s} := by
  let := pairRecord_standardBorel
  have ha : MeasurableSet {x : PairRecord × Sph | x.2 ∈ x.1.2.1.arc.trace} :=
    (measurable_snd.prodMk (P206.measurable_arcCode.fst.comp measurable_fst.snd.fst))
      MoT.Pf.S18_WalkSets.measurableSet_memTrace
  have hs : MeasurableSet {x : PairRecord × Sph | x.2 ∈ x.1.1.side s} :=
    (measurable_fst.fst.prodMk measurable_snd) (measurableSet_point_mem_wall_side s)
  have hw : MeasurableSet {x : PairRecord × Sph | x.2 ∉ x.1.1.loop.trace} :=
    (((P206.measurable_wallCode.fst.comp measurable_fst.fst).prodMk measurable_snd)
      P170.measurableSet_trace).compl
  have h := LQGMetric.UMeasurableSet.setOf_forall (ha.compl.union (hs.inter hw))
  convert h using 1
  ext r
  change (r.2.1.arc.trace ⊆ r.1.side s ∧ Disjoint r.1.loop.trace r.2.1.arc.trace) ↔
    ∀ z, z ∉ r.2.1.arc.trace ∨ z ∈ r.1.side s ∧ z ∉ r.1.loop.trace
  constructor
  · rintro ⟨hsub, hd⟩ z
    by_cases hz : z ∈ r.2.1.arc.trace
    · exact Or.inr ⟨hsub hz, disjoint_right.mp hd hz⟩
    · exact Or.inl hz
  · intro h
    have hh : ∀ z ∈ r.2.1.arc.trace, z ∈ r.1.side s ∧ z ∉ r.1.loop.trace :=
      fun z hz => (h z).resolve_left (not_not.mpr hz)
    exact ⟨fun _ hz => (hh _ hz).1, disjoint_right.mpr fun _ hz => (hh _ hz).2⟩

theorem validPair_iff_simple_disjoint (r : PairRecord) (s : Side) :
    ValidPair r s ↔ r.1.Valid ∧ r.2.1.arc.Simple ∧ PairDisjoint (r.1, r.2.1) s := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.2.2⟩
  · rintro ⟨hw, ha, hd⟩
    have hn : r.2.1.arc.start ≠ r.2.1.arc.finish :=
      fun he => zero_ne_one (ha unitInterval.zero_mem unitInterval.one_mem he)
    exact ⟨hw, ha, ⟨_, ⟨0, unitInterval.zero_mem, rfl⟩,
      _, ⟨1, unitInterval.one_mem, rfl⟩, hn⟩, hn, hd⟩

theorem uMeasurableSet_validPair (s : Side) :
    LQGMetric.UMeasurableSet {r : PairRecord | ValidPair r s} := by
  have hw := uMeasurableSet_valid_wall.preimage (measurable_fst :
    Measurable (fun r : PairRecord => r.1))
  have ha : MeasurableSet {r : PairRecord | r.2.1.arc.Simple} :=
    (P206.measurable_arcCode.fst.comp measurable_snd.fst)
      MoT.Pf.S18_WalkSets.measurableSet_simple
  convert hw.inter ((LQGMetric.UMeasurableSet.of_measurableSet ha).inter
    (uMeasurableSet_pairDisjoint s)) using 1
  ext r
  exact validPair_iff_simple_disjoint r s

theorem nullMeasurableSet_validPair (μ : Measure PairRecord) [SFinite μ] (s : Side) :
    NullMeasurableSet {r : PairRecord | ValidPair r s} μ :=
  (uMeasurableSet_validPair s).nullMeasurableSet μ

end CriticalFK.P207

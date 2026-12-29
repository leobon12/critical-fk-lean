import CriticalFK.P227IntervalFan
import CriticalFK.P227RefinementOf
import CriticalFK.P227Perimeter

/-! U6.targetIntervals, p. 107, the clause on intervals: each used interior anchor of
each caller has one open target interval, for every coupling with the right
endpoint laws. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open scoped Classical ENNReal
namespace CriticalFK.P227
open S11

/-- The boundary of a present caller has positive length, and its pool is dense. -/
theorem sampled_dense (h44 : S04.L4_4_limit) {d : DepthReader} {K : Set ℂ} {U : Window} {p q : Sph}
    {P : Measure ComparisonBase} (hP : ComparisonLaw d K U p q P)
    {Q : Measure ComparisonSample} (hQ : FreshEndpointCoupling P Q) (s n : ℕ) :
    ∀ᵐ w ∂Q, Present d w.1 s n →
      P228.CircleGood (rim (w.1.quantum s n)) ∧ DenseList (w.2 s n) := by
  have hm := (hP.2.2.2.2 s n).1
  have hdisk := (hP.2.2.2.2 s n).2.2.1
  have hq := measurable_quantum s n
  let G : Set ComparisonBase := {b | rim (b.quantum s n) univ ≠ 0 ∧
    P228.CircleGood (rim (b.quantum s n))}
  have hG : MeasurableSet G :=
    ((((Measure.measurable_coe MeasurableSet.univ).comp measurable_rim).comp hq)
      (measurableSet_singleton 0).compl).inter
      ((measurable_disk.snd.snd.comp hq) P228.measurableSet_circleGood)
  let N : Set (ComparisonBase × CallerEndpoints) := {x | x.1 ∈ G ∧ ¬ DenseList x.2}
  have hN : MeasurableSet N := (measurable_fst hG).inter (measurable_snd measurable_denseList.compl)
  have hN0 : ∀ b, ∀ᵐ e ∂endpointLaw 0 (rim (b.quantum s n)), (b, e) ∉ N := by
    intro b
    by_cases hb : b ∈ G
    · have : IsFiniteMeasure (rim (b.quantum s n)) := by unfold rim; infer_instance
      filter_upwards [endpoint_good (ENNReal.toReal_pos hb.1 (measure_ne_top _ _)) hb.2.length]
        with e he hh using hh.2 he
    · exact ae_of_all _ fun e hh => hb hh.1
  have hgood : ∀ᵐ b ∂P, Present d b s n → b ∈ G := by
    apply ae_imp_of_ae_restrict
    filter_upwards [perimeter_ne h44 (hP.2.2.2.2 s n),
      ae_rim_good h44 hm hq (fun _ => rfl) hdisk] with b h1 h2
    exact ⟨h1, h2 h1⟩
  filter_upwards [ae_base hQ hgood, ae_caller hQ s n hN (ae_of_all _ hN0)] with w h1 h2 hp
  exact ⟨(h1 hp).2, by_contra fun hh => h2 ⟨h1 hp, hh⟩⟩

theorem branchForTarget_eq {d : DepthReader} {w : ComparisonSample} {s n : ℕ}
    (hv : ValidQuantumChart d w.1 s n) {y : ℂ} (hE : Ends ((w.2 s n).1, y)) :
    branchForTarget d w s n y =
      (pathTo (w.2 s n) (field0 d w.1 s n) y).map (w.1.quantum s n).sphereMap := by
  unfold branchForTarget fanPortion
  dsimp only
  rw [inverse_embed hv.2.1 hE.2.1, branch_shift hE]
  rfl

/-- The deterministic assembly for one caller. -/
theorem anchor_spec {d : DepthReader} {w : ComparisonSample} {s n : ℕ}
    (hv : ValidQuantumChart d w.1 s n) (hc : P228.CircleGood (rim (w.1.quantum s n)))
    (hd : DenseList (w.2 s n)) (H : FanProp (w.2 s n) (field0 d w.1 s n))
    (hn : NearMiss (w.2 s n) (field0 d w.1 s n))
    (hx : ∀ᵐ y ∂rim (w.1.quantum s n), FanProp (consList y (w.2 s n)) (field0 d w.1 s n))
    {a : DirectedPortion} (ha : a.finish ∈ callerRegion w s n)
    (hu : ∃ j, UsesAnchor (fanPortion d w s n (targetPoint w s n j)) a) :
    ∃ I, AnchorIntervalSpec d w s n a I := by
  have hF := callerMap hv
  have haR := (callerRegion_eq w s n) ▸ ha
  have hsrc : (w.2 s n).1 ∈ S04.boundaryCircle := H.1.1
  obtain ⟨j, hj⟩ := hu
  rw [fanPortion_eq hv H.1.ends j] at hj
  obtain ⟨l, r, hl, hlr, hr, hI⟩ := arc_interval hF H hd hn haR ⟨j, hj⟩
  have tl : S04.turn (w.2 s n).1 (S04.circleFrom (w.2 s n).1 l) = l :=
    P91.turn_circleFrom hsrc ⟨hl, hlr.trans hr⟩
  have tr : S04.turn (w.2 s n).1 (S04.circleFrom (w.2 s n).1 r) = r :=
    P91.turn_circleFrom hsrc ⟨hl.trans hlr.le, hr⟩
  have hb : ∀ᵐ y ∂rim (w.1.quantum s n),
      FanProp (consList y (w.2 s n)) (field0 d w.1 s n) ∧ branchForTarget d w s n y =
        (pathTo (w.2 s n) (field0 d w.1 s n) y).map (w.1.quantum s n).sphereMap :=
    hx.mono fun y hy => ⟨hy, branchForTarget_eq hv (hy.1.ends 0)⟩
  refine ⟨⟨S04.circleFrom (w.2 s n).1 l, S04.circleFrom (w.2 s n).1 r⟩,
    P91.circleFrom_mem hsrc l, P91.circleFrom_mem hsrc r, ?_, ?_, ?_,
    ((fan0 (w.2 s n) (field0 d w.1 s n) j).map (w.1.quantum s n).sphereMap).through {a.finish}, ?_⟩
  · show S04.turn _ _ < S04.turn _ _
    rw [tl, tr]; exact hlr
  · refine hb.mono fun y hy => ?_
    rw [hy.2, hI y hy.1]
    show _ ↔ S04.turn _ (S04.circleFrom _ l) < _ ∧ _ < S04.turn _ (S04.circleFrom _ r)
    rw [tl, tr]
  · show rim (w.1.quantum s n) ({_} ∪ {_}) = 0
    exact measure_union_null (hc.2.1 _) (hc.2.1 _)
  · refine hb.mono fun y hy hyI => ?_
    have hyI' : l < S04.turn (w.2 s n).1 y ∧ S04.turn (w.2 s n).1 y < r := by
      have := hyI
      change S04.turn _ (S04.circleFrom _ l) < _ ∧ _ < S04.turn _ (S04.circleFrom _ r) at this
      rwa [tl, tr] at this
    have h1 := (hI y hy.1).2 hyI'
    have h2 := (anchor_common (i := 0) (j := j + 1) hF hy.1.disk haR h1 hj).1
    rw [hy.2]
    exact (between_source hF hy.1.disk 0 a.finish).trans h2

/-- **U6.targetIntervals, the interval clause**, for each coupling with the right laws and
all anchors at once. -/
theorem anchor_intervals (h44 : S04.L4_4_limit) (h65 : S10.L6_5_crosscuts) {d : DepthReader}
    {K : Set ℂ} {U : Window} {p q : Sph} {P : Measure ComparisonBase}
    (hP : ComparisonLaw d K U p q P) {Q : Measure ComparisonSample}
    (hQ : FreshEndpointCoupling P Q) :
    ∀ᵐ w ∂Q, ∀ s n, Present d w.1 s n → ∀ a, IsInteriorMarker (callerRegion w s n) a →
      (∃ j, UsesAnchor (fanPortion d w s n (targetPoint w s n j)) a) →
      ∃ I, anchorInterval d w s n a = some I ∧ AnchorIntervalSpec d w s n a I := by
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun n => ?_
  filter_upwards [ae_base hQ hP.2.2.2.1, sampled_dense h44 hP hQ s n, sampled_fan h44 h65 hP hQ s n,
    sampled h44 fresh_nearMiss hP hQ s n, sampled_extra h44 (fresh_fan h65) hP hQ s n]
    with w h1 h2 h3 h4 h5 hp a ha hu
  obtain ⟨hc, hd⟩ := h2 hp
  have h0 := (hd.1.2.2 0).1
  have hex := anchor_spec (h1.2.2 s n hp) hc hd (h3 hp h0) (h4 hp h0) (h5 hp)
    (ha.2.2 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) hu
  exact ⟨hex.choose, dite_eq_left hex, hex.choose_spec⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.anchor_intervals

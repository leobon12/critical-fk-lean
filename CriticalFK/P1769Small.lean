import CriticalFK.P1826Unique
import CriticalFK.P495CountingSelection
import CriticalFK.P1824Sample
import CriticalFK.P49ThreeMarks

/-! P1769: at almost every point of the area there are arbitrarily small loops around the point. From `P1826.rings_ae` (one fixed point) by
Fubini, since area and loops of the sphere are independent. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1769
open ST3 S08 I01 IGBlueprint

local notation "d" => TopologicalSpace.denseSeq ℂ

/-- The loop L has p inside and the points of the dense sequence outside of a small ball around p outside. -/
def Near (m : ℕ) (p : ST3.Sphere) (L : Loop) : Prop :=
  p ∈ sideDomain L false ∧ ∃ n, p ∈ (pt '' Metric.ball (d n) (1 / ((m : ℝ) + 1)) : Set ST3.Sphere) ∧
    ∀ k, d k ∉ Metric.ball (d n) (1 / ((m : ℝ) + 1)) → pt (d k) ∈ sideDomain L true

theorem side_section (b : Bool) : MeasurableSet {q : ST3.Sphere × Loop | q.1 ∈ sideDomain q.2 b} :=
  ((measurable_snd.prodMk measurable_const).prodMk measurable_fst : Measurable fun q : ST3.Sphere × Loop => ((q.2, b), q.1))
    P170.measurableSet_side

theorem near_measurable (m : ℕ) : MeasurableSet {q : ST3.Sphere × Loop | Near m q.1 q.2} := by
  refine (side_section false).inter (measurableSet_setOfPred.2 (Measurable.exists fun n => Measurable.and ?_ (Measurable.forall fun k => ?_)))
  · exact measurableSet_setOfPred.1 (measurable_fst (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).measurableSet)
  · refine measurable_const.imp (measurableSet_setOfPred.1 ?_)
    exact (measurable_const.prodMk measurable_snd : Measurable fun q : ST3.Sphere × Loop => (pt (d k), q.2)) (side_section true)

def Tight (m : ℕ) (q : ST3.Sphere × LoopCollection) : Prop := ∃ i : Occurrence q.2, Near m q.1 (occurrenceLoop i)

theorem tight_measurable (m : ℕ) : MeasurableSet {q : ST3.Sphere × LoopCollection | Tight m q} :=
  P495.measurableSet_exists_occurrence (A := ST3.Sphere × LoopCollection) measurable_snd
    (R := {w | Near m w.1.1 w.2}) ((measurable_fst.fst.prodMk measurable_snd : Measurable fun w : (ST3.Sphere × LoopCollection) × Loop => (w.1.1, w.2))
      (near_measurable m))

theorem tight_of_rings {m : ℕ} {z : ℂ} {Γ : LoopCollection} (hs : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple ∧
    (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace) (h : P1761.Rings z (1 / (((2 * m + 1) + 1 : ℕ) : ℝ)) Γ) : Tight m (pt z, Γ) := by
  obtain ⟨i, h1, h2, h3⟩ := h
  have hm : (0 : ℝ) < 1 / (((2 * m + 1) + 1 : ℕ) : ℝ) := by positivity
  have e : 1 / ((m : ℝ) + 1) = 1 / (((2 * m + 1) + 1 : ℕ) : ℝ) + 1 / (((2 * m + 1) + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z hm
  refine ⟨i, ?_, n, mem_image_of_mem _ (by rw [Metric.mem_ball, e]; linarith), fun k hk => ?_⟩
  · have T := P495.sideDomains_twoSides (hs i).1 (hs i).2
    have h4 : pt z ∉ (occurrenceLoop i).trace := fun h => h1 (T.clB h)
    have h5 : pt z ∈ sideDomain (occurrenceLoop i) false ∪ sideDomain (occurrenceLoop i) true := by rw [T.union]; exact h4
    exact h5.resolve_right fun h => h1 (subset_closure h)
  · refine h3 _ ?_
    rw [Metric.mem_ball, e, not_lt] at hk
    linarith [dist_triangle (d k) z (d n)]

theorem area_measurable : Measurable fun s : ST2.State => (s.2 : Measure ST3.Sphere) := P49.state_area_measurable

/-- **Almost every point of the area has small loops around it.** -/
theorem tight_ae (hT : S02.T1_1) (h9 : S08.P5_9) (hW : S43.WholePlane) (hM : S43.WholePlaneMobius) : ∀ᵐ y ∂S09.sphereSamplingLaw,
    ∀ᵐ p ∂(y.1.1.2 : Measure ST3.Sphere), ∀ m, Tight m (p, y.1.2) := by
  have hC := P1577.CLE4SphereLaw_of hW hM
  refine P705.sample_of_base (p := fun a => ∀ᵐ p ∂(a.1.2 : Measure ST3.Sphere), ∀ m, Tight m (p, a.2)) ?_
  have mT : MeasurableSet {q : ST3.Sphere × LoopCollection | ∀ m, Tight m q} := by
    rw [ofPred_forall]; exact .iInter tight_measurable
  let κ : Kernel (ST2.State × LoopCollection) ST3.Sphere := ⟨fun a => (a.1.2 : Measure ST3.Sphere), area_measurable.comp measurable_fst⟩
  have : IsMarkovKernel κ := ⟨fun a => (inferInstance : IsProbabilityMeasure (a.1.2 : Measure ST3.Sphere))⟩
  have hG : MeasurableSet {q : (ST2.State × LoopCollection) × ST3.Sphere | ∀ m, Tight m (q.2, q.1.2)}ᶜ :=
    ((measurable_snd.prodMk measurable_fst.snd : Measurable fun q : (ST2.State × LoopCollection) × ST3.Sphere => (q.2, q.1.2)) mT).compl
  have mS : MeasurableSet {a : ST2.State × LoopCollection | ∀ᵐ p ∂(a.1.2 : Measure ST3.Sphere), ∀ m, Tight m (p, a.2)} :=
    (Kernel.measurable_kernel_prodMk_left (κ := κ) hG) (measurableSet_singleton 0)
  refine (Measure.ae_prod_iff_ae_ae mS).2 ?_
  have hg := Measure.ae_ae_of_ae_prod (P705.base_of_sample (p := fun a => ∀ i : Occurrence a.2, (occurrenceLoop i).IsSimple ∧
    (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace) ((P705.good_sample hC h9).mono fun y hy i => ⟨(hy.2 i).1, (hy.2 i).2.1⟩))
  have ha := Measure.ae_ae_of_ae_prod (P705.base_of_sample (p := fun a => ∀ z, (a.1.2 : Measure ST3.Sphere) {z} = 0)
    ((P192.goodSphere_ae hT h9).mono fun y hy => hy.1.no_atoms))
  filter_upwards [hg, ha] with s h1 h2
  obtain ⟨Γ₀, h2⟩ := h2.exists
  have h3 : ∀ᵐ p ∂(s.2 : Measure ST3.Sphere), ∀ᵐ Γ ∂(cle4Law : Measure LoopCollection), ∀ m, Tight m (p, Γ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h2 pole)] with p hp
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe z =>
      filter_upwards [h1, ae_all_iff.2 fun m : ℕ => P1826.rings_ae hW hM z (2 * m + 1)] with Γ a b m
      exact tight_of_rings a (b m)
  exact Measure.ae_ae_comm (p := fun p Γ => ∀ m, Tight m (p, Γ)) mT |>.1 h3

/-- What it gives at a sphere whose loops are simple. -/
theorem small_side {Γ : LoopCollection} (hs : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple ∧
    (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace) {p : ST3.Sphere} (h : ∀ m, Tight m (p, Γ)) {U : Set ST3.Sphere} (hU : U ∈ 𝓝 p) :
    ∃ i : Occurrence Γ, p ∈ sideDomain (occurrenceLoop i) false ∧ closure (sideDomain (occurrenceLoop i) false) ⊆ U := by
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, pt z = p := by
    obtain ⟨-, -, n, ⟨z, -, hz⟩, -⟩ := h 0
    exact ⟨z, hz⟩
  have hc : Continuous (pt : ℂ → ST3.Sphere) := OnePoint.continuous_coe
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds hU)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < r / 2 by positivity)
  obtain ⟨i, h1, n, ⟨w, hw, hwz⟩, h3⟩ := h m
  obtain rfl : w = z := OnePoint.coe_injective hwz
  have T := P495.sideDomains_twoSides (hs i).1 (hs i).2
  refine ⟨i, h1, ?_⟩
  have key : sideDomain (occurrenceLoop i) false ⊆ pt '' Metric.closedBall (d n) (1 / ((m : ℝ) + 1)) := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => 
      refine absurd ?_ (disjoint_left.1 T.disj hq)
      exact mem_connectedComponentIn (hs i).2
    | coe q =>
      refine mem_image_of_mem _ ?_
      by_contra hn
      have ho : IsOpen ((pt : ℂ → ST3.Sphere) ⁻¹' sideDomain (occurrenceLoop i) false ∩ (Metric.closedBall (d n) (1 / ((m : ℝ) + 1)))ᶜ) :=
        (T.openA.preimage hc).inter Metric.isClosed_closedBall.isOpen_compl
      obtain ⟨_, ⟨h4, h5⟩, k, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).inter_open_nonempty _ ho ⟨q, hq, hn⟩
      exact disjoint_left.1 T.disj h4 (h3 k fun h6 => h5 (Metric.ball_subset_closedBall h6))
  refine (closure_minimal key ((isCompact_closedBall _ _).image hc).isClosed).trans ?_
  rintro _ ⟨q, hq, rfl⟩
  refine hb ?_
  rw [Metric.mem_ball] at hw ⊢
  rw [Metric.mem_closedBall] at hq
  linarith [dist_triangle_right q w (d n)]

end CriticalFK.P1769
#print axioms CriticalFK.P1769.tight_ae
#print axioms CriticalFK.P1769.small_side

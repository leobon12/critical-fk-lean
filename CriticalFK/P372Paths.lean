import CriticalFK.P02InternalLocal
import CriticalFK.S17StatementsRetests

/-! P372. In a local length metric with the Euclidean topology any two points of an open
connected set are joined inside by a curve of finite length. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P372
open S17

theorem internal_lt_top {O : Window} {d : P02.Distance O} (hd : P02.IsLocalLengthMetric d)
    {V : Set O} (hV : IsOpen V) (hc : IsPreconnected V) {x y : O} (hx : x ∈ V) (hy : y ∈ V) :
    P02.internalDistance d V x y < ∞ := by
  refine hc.induction₂ (fun x y => P02.internalDistance d V x y < ∞) ?_ ?_ ?_ hx hy
  · intro x hx
    obtain ⟨N, hN, -, hloc⟩ := P02.internalDistance_locally_eq d hd V hV x hx
    have h0 : d (x, x) < 1 := by rw [hd.metric.1]; exact one_pos
    have hball : {y : O | d (x, y) < 1} ∈ 𝓝 x :=
      (isOpen_lt (d.continuous.comp (continuous_const.prodMk continuous_id))
        continuous_const).mem_nhds h0
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [hN, hball] with y hy hy1
    rw [hloc x (mem_of_mem_nhds hN) y hy]
    exact lt_of_lt_of_le hy1 le_top
  · intro x y z _ _ _ h1 h2
    rw [P02.internalDistance_eq_library d hd] at h1 h2 ⊢
    exact lt_of_le_of_lt (@LQGMetric.MetricGeometry.internalEDist_triangle O
      (P02.metricSpace d hd).toPseudoEMetricSpace V x y z) (ENNReal.add_lt_top.2 ⟨h1, h2⟩)
  · intro x y _ _ h
    rw [P02.internalDistance_eq_library d hd] at h ⊢
    rwa [@LQGMetric.MetricGeometry.internalEDist_comm O
      (P02.metricSpace d hd).toPseudoEMetricSpace]

theorem exists_finite_curve {O : Window} {d : P02.Distance O} (hd : P02.IsLocalLengthMetric d)
    {V : Set O} (hV : IsOpen V) (hc : IsPreconnected V) {x y : O} (hx : x ∈ V) (hy : y ∈ V) :
    ∃ p : C(unitInterval, O), p 0 = x ∧ p 1 = y ∧ (∀ t, p t ∈ V) ∧ P02.curveLength d p < ∞ := by
  have h := internal_lt_top hd hV hc hx hy
  unfold P02.internalDistance at h
  simp only [iInf_lt_iff] at h
  obtain ⟨p, h0, h1, hp, hl⟩ := h
  exact ⟨p, h0, h1, hp, hl⟩

/-- A curve in an open tube follows the one-tube instruction strictly. -/
theorem strictlyFollows_oneTube {O : Window} {A B V : Set O} (hA : IsOpen A) (hB : IsOpen B)
    (hV : IsOpen V) {p : C(unitInterval, O)} (h0 : p 0 ∈ A) (h1 : p 1 ∈ B)
    (hp : ∀ t, p t ∈ V) : StrictlyFollows (oneTube A B V) p := by
  refine ⟨⟨fun i => ?_, fun _ => hV⟩, ?_⟩
  · fin_cases i
    · exact hA
    · exact hB
  obtain ⟨a, ha, hA'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hA.mem_nhds h0)
  obtain ⟨b, hb, hB'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hB.mem_nhds h1)
  obtain ⟨c, hc, hV'⟩ := (isCompact_range p.continuous).exists_cthickening_subset_open hV
    (range_subset_iff.2 hp)
  refine ⟨min a (min b c), lt_min ha (lt_min hb hc), ![0, 1], ?_, rfl, rfl, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    · exact (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hA'
    · exact (Metric.closedBall_subset_closedBall
        ((min_le_right _ _).trans (min_le_left _ _))).trans hB'
  · intro i s _
    refine ((Metric.closedBall_subset_closedBall
      ((min_le_right _ _).trans (min_le_right _ _))).trans ?_).trans hV'
    exact Metric.closedBall_subset_cthickening (mem_range_self s) c

theorem follows_oneTube {O : Window} {A B V : Set O} {p : C(unitInterval, O)}
    (h : Follows (oneTube A B V) p) : p 0 ∈ A ∧ p 1 ∈ B ∧ ∀ t, p t ∈ V := by
  obtain ⟨t, -, h0, h1, hp, hs⟩ := h
  refine ⟨?_, ?_, fun s => hs (⟨0, Nat.one_pos⟩ : Fin 1) s ?_⟩
  · have := hp 0; rwa [h0] at this
  · have := hp (Fin.last _); rwa [h1] at this
  · change s ∈ Icc (t 0) (t (Fin.last 1))
    exact ⟨h0.symm ▸ s.2.1, h1.symm ▸ s.2.2⟩

end CriticalFK.P372

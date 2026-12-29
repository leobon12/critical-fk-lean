import CriticalFK.P1977Rel
import CriticalFK.P1945Read

/-! P1977, part 8: **the charts which are conformal off their pole form a Borel set** (`meas_nice`), and the window `offPole q` is a Borel function of the chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open scoped ENNReal Classical
namespace CriticalFK.P1977
open S10 S11 P223 P227 P1854

/-- The disk map as a function on the plane. -/
def ev (f : SideMap) (z : ℂ) : Sph := f (closedRetraction z)
def co' (f : SideMap) (z : ℂ) : ℂ := value (ev f z)

theorem ret_cont : Continuous closedRetraction := by
  unfold closedRetraction
  refine Continuous.subtype_mk (Continuous.smul (Complex.continuous_ofReal.comp ?_) continuous_id) _
  exact Continuous.inv₀ (continuous_const.max continuous_norm) fun z => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem ev_cont : Continuous fun p : SideMap × ℂ => ev p.1 p.2 := by
  have : CompactSpace S07.ClosedDisk := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact continuous_eval.comp (continuous_fst.prodMk (ret_cont.comp continuous_snd))

theorem value_cont {x : Sph} (h : x ≠ pole) : ContinuousAt value x := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  rw [← OnePoint.isOpenEmbedding_coe.continuousAt_iff]
  exact continuousAt_id

theorem co_cont {f : SideMap} {z : ℂ} (h : ev f z ≠ pole) : ContinuousAt (fun p : SideMap × ℂ => co' p.1 p.2) (f, z) :=
  ContinuousAt.comp (g := value) (f := fun p : SideMap × ℂ => ev p.1 p.2) (value_cont h) ev_cont.continuousAt

/-- The maps which are holomorphic off the pole. -/
def Hol (f : SideMap) : Prop := ∀ z ∈ IGBlueprint.D, ev f z ≠ pole → DifferentiableAt ℂ (co' f) z

theorem hol_closed : IsClosed {f : SideMap | Hol f} := by
  refine isClosed_of_closure_subset fun f hf z hz hne => ?_
  have hN : (𝓝 f ⊓ 𝓟 {f : SideMap | Hol f}).NeBot := mem_closure_iff_clusterPt.1 hf
  have o : IsOpen {p : SideMap × ℂ | ev p.1 p.2 ≠ pole} := isOpen_ne.preimage ev_cont
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (o.mem_nhds (x := (f,z)) hne)
  obtain ⟨V', h1, h2, h3⟩ := mem_nhds_iff.1 (inter_mem hV (Metric.isOpen_ball.mem_nhds hz))
  have hd : ∀ᶠ g in 𝓝 f ⊓ 𝓟 {f : SideMap | Hol f}, DifferentiableOn ℂ (co' g) V' := by
    filter_upwards [mem_inf_of_left hU, mem_inf_of_right (mem_principal_self _)] with g h4 h5 w hw
    have h6 : ev g w ≠ pole := hUV (⟨h4, (h1 hw).1⟩ : (g,w) ∈ U ×ˢ V)
    exact (h5 w (h1 hw).2 h6).differentiableWithinAt
  have hl : TendstoLocallyUniformlyOn co' (co' f) (𝓝 f ⊓ 𝓟 {f : SideMap | Hol f}) V' := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε w hw
    have hfw : ev f w ≠ pole := hUV (⟨mem_of_mem_nhds hU, (h1 hw).1⟩ : (f,w) ∈ U ×ˢ V)
    have h6 := (co_cont hfw).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 h6
    refine ⟨B, mem_nhdsWithin_of_mem_nhds hB, ?_⟩
    filter_upwards [mem_inf_of_left hA] with g hg y hy
    have h7 : dist (co' g y) (co' f w) < ε / 2 := hAB (⟨hg, hy⟩ : (g,y) ∈ A ×ˢ B)
    have h8 : dist (co' f y) (co' f w) < ε / 2 := hAB (⟨mem_of_mem_nhds hA, hy⟩ : (f,y) ∈ A ×ˢ B)
    linarith [dist_triangle_right (co' f y) (co' g y) (co' f w)]
  exact (hl.differentiableOn hd h2).differentiableAt (h2.mem_nhds h3)

/-- A point of the open set O goes to the pole. -/
theorem hit_meas {O : Set S07.ClosedDisk} (hO : IsOpen O) : MeasurableSet {f : SideMap | ∃ z ∈ O, f z = pole} := by
  have : CompactSpace S07.ClosedDisk := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨F, hF, -, e, -⟩ := hO.exists_iUnion_isClosed
  have e2 : {f : SideMap | ∃ z ∈ O, f z = pole} = ⋃ n, Prod.fst '' {p : SideMap × S07.ClosedDisk | p.2 ∈ F n ∧ p.1 p.2 = pole} := by
    ext f
    simp only [mem_iUnion]
    constructor
    · rintro ⟨z, hz, h⟩
      rw [← e, mem_iUnion] at hz
      obtain ⟨n, hn⟩ := hz
      exact ⟨n, (f,z), ⟨hn, h⟩, rfl⟩
    · rintro ⟨n, ⟨g, z⟩, ⟨hn, h⟩, rfl⟩
      exact ⟨z, e ▸ mem_iUnion.2 ⟨n, hn⟩, h⟩
  rw [e2]
  refine .iUnion fun n => (isClosedMap_fst_of_compactSpace _ ?_).measurableSet
  exact ((hF n).preimage continuous_snd).inter (isClosed_singleton.preimage continuous_eval)

theorem inj_meas : MeasurableSet {f : SideMap | Function.Injective f} := by
  have : CompactSpace S07.ClosedDisk := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have e2 : {f : SideMap | Function.Injective f}ᶜ = ⋃ n : ℕ, Prod.fst '' {p : SideMap × (S07.ClosedDisk × S07.ClosedDisk) |
      1 / ((n : ℝ) + 1) ≤ dist p.2.1 p.2.2 ∧ p.1 p.2.1 = p.1 p.2.2} := by
    ext f
    simp only [mem_iUnion]
    constructor
    · intro h
      have h : ¬Function.Injective f := h
      simp only [Function.Injective, not_forall] at h
      obtain ⟨a, b, hab, hne⟩ := h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      exact ⟨n, (f,(a,b)), ⟨hn.le, hab⟩, rfl⟩
    · rintro ⟨n, ⟨g, a, b⟩, ⟨hn, h⟩, rfl⟩ hi
      have hn : 1 / ((n : ℝ) + 1) ≤ dist a b := hn
      have hab : a = b := hi h
      rw [hab, dist_self] at hn
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [← MeasurableSet.compl_iff, e2]
  refine .iUnion fun n => (isClosedMap_fst_of_compactSpace _ ?_).measurableSet
  refine IsClosed.inter (isClosed_le continuous_const (continuous_snd.fst.dist continuous_snd.snd)) (isClosed_eq ?_ ?_)
  · exact continuous_eval.comp (continuous_fst.prodMk continuous_snd.fst)
  · exact continuous_eval.comp (continuous_fst.prodMk continuous_snd.snd)

/-- A chart which is conformal off its pole. -/
def Nice (q : QuantumChart) : Prop := Hol q.chart ∧ Function.Injective q.chart

theorem measurable_chart : Measurable QuantumChart.chart := by
  have h : Measurable fun q : QuantumChart => (q.disk, q.chart) := comap_measurable _
  exact h.snd

theorem meas_nice : MeasurableSet {q : QuantumChart | Nice q} := measurable_chart (hol_closed.measurableSet.inter inj_meas)

theorem ret_id {z : ℂ} (hz : z ∈ closure IGBlueprint.D) : ∃ h, closedRetraction z = ⟨z, h⟩ := by
  rw [P212.closure_D] at hz
  exact ⟨hz, closedRetraction_of_mem ⟨z, hz⟩⟩

theorem nice_of {q : QuantumChart} {D : Window} (h : Fits q D) : Nice q := by
  refine ⟨fun z hz hne => h.coord_diff hz hne, fun a b hab => ?_⟩
  have ha : (a : ℂ) ∈ closure IGBlueprint.D := by rw [P212.closure_D]; exact a.2
  have hb : (b : ℂ) ∈ closure IGBlueprint.D := by rw [P212.closure_D]; exact b.2
  refine Subtype.ext (h.2 ha hb ?_)
  show q.chart (closedRetraction a) = q.chart (closedRetraction b)
  rw [closedRetraction_of_mem a, closedRetraction_of_mem b, hab]

theorem conf_of {q : QuantumChart} (h : Nice q) : Conf q.coord (offPole q) ⊤ := by
  refine ⟨fun z hz => (h.1 z (mem_off.1 hz).1 (mem_off.1 hz).2).differentiableWithinAt, fun a ha b hb e => ?_, fun _ _ => trivial⟩
  rw [mem_off] at ha hb
  have e2 : q.embed a = q.embed b := by
    have h1 := Lib.N17_2Chart.pt_value ha.2
    have h2 := Lib.N17_2Chart.pt_value hb.2
    rw [← h1, ← h2]; exact congrArg pt e
  obtain ⟨a1, a2⟩ := ret_id (subset_closure ha.1)
  obtain ⟨b1, b2⟩ := ret_id (subset_closure hb.1)
  have e3 := h.2 e2
  rw [a2, b2] at e3
  exact congrArg Subtype.val e3

theorem measurable_offPole : Measurable offPole := by
  refine P201.meas_win_iff fun n => ?_
  have hO : IsOpen {z : S07.ClosedDisk | (z : ℂ) ∈ (P201.bl n : Set ℂ)} := (P201.bl n).isOpen.preimage continuous_subtype_val
  have e : {q : QuantumChart | (P201.bl n : Set ℂ) ⊆ points (offPole q)} =
      {q | (P201.bl n : Set ℂ) ⊆ IGBlueprint.D ∧ q.chart ∉ {f : SideMap | ∃ z ∈ {z : S07.ClosedDisk | (z : ℂ) ∈ (P201.bl n : Set ℂ)}, f z = pole}} := by
    ext q
    constructor
    · refine fun h => ⟨fun z hz => (mem_off.1 (h hz)).1, ?_⟩
      rintro ⟨z, hz, e⟩
      refine (mem_off.1 (h hz)).2 ?_
      show q.chart (closedRetraction z) = pole
      rw [closedRetraction_of_mem z]; exact e
    · rintro ⟨h1, h2⟩ z hz
      refine mem_off.2 ⟨h1 hz, fun e => h2 ?_⟩
      obtain ⟨a1, a2⟩ := ret_id (subset_closure (h1 hz))
      refine ⟨⟨z, a1⟩, hz, ?_⟩
      rw [← a2]; exact e
  rw [e]
  exact (MeasurableSet.const _).inter (measurable_chart (hit_meas hO).compl)

end CriticalFK.P1977

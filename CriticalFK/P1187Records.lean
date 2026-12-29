import CriticalFK.P1072Records
import CriticalFK.P1129Rigidity
import CriticalFK.P1131
import CriticalFK.P1019Rigidity
import CriticalFK.P1132Geom

/-! P1187: the scalar laws of the intersection record; two nested records have the
same mean on the intersection; geometry of the active cells. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1187
open S10 P801 P1074

/-- Active cells are simply connected bounded windows inside the root. -/
theorem ae_node_geometry (hF : S43.U6_1a) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} (hU : S43.BoundedDisk U) {c : ℝ} {h : Ω → Fld U} {T : Ω → Hierarchy}
    (hp : HasFullGibbsLaw P U c h T) :
    ∀ᵐ ω ∂P, ∀ s, (T ω).active s →
      nodeWindow (T ω) s ≤ U ∧ IsSimplyConnected (points (nodeWindow (T ω) s)) := by
  have hd := P38.s43_ae_node_boundedDisk hF hU c
  rw [← P1019.fullGibbs_field_law hF hp] at hd
  filter_upwards [P1019.ae_fullGibbs_sample hF hp, ae_of_ae_map hp.1.aemeasurable hd]
    with ω ht hd s hs
  rw [ht] at hs ⊢
  have hs' : P38.ActiveNode U c (h ω) s := by
    simpa only [diskHierarchy, Hierarchy.active, decide_eq_true_eq, P38.s43_activeNode] using hs
  have e : nodeWindow (diskHierarchy U c (h ω)) s = (P38.nodeState U c (h ω) s).1 := by
    change (S43.nodeState U c (h ω) s).1 = _
    rw [P38.s43_nodeState]
  rw [e]
  refine ⟨?_, P1132.simply (hd s hs').1⟩
  clear hs hs' e
  induction s with
  | nil => exact le_rfl
  | cons i s ih => exact (P202.cell_le' _ _ _).trans ih

theorem simply_component {W : Window} (h : IsSimplyConnected (points W)) :
    ∀ y ∈ points W, IsSimplyConnected (connectedComponentIn (points W) y) := by
  intro y hy
  rwa [h.isPathConnected.isConnected.isPreconnected.connectedComponentIn hy]

variable {Ω : Type} {flags flags' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {U V O : Window} {h : Ω → Fld U} {k : Ω → Fld V}
  {T R : Ω → Hierarchy} {G : Set Ω} {s t : Address} {g : Ω → Fld U} {v : Ω → ℂ → ℝ}

/-- The variance of a test in the intersection, for all samples. -/
def iv (T R : Ω → Hierarchy) (s t : Address) (φ : Test U) (ω : Ω) : ℝ :=
  P201.gv (points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t ⊓ U)) φ

/-- The event on which the test lies in the intersection. -/
def testEvent (O : Window) (G : Set Ω) (T R : Ω → Hierarchy) (s t : Address)
    (φ : Test U) : Set Ω :=
  cellEvent O G T R s t ∩ {ω | tsupport φ ⊆ points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t)}

theorem iv_nonneg (hU : Bornology.IsBounded (points U)) (φ : Test U) (ω : Ω) :
    0 ≤ iv T R s t φ ω := P201.gv_nonneg hU inf_le_right φ

theorem iv_eq (hOU : O ≤ U) {φ : Test U} {ω : Ω} (hω : ω ∈ cellEvent O G T R s t) :
    iv T R s t φ ω = greenCov (points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t)) φ φ := by
  rw [iv, inf_eq_left.2 (inf_le_left.trans (hω.2.2.2.1.trans hOU))]; rfl

theorem measurable_iv (hU : Bornology.IsBounded (points U)) (φ : Test U) :
    Measurable[jointCellRecord flags U V h k T R s t] (iv T R s t φ) :=
  (P201.meas_gv hU φ).comp (P1072.jointWindow_measurable flags U V h k T R s t)

theorem measurableSet_testEvent (hr : IntersectionRecord flags P U V O h k T R G s t g v)
    (φ : Test U) :
    MeasurableSet[jointCellRecord flags U V h k T R s t] (testEvent O G T R s t φ) :=
  hr.1.success.inter (hr.1.om
    (Lib.N2_3.measurableSet_subset_window φ.hasCompactSupport.isCompact))

theorem record_scalar (hU : Bornology.IsBounded (points U)) (hOU : O ≤ U)
    (hr : IntersectionRecord flags P U V O h k T R G s t g v) (φ : Test U) :
    ScalarLawOn (jointCellRecord flags U V h k T R s t) P (testEvent O G T R s t φ)
      (fun ω => h ω φ) (fun ω => g ω φ) (iv T R s t φ) :=
  P1131.scalarLaw_of_record (LQGMetric.zbAdmissible_of_isBounded hU) hr.1 inter_subset_left φ
    (ae_of_all _ fun _ hω => (iv_eq hOU hω.1).symm)

/-- Nested records of the same intersection have the same harmonic mean. -/
theorem record_unique (hle : flags ≤ flags')
    (hU : Bornology.IsBounded (points U)) (hOU : O ≤ U)
    (hr : IntersectionRecord flags P U V O h k T R G s t g v) {g' : Ω → Fld U} {v' : Ω → ℂ → ℝ}
    (hr' : IntersectionRecord flags' P U V O h k T R G s t g' v') :
    ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
      ∀ z ∈ points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t), v ω z = v' ω z := by
  have hJ : jointCellRecord flags U V h k T R s t ≤ jointCellRecord flags' U V h k T R s t :=
    sup_le_sup_right (sup_le_sup_right hle _) _
  have hm : ∀ φ : Test U, ∀ᵐ ω ∂P, ω ∈ testEvent O G T R s t φ → g ω φ = g' ω φ := by
    intro φ
    have e := LQGMetric.measurable_distOn_apply (U := U) φ
    exact P1129.Gap2_of Ω _ _ P hJ hr'.1.le _ _ _ _ _ _ _ (measurableSet_testEvent hr φ)
      (measurableSet_testEvent hr' φ) subset_rfl (e.comp hr.1.hm) (e.comp hr.1.hm)
      (e.comp hr.1.gm) (e.comp hr'.1.gm) (measurable_iv hU φ)
      (ae_of_all _ fun ω _ => iv_nonneg hU φ ω) (record_scalar hU hOU hr φ)
      (record_scalar hU hOU hr' φ) (ae_of_all _ fun _ _ => rfl)
  filter_upwards [hr.2, hr'.2, ae_all_iff.2 fun i => ae_all_iff.2 fun n => hm (probe U i n)]
    with ω h1 h2 h3 hω z hz
  obtain ⟨a1, a2⟩ := h1 hω
  obtain ⟨b1, b2⟩ := h2 hω
  have hWU : nodeWindow (T ω) s ⊓ nodeWindow (R ω) t ≤ U :=
    inf_le_left.trans (hω.2.2.2.1.trans hOU)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t).isOpen z hz
  have hrat : ∀ i, rationalPoint i ∈ points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) →
      v ω (rationalPoint i) = v' ω (rationalPoint i) := by
    intro i hi
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t).isOpen _ hi
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    have hB := (Metric.closedBall_subset_ball hn).trans hball
    have hs := (probe_support i n (hB.trans hWU)).trans hB
    rw [← probe_reads hWU a1 i n hB, ← probe_reads hWU b1 i n hB, ← a2 _ hs, ← b2 _ hs]
    exact h3 i n ⟨hω, hs⟩
  by_contra hne
  have hc := (a1 z hz).1.continuousAt.sub (b1 z hz).1.continuousAt
  have hn := (hc.eventually (isOpen_compl_singleton.mem_nhds
    (show v ω z - v' ω z ∈ ({0} : Set ℝ)ᶜ from sub_ne_zero.2 hne))).and
      ((nodeWindow (T ω) s ⊓ nodeWindow (R ω) t).isOpen.mem_nhds hz)
  obtain ⟨r, hrpos, hball⟩ := Metric.eventually_nhds_iff_ball.1 hn
  obtain ⟨i, hi⟩ := P202.denseRange_rationalPoint.exists_mem_open
    Metric.isOpen_ball ⟨z, Metric.mem_ball_self hrpos⟩
  exact (hball _ hi).1 (sub_eq_zero.2 (hrat i (hball _ hi).2))

end CriticalFK.P1187

import CriticalFK.P209Single
import CriticalFK.P202Dirichlet
import CriticalFK.P202Cells
import CriticalFK.P202CarpetMeas

/-! P202: a measurable version of the side window of a wall, and rational neighbourhoods. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P202
open S10

/-- The first rational point on a side; zero if there is none. -/
def firstPt (s : Side) (W : Wall) : ℕ → Prop := fun n =>
  pt (rationalPoint n) ∈ W.side s ∨ ∀ m, pt (rationalPoint m) ∉ W.side s

theorem firstPt_ex (s : Side) (W : Wall) : ∃ n, firstPt s W n := by
  by_cases h : ∃ n, pt (rationalPoint n) ∈ W.side s
  · exact h.imp fun n hn => Or.inl hn
  · exact ⟨0, Or.inr (not_exists.1 h)⟩

theorem measurableSet_none (s : Side) : MeasurableSet {W : Wall | ∀ m, pt (rationalPoint m) ∉ W.side s} := by
  have e : {W : Wall | ∀ m, pt (rationalPoint m) ∉ W.side s} = ⋂ m, {W : Wall | pt (rationalPoint m) ∈ W.side s}ᶜ := by
    ext W; rw [mem_iInter]; exact Iff.rfl
  rw [e]
  exact MeasurableSet.iInter fun m => (P209.measurableSet_side _ s).compl

/-- The first rational point. -/
def fpt (s : Side) (W : Wall) : ℂ := rationalPoint (Nat.find (firstPt_ex s W))

theorem fpt_mem {s : Side} {W : Wall} (h : ¬ ∀ m, pt (rationalPoint m) ∉ W.side s) : pt (fpt s W) ∈ W.side s :=
  (Nat.find_spec (firstPt_ex s W)).resolve_right h

theorem measurable_fpt (s : Side) : Measurable (fpt s) := by
  have h1 : Measurable fun W : Wall => Nat.find (firstPt_ex s W) :=
    measurable_find (firstPt_ex s) fun k => (P209.measurableSet_side _ s).union (measurableSet_none s)
  exact (measurable_of_countable rationalPoint).comp h1

theorem measurable_cw {f : Wall → ℂ} (hf : Measurable f) : Measurable fun W : Wall => P39.componentWindow W.loop (f W) := by
  have h3 : Measurable fun W : Wall => (W.loop, f W) := P209.measurable_loop.prodMk hf
  exact Measurable.comp (g := fun p : ST3.Loop × ℂ => P39.componentWindow p.1 p.2)
    (f := fun W : Wall => (W.loop, f W)) P39.component_measurable h3

/-- The measurable side window. -/
def sw (s : Side) (W : Wall) : Window :=
  if ∀ m, pt (rationalPoint m) ∉ W.side s then ⊥ else P39.componentWindow W.loop (fpt s W)

theorem measurable_sw (s : Side) : Measurable (sw s) :=
  Measurable.ite (measurableSet_none s) measurable_const (measurable_cw (measurable_fpt s))

theorem points_component (W : Wall) (q : ℂ) :
    points (P39.componentWindow W.loop q) = pt ⁻¹' connectedComponentIn W.loop.traceᶜ (pt q) :=
  (P209.comp_plane (P209.isClosed_trace _) q).symm

theorem component_side {W : Wall} {s : Side} {x : Sph} (hx : x ∈ W.side s) :
    connectedComponentIn W.loop.traceᶜ x ⊆ W.side s := by
  cases s with
  | left =>
    have h : W.left = connectedComponentIn W.loop.traceᶜ x := connectedComponentIn_eq hx
    exact h.symm.subset
  | right =>
    intro y hy
    refine ⟨connectedComponentIn_subset _ _ hy, fun hl => hx.2 ?_⟩
    have h1 : W.left = connectedComponentIn W.loop.traceᶜ y := connectedComponentIn_eq hl
    have h2 := connectedComponentIn_eq hy
    show x ∈ W.left
    rw [h1, ← h2]
    exact mem_connectedComponentIn hx.1

theorem sw_le (s : Side) (W : Wall) : points (sw s W) ⊆ points (sideWindow W s) := by
  unfold sw
  split_ifs with h
  · exact empty_subset _
  · have h1 := fpt_mem h
    refine interior_maximal ?_ (P39.componentWindow W.loop _).isOpen
    show points _ ⊆ _
    rw [points_component]
    exact preimage_mono (component_side h1)

theorem sideWindow_nonempty {W : Wall} (hW : W.Valid) (s : Side) : (points (sideWindow W s)).Nonempty := by
  obtain ⟨B, hB, -⟩ := P209.side_twoSides hW s
  rw [P209.points_sideWindow hW s]
  obtain ⟨x, hx⟩ := hB.connA.nonempty
  cases x using OnePoint.rec with
  | infty =>
    obtain ⟨n, hn⟩ := P209.exists_far hB.openA hx
    exact ⟨(n : ℂ), hn (by show (n : ℝ) ≤ ‖(n : ℂ)‖; simp)⟩
  | coe z => exact ⟨z, hx⟩

theorem sw_eq {W : Wall} (hW : W.Valid) (s : Side) : sw s W = sideWindow W s := by
  have h : ¬ ∀ m, pt (rationalPoint m) ∉ W.side s := by
    obtain ⟨m, hm⟩ := denseRange_rationalPoint.exists_mem_open (sideWindow W s).isOpen (sideWindow_nonempty hW s)
    refine fun hn => hn m ?_
    have h2 : rationalPoint m ∈ points (sideWindow W s) := hm
    rwa [P209.points_sideWindow hW s] at h2
  unfold sw
  rw [ite_eq_right h]
  exact (P209.sideWindow_eq hW (fpt_mem h)).symm

/-- Finite unions of rational balls. -/
def fb (F : Finset (ℕ × ℕ)) : Window :=
  ⟨⋃ i ∈ F, qBall i, isOpen_biUnion fun _ _ => isOpen_ball⟩

def kb (F : Finset (ℕ × ℕ)) : Set ℂ := ⋃ i ∈ F, closedBall (rationalPoint i.1) (1 / ((i.2 : ℝ) + 1))

theorem isCompact_kb (F : Finset (ℕ × ℕ)) : IsCompact (kb F) :=
  F.isCompact_biUnion fun _ _ => isCompact_closedBall _ _

theorem fb_sub_kb (F : Finset (ℕ × ℕ)) : points (fb F) ⊆ kb F :=
  iUnion₂_mono fun _ _ => ball_subset_closedBall

theorem isBounded_fb (F : Finset (ℕ × ℕ)) : Bornology.IsBounded (points (fb F)) :=
  (isCompact_kb F).isBounded.subset (fb_sub_kb F)

/-- A rational neighbourhood between a compact and an open set. -/
theorem exists_fb {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ F, K ⊆ points (fb F) ∧ kb F ⊆ O := by
  have h1 : ∀ z ∈ K, ∃ i, z ∈ qBall i ∧ closedBall (rationalPoint i.1) (1 / ((i.2 : ℝ) + 1)) ⊆ O := by
    intro z hz
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO z (hKO hz)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨n, hn⟩ := denseRange_rationalPoint.exists_mem_open (isOpen_ball (x := z) (ε := 1 / ((k : ℝ) + 1)))
      ⟨z, mem_ball_self Nat.one_div_pos_of_nat⟩
    refine ⟨(n, k), by rw [qBall, mem_ball, dist_comm]; exact hn, fun w hw => hb ?_⟩
    have h1 : dist w (rationalPoint n) ≤ 1 / ((k : ℝ) + 1) := hw
    have h2 : dist (rationalPoint n) z < 1 / ((k : ℝ) + 1) := hn
    rw [mem_ball]
    linarith [dist_triangle w (rationalPoint n) z]
  let S : Set (ℕ × ℕ) := {i | closedBall (rationalPoint i.1) (1 / ((i.2 : ℝ) + 1)) ⊆ O}
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : S => qBall i.1) (fun _ => isOpen_ball) fun z hz => by
    obtain ⟨i, hi, hiO⟩ := h1 z hz
    exact mem_iUnion.2 ⟨⟨i, hiO⟩, hi⟩
  refine ⟨t.image Subtype.val, fun z hz => ?_, ?_⟩
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
    exact mem_iUnion₂.2 ⟨i.1, Finset.mem_image_of_mem _ hi, hzi⟩
  · refine iUnion₂_subset fun i hi => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi
    exact j.2

theorem measurableSet_sub_sw (s : Side) {K : Set ℂ} (hK : IsCompact K) : MeasurableSet {W : Wall | K ⊆ points (sw s W)} :=
  measurable_sw s (MoT.S05M2.meas_sub hK)

theorem measurable_green_sw (s : Side) (φ : ℂ → ℝ) : Measurable fun W : Wall => greenCov (points (sw s W)) φ φ :=
  Lib.N21_2Fin.measurable_greenCov_open (fun W => (sw s W).isOpen) (fun _ hK => measurableSet_sub_sw s hK) φ φ

theorem measurable_datum (s : Side) : Measurable fun W : Wall => W.datum s := by
  have h : Measurable fun k : ℤ => sideHeight (integerHeight k) s := measurable_of_countable _
  exact h.comp P209.measurable_level

/-- The sides of a wall which avoids infinity are conformal disks. -/
theorem side_dirichlet {W : Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) (s : Side) :
    IsDirichletDomain (sideWindow W s) := by
  obtain ⟨z, hz⟩ := sideWindow_nonempty hW s
  rw [P209.points_sideWindow hW s] at hz
  rw [P209.sideWindow_eq hW hz]
  obtain ⟨B, hB, -⟩ := P209.side_twoSides hW s
  obtain ⟨η, hη, -⟩ := id hW.1
  have hc : IsConnected W.loop.trace := by
    rw [← hη, ST3.trace_loopOf]
    exact isConnected_range η.continuous
  refine dirichlet_of_component (P209.isClosed_trace _) hc (P209.simple_trace_nontrivial hW.1)
    (K := pt ⁻¹' W.loop.trace) (z0 := z) (fun _ => Iff.rfl) (fun h => ?_) ?_ (Or.inr hp)
  · exact hB.disjA.le_bot ⟨hz, h⟩
  · rw [points_component]
    exact P209.comp_plane (P209.isClosed_trace _) z

end CriticalFK.P202

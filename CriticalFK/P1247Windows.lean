import CriticalFK.P1247Defs
import CriticalFK.P1150Stable
import CriticalFK.P205Level

/-! P1247: small lemmas for the transfer: closures in the plane and on the sphere, tests off a
window, measurability of "the closure of a window lies in a window", directed unions. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1247
open S10 P801

theorem closure_plane (A : Set ST3.Sphere) : closure (pt ⁻¹' A) = pt ⁻¹' closure A :=
  (P209.hcoe.isOpenMap.preimage_closure_eq_closure_preimage P209.hcoe.continuous A).symm

/-- Off the pole a closure on the sphere is read in the plane. -/
theorem closure_sub_iff {A B : Set ST3.Sphere} (hp : pole ∉ closure A) :
    closure A ⊆ B ↔ closure (pt ⁻¹' A) ⊆ pt ⁻¹' B := by
  rw [closure_plane]
  refine ⟨fun h => preimage_mono h, fun h x hx => ?_⟩
  induction x using OnePoint.rec with
  | infty => exact (hp hx).elim
  | coe z => exact h (show z ∈ pt ⁻¹' closure A from hx)

theorem bounded_of_pole {A : Set ST3.Sphere} (hp : pole ∉ closure A) :
    IsCompact (closure (pt ⁻¹' A)) := by
  obtain ⟨n, hn⟩ := P209.exists_far isClosed_closure.isOpen_compl hp
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := n) |>.subset fun z hz => ?_)
  rw [closure_plane] at hz
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hn (show z ∈ {w : ℂ | (n : ℝ) ≤ ‖w‖} from (not_le.1 h).le) hz

/-- Points of `D` at distance more than `1/(n+1)` from the complement. -/
def inner (D : Window) (n : ℕ) : Window :=
  ⟨{z | (1 : ℝ≥0∞) / (n + 1) < Metric.infEDist z (points D)ᶜ},
    isOpen_lt continuous_const Metric.continuous_infEDist⟩

theorem closure_inner (D : Window) (n : ℕ) : closure (points (inner D n)) ⊆ points D := by
  have h1 : closure (points (inner D n)) ⊆
      {z | (1 : ℝ≥0∞) / (n + 1) ≤ Metric.infEDist z (points D)ᶜ} :=
    closure_minimal (fun z hz => le_of_lt (show (1 : ℝ≥0∞) / (n + 1) < _ from hz))
      (isClosed_le continuous_const Metric.continuous_infEDist)
  intro z hz
  by_contra hn
  have h2 := h1 hz
  rw [mem_ofPred_eq, Metric.infEDist_zero_of_mem (show z ∈ (points D)ᶜ from hn)] at h2
  exact (ENNReal.div_pos one_ne_zero (by finiteness)).not_ge h2

theorem exists_inner {D : Window} {C : Set ℂ} (hC : IsCompact C) (h : C ⊆ points D) :
    ∃ n, C ⊆ points (inner D n) := by
  have hcl : IsClosed (points D)ᶜ := D.isOpen.isClosed_compl
  refine hC.elim_directed_cover (fun n => points (inner D n)) (fun n => (inner D n).isOpen)
    (fun z hz => ?_) (directed_of_isDirected_le fun m n hmn z hz => ?_)
  · have hpos : 0 < Metric.infEDist z (points D)ᶜ := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      have := Metric.mem_closure_iff_infEDist_zero.2 h0
      rw [hcl.closure_eq] at this
      exact this (h hz)
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
    refine mem_iUnion.2 ⟨n, lt_of_le_of_lt ?_ hn⟩
    rw [one_div]
    exact ENNReal.inv_le_inv.2 (le_self_add)
  · refine lt_of_le_of_lt ?_ (show (1 : ℝ≥0∞) / (m + 1) < _ from hz)
    rw [one_div, one_div]
    exact ENNReal.inv_le_inv.2 (by gcongr)

theorem measurable_closure_sub (D : Window) :
    MeasurableSet {W : Window | Bornology.IsBounded (points W) ∧
      closure (points W) ⊆ points D} := by
  let B : ℕ → Window := fun m => ⟨Metric.ball 0 m, Metric.isOpen_ball⟩
  have he : {W : Window | Bornology.IsBounded (points W) ∧ closure (points W) ⊆ points D} =
      ⋃ m, ⋃ n, {W : Window | W ≤ B m} ∩ {W : Window | W ≤ inner D n} := by
    ext W
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨r, hr⟩ := h1.subset_ball 0
      obtain ⟨m, hm⟩ := exists_nat_ge r
      obtain ⟨n, hn⟩ := exists_inner h1.isCompact_closure h2
      exact ⟨m, n, hr.trans (Metric.ball_subset_ball hm), subset_closure.trans hn⟩
    · rintro ⟨m, n, h1, h2⟩
      exact ⟨Metric.isBounded_ball.subset h1, (closure_mono h2).trans (closure_inner D n)⟩
  rw [he]
  exact .iUnion fun m => .iUnion fun n =>
    (Lib.N25_1.measurableSet_le_window _).inter (Lib.N25_1.measurableSet_le_window _)

/-- Almost everywhere directed unions. -/
theorem measure_iUnion_ae {X ι : Type*} [MeasurableSpace X] [Countable ι] {μ : Measure X}
    {s t : ι → Set X} (h : ∀ i, s i =ᵐ[μ] t i) (hd : Directed (· ⊆ ·) t) :
    μ (⋃ i, s i) = ⨆ i, μ (s i) := by
  rw [measure_congr (Filter.EventuallyEqSet.countable_iUnion h), hd.measure_iUnion]
  exact iSup_congr fun i => (measure_congr (h i)).symm

/-- Two lifts of one field, and their traces. -/
theorem lifts_shift {J : AuxiliaryField} {m K : PlaneField} (hm : IsRealLift J m)
    (hK : IsRealLift J K) : ∃ j : ℤ, m = shift K ((j : ℝ) * commonPeriod) :=
  Lib.N21_2.reduce_eq_iff.1 (hK.trans hm.symm)

theorem trace_side {W : S10.Wall} (hW : W.Valid) {s : Side} {K : PlaneField} {c : ℝ}
    (h : AngularTrace K (sideChart W s) c) (d : ℝ) :
    AngularTrace (shift K d) (sideChart W s) (c + d) :=
  P205.trace_shift (P205.sideChart_spec hW s).1 h d

theorem shift_back (K : PlaneField) (d : ℝ) : shift (shift K d) (-d) = K := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [Lib.N21_2.shift_apply, Lib.N21_2.shift_apply]; ring

end CriticalFK.P1247

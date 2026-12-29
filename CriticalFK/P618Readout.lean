import CriticalFK.P618Step
import CriticalFK.P38PointBranch
import CriticalFK.P170Chain

/-! P618: sums over the loops around 0 of the nested collection of a disk are sums over the cells around 0. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P618
open S10 P38
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-- Domain number `m` around 0. -/
abbrev dm (U : Window) (c : ℝ) (k : Fld U) (m : ℕ) : Window := (pointState U c k 0 m).1

theorem state_one (U : Window) (c : ℝ) (k : Fld U) : pointState U c k 0 1 =
    (cell U (rootLayer U c k) (cellIndexAt U (rootLayer U c k) 0), (rootLayer U c k).label (cellIndexAt U (rootLayer U c k) 0)) := by
  show nodeState U c k [cellIndexAt U (nodeLayer U c k []) 0] = _
  have : nodeLayer U c k [] = rootLayer U c k := by
    unfold nodeLayer nodeState rootLayer; simp only [P202.restrict_self]
  rw [this, nodeState_singleton]

/-- The sum along the branch of 0. -/
theorem Z_path (g : Window → ℝ≥0∞) : ∀ (N : ℕ) (U : Window) (c : ℝ) (k : Fld U), (∀ m, (0 : ℂ) ∈ points (dm U c k m)) →
    Z g N U c k = ∑ m ∈ Finset.range N, g (dm U c k (m + 1))
  | 0, U, c, k, _ => by simp [Z]
  | N + 1, U, c, k, hv => by
    have h1 := hv 1
    unfold dm at h1
    rw [state_one] at h1
    have hadd : ∀ m, pointState U c k 0 (m + 1) = pointState (cell U (rootLayer U c k) (cellIndexAt U (rootLayer U c k) 0))
        ((rootLayer U c k).label (cellIndexAt U (rootLayer U c k) 0))
        (restrictField (cell U (rootLayer U c k) (cellIndexAt U (rootLayer U c k) 0)) k) 0 m := fun m => by
      rw [pointState_add, state_one]
    rw [Z, step_eq _ h1, Z_path g N _ _ _ (fun m => by have := hv (m + 1); unfold dm at this ⊢; rwa [hadd] at this),
      Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      unfold dm; rw [hadd (m + 1)]
    · unfold dm cst; rw [zero_add, state_one]

/-- Sum over the loops around 0. -/
def Sm (g : Loop → ℝ≥0∞) (Γ : LoopCollection) : ℝ≥0∞ :=
  ∑' i : Occurrence Γ, {L : Loop | S08.surroundsZero L}.indicator g (occurrenceLoop i)

theorem measurable_Sm {g : Loop → ℝ≥0∞} (hg : Measurable g) : Measurable (Sm g) :=
  P170.measurable_sum (hg.indicator P170.measurableSet_surrounds)

/-- `L` is the boundary of the domain `W` around 0. -/
structure Rel (L : Loop) (W : Window) : Prop where
  simple : L.IsSimple
  bdd : Bornology.IsBounded (points W)
  conn : IsConnected (points W)
  trace : L.trace = frontier (onSphere W)
  zero : (0 : ℂ) ∈ points W

theorem Rel.log {L : Loop} {W : Window} (h : Rel L W) : S08.logRadius L = lcr W := logRadius_eq h.simple h.bdd h.conn h.trace h.zero

/-- The loops around 0 are the boundaries of the domains `1, 2, ...` around 0. -/
theorem Sm_eq {U : Window} (hU : Bornology.IsBounded (points U)) {c : ℝ} {k : Fld U} {Γ : LoopCollection}
    (hΓ : S43.IsNestedReadout U c k Γ)
    (hv : ∀ m, ActiveNode U c k (pointAddress U c k 0 m) ∧ (0 : ℂ) ∈ points (dm U c k m)) (g : Loop → ℝ≥0∞) :
    ∃ l : ℕ → Loop, (∀ m, Rel (l m) (dm U c k (m + 1))) ∧ Sm g Γ = ∑' m, g (l m) := by
  rw [s43_readout_iff] at hΓ
  obtain ⟨⟨e, he⟩, hsimp⟩ := hΓ
  have hbd : ∀ s, Bornology.IsBounded (points (P38.nodeState U c k s).1) := node_domain_bounded hU c k
  have hne : ∀ m, pointAddress U c k 0 (m + 1) ≠ [] := fun m => List.ne_nil_of_length_pos (by rw [pointAddress_length]; omega)
  let j : ℕ → {s : List ℕ // s ≠ [] ∧ P38.ActiveNode U c k s} := fun m => ⟨pointAddress U c k 0 (m + 1), hne m, (hv (m + 1)).1⟩
  have hj : Function.Injective j := fun a b hab => by
    have := congrArg (fun s => s.val.length) hab
    simpa [j, pointAddress_length] using this
  have hR : ∀ m, Rel (occurrenceLoop (e (j m))) (dm U c k (m + 1)) := fun m =>
    ⟨hsimp _, hbd _, node_conn (hne m) (hv (m + 1)).1, he (j m), (hv (m + 1)).2⟩
  refine ⟨fun m => occurrenceLoop (e (j m)), hR, ?_⟩
  unfold Sm
  rw [← e.tsum_eq, ← hj.tsum_eq]
  · refine tsum_congr fun m => ?_
    have hs := (surroundsZero_iff (hR m).simple (hR m).bdd (hR m).conn (hR m).trace).2 (hR m).zero
    exact indicator_of_mem (s := {L : Loop | S08.surroundsZero L}) hs g
  · intro s hs
    have h1 : S08.surroundsZero (occurrenceLoop (e s)) := by
      by_contra hn
      exact hs (indicator_of_notMem (s := {L : Loop | S08.surroundsZero L}) hn g)
    have h2 := (surroundsZero_iff (hsimp (e s)) (hbd s) (node_conn s.2.1 s.2.2) (he s)).1 h1
    obtain ⟨m, hm⟩ : ∃ m, s.val.length = m + 1 := ⟨s.val.length - 1, by have := List.length_pos_of_ne_nil s.2.1; omega⟩
    refine ⟨m, Subtype.ext ?_⟩
    exact (point_node_unique (by rw [pointAddress_length, hm]) h2 (hv (m + 1)).2).symm

/-- What is known almost surely in a disk. -/
theorem disk_data (h : S43.U6_1a) {R : ℝ} (hR : 0 < R) {ν : ProbabilityMeasure LoopCollection}
    (hν : S43.IsNestedCLE4In (S43.disk R) ν) :
    ∃ F : Fld (roundWindow R) → LoopCollection, AEMeasurable F (gffLaw (roundWindow R) fun _ => 0) ∧
      (gffLaw (roundWindow R) fun _ => 0).map F = (ν : Measure LoopCollection) ∧
      ∀ᵐ k ∂gffLaw (roundWindow R) fun _ => 0, S43.IsNestedReadout (roundWindow R) 0 k (F k) ∧
        ∀ m, ActiveNode (roundWindow R) 0 k (pointAddress (roundWindow R) 0 k 0 m) ∧ (0 : ℂ) ∈ points (dm (roundWindow R) 0 k m) := by
  obtain ⟨F, hF, hFn, hFr⟩ := s43_disk_witness (W := roundWindow R) hν
  refine ⟨F, hF, hFn, ?_⟩
  filter_upwards [hFr, ae_pointAddress_valid h.1 (roundWindow_boundedDisk hR) 0 (mem_ball_self hR)] with k h1 h2
  exact ⟨h1.1, h2⟩

/-- **Upper bounds** pass to the loops (with a power `p = 1, 2`). -/
theorem loops_le (h : S43.U6_1a) {R : ℝ} (hR : 0 < R) {ν : ProbabilityMeasure LoopCollection}
    (hν : S43.IsNestedCLE4In (S43.disk R) ν) {g : Loop → ℝ≥0∞} (hg : Measurable g) {H : Window → ℝ≥0∞} (hH : Measurable H)
    (hgH : ∀ L W, Rel L W → g L ≤ H W) (p : ℕ) {C : ℝ≥0∞}
    (hC : ∀ N, ev (fun V d k => Z H N V d k ^ p) (roundWindow R) 0 ≤ C) : ∫⁻ Γ, Sm g Γ ^ p ∂(ν : Measure LoopCollection) ≤ C := by
  obtain ⟨F, hF, hFn, hFr⟩ := disk_data h hR hν
  rw [← hFn, lintegral_map' ((measurable_Sm hg).pow_const p).aemeasurable hF]
  have hm : ∀ N, Measurable fun k => Z H N (roundWindow R) 0 k ^ p := fun N =>
    (measurable_localFunction_at (meas_Z h hH N) _ _).pow_const p
  calc _ ≤ ∫⁻ k, liminf (fun N => Z H N (roundWindow R) 0 k ^ p) atTop ∂gffLaw (roundWindow R) fun _ => 0 := by
        refine lintegral_mono_ae ?_
        filter_upwards [hFr] with k hk
        obtain ⟨l, hl, hs⟩ := Sm_eq (roundWindow_boundedDisk hR).2 hk.1 hk.2 g
        have hlim : Tendsto (fun N => Z H N (roundWindow R) 0 k ^ p) atTop (𝓝 ((∑' m, H (dm (roundWindow R) 0 k (m + 1))) ^ p)) := by
          refine ((ENNReal.continuous_pow p).tendsto _).comp ?_
          refine (ENNReal.summable.hasSum.tendsto_sum_nat).congr fun N => (Z_path H N _ _ k fun m => (hk.2 m).2).symm
        rw [hlim.liminf_eq, hs]
        exact pow_le_pow_left' (ENNReal.tsum_le_tsum fun m => hgH _ _ (hl m)) p
    _ ≤ liminf (fun N => ∫⁻ k, Z H N (roundWindow R) 0 k ^ p ∂gffLaw (roundWindow R) fun _ => 0) atTop := lintegral_liminf_le hm
    _ ≤ C := liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨N, hN⟩ := hb.exists
        exact hN.trans (hC N)

/-- **Lower bounds** pass to the loops. -/
theorem le_loops (h : S43.U6_1a) {R : ℝ} (hR : 0 < R) {ν : ProbabilityMeasure LoopCollection}
    (hν : S43.IsNestedCLE4In (S43.disk R) ν) {g : Loop → ℝ≥0∞} (hg : Measurable g) {H : Window → ℝ≥0∞}
    (hgH : ∀ L W, Rel L W → H W ≤ g L) (N : ℕ) : ev (Z H N) (roundWindow R) 0 ≤ ∫⁻ Γ, Sm g Γ ∂(ν : Measure LoopCollection) := by
  obtain ⟨F, hF, hFn, hFr⟩ := disk_data h hR hν
  rw [← hFn, lintegral_map' (measurable_Sm hg).aemeasurable hF]
  refine lintegral_mono_ae ?_
  filter_upwards [hFr] with k hk
  obtain ⟨l, hl, hs⟩ := Sm_eq (roundWindow_boundedDisk hR).2 hk.1 hk.2 g
  rw [hs, Z_path H N _ _ k fun m => (hk.2 m).2]
  exact (Finset.sum_le_sum fun m _ => hgH _ _ (hl m)).trans (ENNReal.sum_le_tsum _)

#print axioms loops_le
end CriticalFK.P618

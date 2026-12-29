import CriticalFK.P1195Flat

/-! P1195: a layer of any window read in the unit disk through a chart. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical
namespace CriticalFK.P1195
open S10
open P465 (ivf conf_ivf ivf_mem f_ivf ivf_f ix_map L2 img img_mean mem_img bk)

/-- The layer `B` of `V`, read in the disk through `χ`. -/
def pl (V : Window) (χ : ℂ → ℂ) (B : Layer) : Layer :=
  ⟨⟨closure (frontier (points dWin) ∪ (points dWin ∩ χ ⁻¹' B.trace)), isClosed_closure⟩,
    fun n => if rationalPoint n ∈ points dWin then layerMean V B (χ (rationalPoint n)) else 0⟩

theorem mem_pl {V : Window} {χ : ℂ → ℂ} {B : Layer} (hc : ContinuousOn χ (points dWin)) {z : ℂ}
    (hz : z ∈ points dWin) : z ∈ (pl V χ B).trace ↔ χ z ∈ B.trace := by
  constructor
  · intro h
    by_contra hn
    have hO : IsOpen (points dWin ∩ χ ⁻¹' B.traceᶜ) :=
      hc.isOpen_inter_preimage dWin.isOpen B.closed.isClosed.isOpen_compl
    obtain ⟨w, ⟨hw1, hw2⟩, hw3 | hw3⟩ := mem_closure_iff.1 h _ hO ⟨hz, hn⟩
    · exact hw3.2 (interior_maximal Subset.rfl dWin.isOpen hw1)
    · exact hw2 hw3.2
  · exact fun h => subset_closure (Or.inr ⟨hz, h⟩)

section
variable {V : Window} {χ : ℂ → ℂ} (hχ : IsConformalBijection χ (points dWin) (points V)) {B : Layer}
include hχ

theorem off_pl {z : ℂ} (hz : z ∈ points dWin) :
    z ∈ P201.off dWin (pl V χ B) ↔ χ z ∈ P201.off V B :=
  ⟨fun h => ⟨hχ.2.mapsTo hz, fun k => h.2 ((mem_pl hχ.1.continuousOn hz).2 k)⟩,
    fun h => ⟨hz, fun k => h.2 ((mem_pl hχ.1.continuousOn hz).1 k)⟩⟩

theorem ix_pl {z w : ℂ} (hz : z ∈ P201.off dWin (pl V χ B)) (hw : w ∈ P201.off dWin (pl V χ B)) :
    P201.ix (P201.off dWin (pl V χ B)) z = P201.ix (P201.off dWin (pl V χ B)) w ↔
      P201.ix (P201.off V B) (χ z) = P201.ix (P201.off V B) (χ w) := by
  have m1 : MapsTo χ (P201.off dWin (pl V χ B)) (P201.off V B) := fun x hx => (off_pl hχ hx.1).1 hx
  have m2 : MapsTo (ivf χ) (P201.off V B) (P201.off dWin (pl V χ B)) := fun x hx =>
    (off_pl hχ (ivf_mem hχ hx.1)).2 (by rw [f_ivf hχ hx.1]; exact hx)
  constructor
  · exact ix_map (hχ.1.continuousOn.mono (P201.off_le _ _)) m1 hz hw
  · intro h
    have := ix_map ((conf_ivf hχ).1.continuousOn.mono (P201.off_le _ _)) m2 (m1 hz) (m1 hw) h
    rwa [ivf_f hχ hz.1, ivf_f hχ hw.1] at this

theorem mean_pl {z : ℂ} (hz : z ∈ points dWin) :
    layerMean dWin (pl V χ B) z = layerMean V B (χ z) := by
  rw [P201.layerMean_eq]
  split_ifs with h
  · obtain ⟨h1, h2⟩ := P201.ix_spec h
    set n := P201.ix (P201.off dWin (pl V χ B)) z with hn
    show (if rationalPoint n ∈ points dWin then layerMean V B (χ (rationalPoint n)) else 0) = _
    rw [ite_eq_left h1.1.1, P201.layerMean_eq, P201.layerMean_eq,
      ite_eq_left ((off_pl hχ h1.1.1).1 h1.1), ite_eq_left ((off_pl hχ hz).1 h),
      (ix_pl hχ h1.1 h).1 (by rw [P201.ix_rat h1])]
  · rw [P201.layerMean_eq, ite_eq_right fun k => h ((off_pl hχ hz).2 k)]

/-- The cells of `B` are the images of the cells of the pulled layer. -/
theorem cell_pl {i : ℕ} (hi : CellIndex V B i) : ∃ j, CellIndex dWin (pl V χ B) j ∧
    points (cell V B i) = χ '' points (cell dWin (pl V χ B) j) := by
  have hi' : P201.idx (P201.off V B) i := hi
  have hV : rationalPoint i ∈ points V := hi'.1.1
  have h0 : ivf χ (rationalPoint i) ∈ P201.off dWin (pl V χ B) :=
    (off_pl hχ (ivf_mem hχ hV)).2 (by rw [f_ivf hχ hV]; exact hi'.1)
  refine ⟨_, (P201.ix_spec h0).1, ?_⟩
  ext x
  rw [P201.mem_cell, P201.mem_cel]
  constructor
  · rintro ⟨h1, h2, -⟩
    have h3 : ivf χ x ∈ P201.off dWin (pl V χ B) :=
      (off_pl hχ (ivf_mem hχ h1.1)).2 (by rw [f_ivf hχ h1.1]; exact h1)
    refine ⟨ivf χ x, ?_, f_ivf hχ h1.1⟩
    rw [P201.mem_cell, P201.mem_cel]
    refine ⟨h3, (ix_pl hχ h3 h0).2 ?_, (P201.ix_spec h0).1⟩
    rw [f_ivf hχ h1.1, f_ivf hχ hV, h2, P201.ix_rat hi']
  · rintro ⟨z, hz, rfl⟩
    rw [P201.mem_cell, P201.mem_cel] at hz
    refine ⟨(off_pl hχ hz.1.1).1 hz.1, ?_, hi'⟩
    have := (ix_pl hχ hz.1 h0).1 hz.2.1
    rw [this, f_ivf hχ hV, P201.ix_rat hi']

/-- A cell of the pulled layer is the preimage of a cell. -/
theorem cell_pl' {j : ℕ} (hj : CellIndex dWin (pl V χ B) j) : ∃ i, CellIndex V B i ∧
    points (cell V B i) = χ '' points (cell dWin (pl V χ B) j) := by
  have hj' : P201.idx (P201.off dWin (pl V χ B)) j := hj
  have h1 := (off_pl hχ hj'.1.1).1 hj'.1
  obtain ⟨j', h2, h3⟩ := cell_pl hχ (i := P201.ix (P201.off V B) (χ (rationalPoint j))) (P201.ix_spec h1).1
  refine ⟨_, (P201.ix_spec h1).1, ?_⟩
  have h4 : χ (rationalPoint j) ∈ χ '' points (cell dWin (pl V χ B) j') := by
    rw [← h3, P201.mem_cell]; exact P201.mem_cel_ix h1
  obtain ⟨z, hz, he⟩ := h4
  rw [P201.mem_cell, P201.mem_cel] at hz
  have h5 := hχ.2.injOn hz.1.1 hj'.1.1 he
  rw [h5, P201.ix_rat hj'] at hz
  rw [h3, hz.2.1]

end

/-- Two readings are equal if they agree in the disk. -/
theorem pl_congr {V V' : Window} {χ χ' : ℂ → ℂ} {B B' : Layer}
    (h : ∀ z ∈ points dWin, (χ z ∈ B.trace ↔ χ' z ∈ B'.trace) ∧
      layerMean V B (χ z) = layerMean V' B' (χ' z)) : pl V χ B = pl V' χ' B' := by
  have e1 : points dWin ∩ χ ⁻¹' B.trace = points dWin ∩ χ' ⁻¹' B'.trace := by
    ext z; exact and_congr_right fun hz => (h z hz).1
  have e2 : (fun n => if rationalPoint n ∈ points dWin then layerMean V B (χ (rationalPoint n)) else 0) =
      fun n => if rationalPoint n ∈ points dWin then layerMean V' B' (χ' (rationalPoint n)) else 0 := by
    funext n
    split_ifs with hn
    · exact (h _ hn).2
    · rfl
  unfold pl
  simp only [e1, e2]

theorem id_conf : IsConformalBijection id (points dWin) (points dWin) :=
  ⟨differentiableOn_id, bijOn_id _⟩

/-- **The two-valued layer of a window, read in the disk**, is the one of the pulled field. -/
theorem pl_two (h1 : P201.TV) {V : Window} (hb : Bornology.IsBounded (points V))
    (hD : IsDirichletDomain V) (hV : IsConnected (points V)ᶜ) {χ : ℂ → ℂ}
    (hχ : IsConformalBijection χ (points dWin) (points V)) (c : ℝ) :
    ∀ᵐ k ∂gffLaw V (fun _ => c), pl V χ (L2 c V k) = pl dWin id (L2 c dWin (bk hχ k)) := by
  filter_upwards [P465.img_two hχ h1 hb hD hV c] with k ⟨h2, h3⟩
  refine pl_congr fun z hz => ?_
  have hx := hχ.2.mapsTo hz
  set A := L2 c dWin (bk hχ k) with hA
  have e : P201.off V (img V χ A) = P201.off V (L2 c V k) := by
    ext x
    show x ∈ points V ∧ x ∉ (img V χ A).trace ↔ x ∈ points V ∧ x ∉ (L2 c V k).trace
    rw [show (img V χ A).trace = (L2 c V k).trace from h2]
  constructor
  · rw [show (L2 c V k).trace = (img V χ A).trace from h2.symm, mem_img hχ hx, ivf_f hχ hz]; rfl
  · have h4 := img_mean hχ (A := A) hx
    rw [ivf_f hχ hz] at h4
    show _ = layerMean dWin A z
    rw [← h4, P201.layerMean_eq, P201.layerMean_eq, e]
    split_ifs with hm
    · have h5 := (P201.ix_spec hm).1
      exact (h3 _ (by rw [P201.cellIndex_iff, e]; exact h5)).symm
    · rfl

section meas
variable {X : Type} [MeasurableSpace X] {B : X → Layer}

theorem meas_hit_ball (hB : Measurable B) {p : X → ℂ} (hp : Measurable p) (r : ℝ) :
    MeasurableSet {x | ((B x).trace ∩ ball (p x) r).Nonempty} := by
  have e : {x | ((B x).trace ∩ ball (p x) r).Nonempty} =
      ⋃ n : ℕ × ℕ, {x | ((B x).trace ∩ P201.bl (Nat.pair n.1 n.2)).Nonempty} ∩
        {x | dist (rationalPoint n.1) (p x) + ((n.2 : ℝ) + 1)⁻¹ ≤ r} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨t, ht, htr⟩
      have h0 : 0 < (r - dist t (p x)) / 2 := by have := mem_ball.1 htr; linarith
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt h0
      rw [one_div] at hk
      obtain ⟨n, hn⟩ := P201.rat_dense (z := t) (ε := ((k : ℝ) + 1)⁻¹) (by positivity)
      refine ⟨(n, k), ⟨t, ht, ?_⟩, ?_⟩
      · rw [P201.bl_pair]; exact mem_ball_comm.1 hn
      · have h1 := mem_ball.1 hn
        have h2 := dist_triangle (rationalPoint n) t (p x)
        show dist (rationalPoint n) (p x) + ((k : ℝ) + 1)⁻¹ ≤ r
        linarith
    · rintro ⟨n, ⟨t, ht, ht'⟩, hn⟩
      rw [P201.bl_pair] at ht'
      refine ⟨t, ht, mem_ball.2 ?_⟩
      have h1 := mem_ball.1 ht'
      have h2 := dist_triangle t (rationalPoint n.1) (p x)
      linarith
  rw [e]
  exact MeasurableSet.iUnion fun n => (hB (P201.meas_hit (P201.bl _).isOpen)).inter
    (measurableSet_le ((measurable_const.dist hp).add_const _) measurable_const)

/-- **The reading is jointly Borel** in the window, the chart and the layer. -/
theorem meas_pl {V : X → Window} {χ : X → ℂ → ℂ} (hV : Measurable V)
    (hχ : ∀ z ∈ points dWin, Measurable fun x => χ x z)
    (hc : ∀ x, ContinuousOn (χ x) (points dWin)) (hB : Measurable B) :
    Measurable fun x => pl (V x) (χ x) (B x) := by
  refine P201.meas_layer (fun n => ?_) fun n => ?_
  · let O : Set ℂ := points dWin ∩ P201.bl n
    have hO : IsOpen O := dWin.isOpen.inter (P201.bl n).isOpen
    have e : {x | ((pl (V x) (χ x) (B x)).trace ∩ P201.bl n).Nonempty} =
        {_x | (frontier (points dWin) ∩ P201.bl n).Nonempty} ∪
        ⋃ m : {m : ℕ × ℕ // closedBall (rationalPoint m.1) (((m.2 : ℝ) + 1)⁻¹) ⊆ O},
          ⋂ j : ℕ, ⋃ i : {i : ℕ // rationalPoint i ∈ closedBall (rationalPoint m.1.1) (((m.1.2 : ℝ) + 1)⁻¹)},
            {x | ((B x).trace ∩ ball (χ x (rationalPoint i.1)) (((j : ℝ) + 1)⁻¹)).Nonempty} := by
      ext x
      show (closure (frontier (points dWin) ∪ (points dWin ∩ χ x ⁻¹' (B x).trace)) ∩ _).Nonempty ↔ _
      rw [closure_inter_open_nonempty_iff (P201.bl n).isOpen, union_inter_distrib_right, union_nonempty]
      refine or_congr Iff.rfl ?_
      simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, Subtype.exists, exists_prop]
      constructor
      · rintro ⟨z, ⟨hz1, hz2⟩, hz3⟩
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO z ⟨hz1, hz3⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
        rw [one_div] at hk
        have hk0 : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
        obtain ⟨a, ha⟩ := P201.rat_dense (z := z) hk0
        have ha' := mem_ball.1 ha
        refine ⟨(a, k), fun w hw => hb (mem_ball.2 ?_), fun j => ?_⟩
        · have h1 := mem_closedBall.1 hw
          have h2 := dist_triangle w (rationalPoint a) z
          have h3 : dist w (rationalPoint a) ≤ ((k : ℝ) + 1)⁻¹ := h1
          linarith
        · have hct := ((hc x).continuousAt (dWin.isOpen.mem_nhds hz1))
          have hj : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := by positivity
          have h1 : {w | dist (χ x w) (χ x z) < ((j : ℝ) + 1)⁻¹} ∩ ball (rationalPoint a) (((k : ℝ) + 1)⁻¹) ∈ 𝓝 z :=
            inter_mem (Metric.tendsto_nhds.1 hct _ hj) (isOpen_ball.mem_nhds (mem_ball_comm.1 ha))
          obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.1 h1
          obtain ⟨i, hi⟩ := P201.rat_dense (z := z) hδ
          have h2 := hδ' hi
          exact ⟨i, ball_subset_closedBall h2.2, χ x z, hz2, mem_ball_comm.1 (mem_ball.2 h2.1)⟩
      · rintro ⟨m, hm, hj⟩
        choose i hi t ht1 ht2 using hj
        obtain ⟨z, hz, φ, hφ, hl⟩ := (isCompact_closedBall (rationalPoint m.1) (((m.2 : ℝ) + 1)⁻¹)).tendsto_subseq
          (x := fun j => rationalPoint (i j)) hi
        have hzO := hm hz
        refine ⟨z, ⟨hzO.1, ?_⟩, hzO.2⟩
        have h1 : Tendsto (fun j => χ x (rationalPoint (i (φ j)))) atTop (𝓝 (χ x z)) :=
          ((hc x).continuousAt (dWin.isOpen.mem_nhds hzO.1)).tendsto.comp hl
        have h2 : Tendsto (fun j => t (φ j)) atTop (𝓝 (χ x z)) := by
          refine h1.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop))
          rw [dist_comm]
          show _ ≤ 1 / (((φ j : ℕ) : ℝ) + 1)
          rw [one_div]
          exact (mem_ball.1 (ht2 (φ j))).le
        exact (B x).closed.isClosed.mem_of_tendsto h2 (Eventually.of_forall fun j => ht1 _)
    rw [e]
    refine (MeasurableSet.const _).union (MeasurableSet.iUnion fun m => MeasurableSet.iInter fun j =>
      MeasurableSet.iUnion fun i => meas_hit_ball hB (hχ _ (m.2 i.2).1) _)
  · show Measurable fun x => if rationalPoint n ∈ points dWin then layerMean (V x) (B x) (χ x (rationalPoint n)) else 0
    by_cases hn : rationalPoint n ∈ points dWin
    · simp only [hn, ite_true]
      exact P201.meas_lm hV hB (hχ _ hn)
    · simp only [hn, ite_false]
      exact measurable_const

end meas
end CriticalFK.P1195

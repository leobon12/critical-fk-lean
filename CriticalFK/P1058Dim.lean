import CriticalFK.P861Local
import CriticalFK.P862
import CriticalFK.P861Arc
import MoT.S15O1
import IGBlueprint.Lib.ExtBeffaraRestart

/-! P1058: the boundaries of the cells of the first layer have dimension at most `3/2` (method of P861, P862). -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open IGBlueprint.Lib
open scoped ENNReal
open SupercriticalConformalCovariance (IsConformalBijection)

namespace CriticalFK.P1058
attribute [-instance] IGBlueprint.curveTopology
open S10 P25 P861

/-- The bound `3/2`. -/
abbrev D0 : ℝ≥0∞ := ENNReal.ofReal (1 + 4 / 8)

theorem one_le_D0 : (1 : ℝ≥0∞) ≤ D0 := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem dim_bdr : dimH (IGBlueprint.pt ⁻¹' bdr) ≤ D0 := by
  refine (dimH_mono (fun z hz => ?_)).trans (ExtBeffara.dimH_real_line_le.trans one_le_D0)
  show z.im = 0
  rcases bdr_cases .left hz with h | h | ⟨x, -, h⟩ | ⟨x, -, h⟩
  · exact (OnePoint.coe_ne_infty z h).elim
  · obtain rfl : z = 0 := OnePoint.coe_injective h
    simp
  · obtain rfl : z = (x : ℂ) := OnePoint.coe_injective h
    simp
  · obtain rfl : z = (x : ℂ) := OnePoint.coe_injective h
    simp

theorem dim_image {f : SphereMap} (hf : Gd f) {c : Set ℂ} (hc : dimH (H ∩ c) ≤ D0) :
    dimH (IGBlueprint.pt ⁻¹' (f '' (IGBlueprint.pt '' c ∩ half))) ≤ D0 := by
  have h1 : dimH (localCoord f '' (H ∩ c)) ≤ D0 :=
    (InteractingSLE.Dimension.dimH_image_le_of_differentiableOn QuantumZipper.isOpen_H hf.diff inter_subset_left).trans hc
  refine (dimH_mono ?_).trans h1
  rintro y ⟨_, ⟨⟨z, hz, rfl⟩, ⟨w, hw, e⟩⟩, hy⟩
  obtain rfl : w = z := OnePoint.coe_injective e
  exact ⟨w, ⟨hw, hz⟩, OnePoint.coe_injective ((hf.coe hw).2.symm.trans hy)⟩

/-- The boundary of a cell of the tree. -/
theorem dim_cell {ω : Om} (hm : ∀ κ ∈ A4, dimH (H ∩ (ω κ).finiteTrace) ≤ D0) :
    ∀ ν : Nd, Tr.tl A4 ν → ω ∈ (T0 p4).ex ν → dimH (IGBlueprint.pt ⁻¹' ((T0 p4).ch ν ω '' bdr)) ≤ D0
  | [], _, _ => by
    show dimH (IGBlueprint.pt ⁻¹' (id '' bdr)) ≤ D0
    rw [image_id]; exact dim_bdr
  | j :: κ, ht, he => by
    obtain ⟨hG, q, hq, hch⟩ := good_of ht.2 he.2
    have h0 := dim_cell hm κ ht.1 he.1
    have h1 := dim_image ((T0_ok p4).gd κ ω) (hm κ ht.2)
    set f := (T0 p4).ch κ ω with hf
    have h2 : (IGBlueprint.pt ⁻¹' {f (q.chart pole), f (q.chart (IGBlueprint.pt 0))} : Set ℂ).Finite :=
      (Set.toFinite _).preimage OnePoint.coe_injective.injOn
    refine (dimH_mono ?_).trans ((dimH_union _ _).trans_le (max_le ((dimH_union _ _).trans_le (max_le h0 h1))
      (h2.countable.dimH_zero.le.trans zero_le)))
    rw [hch]
    rintro y ⟨x, hx, hy⟩
    have hy' : f (q.chart x) = IGBlueprint.pt y := hy
    rcases bdr_cases q.side hx with rfl | rfl | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact Or.inr (Or.inl hy'.symm)
    · exact Or.inr (Or.inr hy'.symm)
    · exact Or.inl (Or.inl ⟨_, pocket_base hq hu, hy'⟩)
    · have ha := pocket_arc hG.1 hq hu
      by_cases hh : q.chart (realPt u) ∈ half
      · obtain ⟨z, hz, e⟩ := hh
        exact Or.inl (Or.inr ⟨_, ⟨⟨z, (show IGBlueprint.pt z ∈ (ω κ).trace from e.symm ▸ ha), e⟩, ⟨z, hz, e⟩⟩, hy'⟩)
      · exact Or.inl (Or.inl ⟨_, ⟨(good_chord hG).2.2 ha, hh⟩, hy'⟩)

theorem ae_tree_dim : ∀ᵐ ω ∂(T0 p4).P, ∀ κ ∈ A4, dimH (H ∩ (ω κ).finiteTrace) ≤ D0 := by
  have hpr := fun ν => (T0_ok p4 ν).prob
  refine ae_all_iff.2 fun κ => ?_
  by_cases hκ : κ ∈ A4
  · obtain ⟨hl, hS⟩ := T0_std hκ
    have hf := Pm.fits (ty0_vt p4 κ) hl
    have h1 : ∀ᵐ c ∂((T0 p4).S κ).law, dimH (H ∩ c.finiteTrace) ≤ D0 := by
      rw [hS, T0_vl]
      exact MoT.S15O1.ae_dim_chord ⟨by norm_num, le_rfl⟩ hf.wl hf.wr
    filter_upwards [(measurePreserving_eval_infinitePi
      (fun ν => ((T0 p4).S ν).law) κ).quasiMeasurePreserving.ae h1] with ω hω _
    exact hω
  · exact ae_of_all _ fun _ h => (hκ h).elim

theorem dim_chart {φ : ℂ → ℂ} {U : Window}
    (hφ : IsConformalBijection φ (points hWin) (points U)) {g : SphereMap} (hg : Gd g)
    (hcl : MapsTo g (closure half) half) (hr : dimH (IGBlueprint.pt ⁻¹' frontier (g '' half)) ≤ D0) :
    dimH (IGBlueprint.pt ⁻¹' frontier (IGBlueprint.pt '' (φ '' V g))) ≤ D0 := by
  obtain ⟨hc, hs⟩ := P862.compact_closure hg hcl
  rw [hg.pt_V, P862.pre_frontier, P862.pre_image] at hr
  rw [P862.pre_frontier, P862.pre_image, P862.frontier_image hφ.1 hφ.2.injOn hg.V_open hc hs]
  exact (InteractingSLE.Dimension.dimH_image_le_of_differentiableOn QuantumZipper.isOpen_H hφ.1
    (frontier_subset_closure.trans hs)).trans hr

/-- The cells of the first layer of the free field. -/
theorem ae_layer_dim {U : Window} (hU : BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ n, CellIndex U (P38.rootLayer U c h) n →
      dimH (IGBlueprint.pt ⁻¹' frontier (onSphere (cell U (P38.rootLayer U c h) n))) ≤ D0 := by
  obtain ⟨φ, hφ⟩ := exists_chart hU
  obtain ⟨F0, hF0⟩ := exists_twoValuedMap U hU 0 p4.a p4.b p4.ha p4.hb p4.hab
  have hF : TwoValuedMap U c p4.a p4.b (P38.rootLayer U c) :=
    P38.rootLayer_map P201.U6_1a_new.1 hU c
  have hP := (T0_ok p4).prob
  refine Rgn.transfer hφ hU (T0_rgn p4) p4.ha p4.hb p4.hab c hF
    (p := fun A => ∀ n, CellIndex U A n →
      dimH (IGBlueprint.pt ⁻¹' frontier (onSphere (cell U A n))) ≤ D0)
    (fun A A' hA _ h n hn => ?_) ?_
  · have := h n ((cell_congr hA n).1.2 hn)
    rwa [(cell_congr hA n).2] at this
  · filter_upwards [no_touch hφ hU hF0, ae_tree_dim] with ω hω hr n hn
    obtain ⟨ν, hν, e, -⟩ := layer_cell hφ (T0_ok p4) _ ω c hn
    show dimH (IGBlueprint.pt ⁻¹' frontier (IGBlueprint.pt '' points _)) ≤ D0
    rw [e]
    refine dim_chart hφ ((T0_ok p4).gd ν ω) (hω ν hν) ?_
    rw [show frontier ((T0 p4).ch ν ω '' half) = (T0 p4).ch ν ω '' bdr from frontier_cell ((T0_ok p4).gd ν ω)]
    exact dim_cell hr ν hν.1.1 hν.2

#print axioms ae_layer_dim
end CriticalFK.P1058

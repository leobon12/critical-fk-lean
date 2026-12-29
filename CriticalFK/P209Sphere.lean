import CriticalFK.P209Loops
import CriticalFK.P39Maps
import MoT.Pf.S23_T1b

/-! P209: the sides of a wall read in the plane: components on the sphere and in the plane agree,
and the event that a given point of the plane is on the left side is measurable. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
namespace CriticalFK.P209
open S10

theorem hcoe : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe

theorem isPreconnected_far (n : ℕ) : IsPreconnected {w : ℂ | (n : ℝ) < ‖w‖} :=
  MoT.Pf.S23_T1.isPreconnected_norm_gt n.cast_nonneg

theorem open_far {R : ℝ} : IsOpen (insert pole (pt '' {w : ℂ | R < ‖w‖})) := by
  have e : insert pole (pt '' {w : ℂ | R < ‖w‖}) = (pt '' closedBall (0 : ℂ) R)ᶜ := by
    ext x
    cases x using OnePoint.rec with
    | infty => simp [pole, pt]
    | coe w =>
      have h1 : (OnePoint.some w : Sph) ≠ pole := OnePoint.coe_ne_infty w
      rw [show (OnePoint.some w : Sph) = pt w from rfl] at h1 ⊢
      simp [h1, hcoe.injective.mem_set_image]
  rw [e]
  exact ((isCompact_closedBall 0 R).image hcoe.continuous).isClosed.isOpen_compl

theorem exists_far {O : Set Sph} (hO : IsOpen O) (hp : pole ∈ O) :
    ∃ n : ℕ, {w : ℂ | (n : ℝ) ≤ ‖w‖} ⊆ pt ⁻¹' O := by
  have h := ((OnePoint.isOpen_iff_of_mem (X := ℂ) hp).1 hO).2
  obtain ⟨R, hR⟩ := h.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt R
  refine ⟨n, fun w hw => ?_⟩
  by_contra hc
  have h1 := hR (show w ∈ (OnePoint.some ⁻¹' O : Set ℂ)ᶜ from hc)
  rw [mem_closedBall_zero_iff] at h1
  have h2 : (n : ℝ) ≤ ‖w‖ := hw
  linarith

/-- An open connected set of the sphere stays connected without the pole. -/
theorem preconnected_plane {O : Set Sph} (hO : IsOpen O) (hc : IsPreconnected O) :
    IsPreconnected (pt ⁻¹' O) := by
  by_cases hp : pole ∈ O
  swap
  · exact hc.preimage_of_isOpenMap hcoe.injective hcoe.isOpenMap fun x hx => by
      cases x using OnePoint.rec with
      | infty => exact (hp hx).elim
      | coe w => exact ⟨w, rfl⟩
  have hA : IsOpen (pt ⁻¹' O) := hO.preimage hcoe.continuous
  obtain ⟨n, hn⟩ := exists_far hO hp
  have hE : {w : ℂ | (n : ℝ) < ‖w‖} ⊆ pt ⁻¹' O := fun w (hw : (n : ℝ) < ‖w‖) => hn hw.le
  have hEne : {w : ℂ | (n : ℝ) < ‖w‖}.Nonempty :=
    ⟨((n + 1 : ℝ) : ℂ), by
      show (n : ℝ) < ‖((n + 1 : ℝ) : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith⟩
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → pt ⁻¹' O ⊆ u ∪ v → pt ⁻¹' O ∩ (u ∩ v) = ∅ →
      {w : ℂ | (n : ℝ) < ‖w‖} ⊆ u → pt ⁻¹' O ⊆ u := by
    intro u v hu hv hcov hdis hEu
    let U' : Set Sph := pt '' (u ∩ pt ⁻¹' O) ∪ insert pole (pt '' {w : ℂ | (n : ℝ) < ‖w‖})
    let V' : Set Sph := pt '' (v ∩ pt ⁻¹' O)
    have hU' : IsOpen U' := (hcoe.isOpenMap _ (hu.inter hA)).union open_far
    have hV' : IsOpen V' := hcoe.isOpenMap _ (hv.inter hA)
    have hUm : ∀ w : ℂ, pt w ∈ U' → w ∈ u := by
      rintro w (⟨w', hw', h⟩ | h | ⟨w', hw', h⟩)
      · exact hcoe.injective h ▸ hw'.1
      · exact (OnePoint.coe_ne_infty w h).elim
      · exact hcoe.injective h ▸ hEu hw'
    rcases (isPreconnected_iff_subset_of_disjoint.1 hc) U' V' hU' hV' (fun x hx => by
        cases x using OnePoint.rec with
        | infty => exact Or.inl (Or.inr (mem_insert _ _))
        | coe w =>
          rcases hcov hx with h | h
          · exact Or.inl (Or.inl ⟨w, ⟨h, hx⟩, rfl⟩)
          · exact Or.inr ⟨w, ⟨h, hx⟩, rfl⟩) (by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨w, hw, rfl⟩ := hx.2.2
        have h1 : w ∈ pt ⁻¹' O ∩ (u ∩ v) := ⟨hw.2, hUm w hx.2.1, hw.1⟩
        rw [hdis] at h1; exact h1) with h | h
    · exact fun w hw => hUm w (h hw)
    · obtain ⟨w, -, hw⟩ := h hp
      exact (OnePoint.coe_ne_infty w hw).elim
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv hcov hdis => ?_
  rcases (isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_far n)) u v hu hv
    (hE.trans hcov) (subset_eq_empty (inter_subset_inter_left _ hE) hdis) with h | h
  · exact Or.inl (key u v hu hv hcov hdis h)
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h)

theorem isOpen_comp {T : Set Sph} (hT : IsClosed T) (x : Sph) :
    IsOpen (connectedComponentIn Tᶜ x) := hT.isOpen_compl.connectedComponentIn

/-- Components on the sphere and in the plane agree. -/
theorem comp_plane {T : Set Sph} (hT : IsClosed T) (x : ℂ) :
    pt ⁻¹' connectedComponentIn Tᶜ (pt x) = connectedComponentIn (pt ⁻¹' T)ᶜ x := by
  by_cases hx : pt x ∈ Tᶜ
  · refine Subset.antisymm ?_ fun w hw => ?_
    · exact (preconnected_plane (isOpen_comp hT _)
        isPreconnected_connectedComponentIn).subset_connectedComponentIn
        (mem_connectedComponentIn hx) fun w hw => connectedComponentIn_subset Tᶜ (pt x) hw
    · refine (isPreconnected_connectedComponentIn.image pt
        hcoe.continuous.continuousOn).subset_connectedComponentIn (x := pt x)
        ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_ ⟨w, hw, rfl⟩
      rintro _ ⟨y, hy, rfl⟩
      exact connectedComponentIn_subset (pt ⁻¹' T)ᶜ x hy
  · have h1 : connectedComponentIn Tᶜ (pt x) = ∅ := connectedComponentIn_eq_empty hx
    have h2 : connectedComponentIn (pt ⁻¹' T)ᶜ x = ∅ := connectedComponentIn_eq_empty hx
    rw [h1, h2]; rfl

theorem isClosed_trace (a : ST3.Loop) : IsClosed a.trace := (P39.traceCompact a).isCompact.isClosed

theorem mem_left_pt {W : Wall} {x : ℂ} (h : W.leftPoint = pt x) (q : ℂ) :
    pt q ∈ W.left ↔ q ∈ points (P39.componentWindow W.loop x) := by
  unfold Wall.left
  rw [h]
  exact Set.ext_iff.1 (comp_plane (isClosed_trace _) x) q

theorem mem_left_pole {W : Wall} (h : W.leftPoint = pole) (q : ℂ) :
    pt q ∈ W.left ↔ pole ∉ W.loop.trace ∧
      ∃ n : ℕ, {w : ℂ | (n : ℝ) ≤ ‖w‖} ⊆ points (P39.componentWindow W.loop q) := by
  have hT := isClosed_trace W.loop
  have hcw : points (P39.componentWindow W.loop q) =
      pt ⁻¹' connectedComponentIn W.loop.traceᶜ (pt q) := (comp_plane hT q).symm
  unfold Wall.left
  rw [h, hcw]
  constructor
  · intro hq
    have hp : pole ∈ W.loop.traceᶜ := by
      by_contra hn; rw [connectedComponentIn_eq_empty hn] at hq; exact hq
    refine ⟨hp, ?_⟩
    exact exists_far (isOpen_comp hT _)
      (by rw [← connectedComponentIn_eq hq]; exact mem_connectedComponentIn hp)
  · rintro ⟨hp, n, hn⟩
    let E : Set Sph := insert pole (pt '' {w : ℂ | (n : ℝ) < ‖w‖})
    have hEc : IsPreconnected E := by
      refine ((isPreconnected_far n).image pt hcoe.continuous.continuousOn).subset_closure
        (subset_insert _ _) (insert_subset ?_ subset_closure)
      refine mem_closure_iff.2 fun O hO hpO => ?_
      obtain ⟨m, hm⟩ := exists_far hO hpO
      refine ⟨pt ((max m (n + 1) : ℝ) : ℂ), hm ?_, _, ?_, rfl⟩
      all_goals
        simp only [mem_setOf_eq, Complex.norm_real]
        rw [Real.norm_of_nonneg (by positivity)]
      · exact le_max_left _ _
      · exact lt_max_of_lt_right (by linarith)
    have hsub : E ⊆ W.loop.traceᶜ := by
      rintro _ (rfl | ⟨w, hw, rfl⟩)
      · exact hp
      · exact connectedComponentIn_subset _ _ (hn (show (n : ℝ) ≤ ‖w‖ from le_of_lt hw))
    have hx : pt ((n + 1 : ℝ) : ℂ) ∈ pt '' {w : ℂ | (n : ℝ) < ‖w‖} := by
      refine ⟨_, ?_, rfl⟩
      simp only [mem_setOf_eq, Complex.norm_real]
      rw [Real.norm_of_nonneg (by positivity)]; linarith
    have h1 : pt ((n + 1 : ℝ) : ℂ) ∈ connectedComponentIn W.loop.traceᶜ pole :=
      hEc.subset_connectedComponentIn (mem_insert _ _) hsub (Or.inr hx)
    have h2 : pt ((n + 1 : ℝ) : ℂ) ∈ connectedComponentIn W.loop.traceᶜ (pt q) := by
      obtain ⟨w, hw, he⟩ := hx
      rw [← he]; exact hn (show (n : ℝ) ≤ ‖w‖ from le_of_lt hw)
    rw [connectedComponentIn_eq h1, ← connectedComponentIn_eq h2]
    refine mem_connectedComponentIn ?_
    by_contra hc
    rw [connectedComponentIn_eq_empty hc] at h2; exact h2

end CriticalFK.P209

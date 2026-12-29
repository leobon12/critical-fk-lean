import CriticalFK.P1320Sph
import CriticalFK.P1246Plan
import CriticalFK.P208ChildCells

/-! P1320: **the loss of variance tends to infinity** if the complement of the other side is in no child
cell (`P1246.Gap5`). -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open IGBlueprint.Lib.N25_1Fin
open LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric
open scoped RealInnerProductSpace
namespace CriticalFK.P1320
open S10 P1065 P1180 P1246

/-- The open cells of the direct children. -/
def cells (S : WallSystem) (W : S10.Wall) (s : Side) : Set (Set Sph) :=
  {D | ∃ n X u, ChildAt S W s n X u ∧ D = X.side u}

section
variable {p : Bool} {S : WallSystem} {W : S10.Wall} {s : Side} (hS : ValidSystem p S) (hW : Occurs S W)
include hS

theorem cells_open {D : Set Sph} (hD : D ∈ cells S W s) : IsOpen D := by
  obtain ⟨n, X, u, h, rfl⟩ := hD
  exact (P209.sides (hS.1 X h.2.1.1).1 u).openA

theorem cells_frontier {D : Set Sph} (hD : D ∈ cells S W s) : IsConnected (frontier D) := by
  obtain ⟨n, X, u, h, rfl⟩ := hD
  have hX := (hS.1 X h.2.1.1).1
  rw [(P209.sides hX u).frontierA]
  exact P202.trace_connected hX

include hW

theorem cells_disj {D E : Set Sph} (hD : D ∈ cells S W s) (hE : E ∈ cells S W s) :
    D = E ∨ Disjoint D E := by
  obtain ⟨n, X, u, h, rfl⟩ := hD
  obtain ⟨m, Y, v, h', rfl⟩ := hE
  by_cases he : X.loop = Y.loop
  · obtain rfl := P208.occurs_eq_of_loop_eq hS h.2.1.1 h'.2.1.1 he
    exact Or.inl (by rw [P208.inner_side_unique (hS.1 W hW).1 (hS.1 X h.2.1.1).1 h.2.2 h'.2.2])
  · exact Or.inr ((P208.child_closures_disjoint hS hW h.2.1 h'.2.1 h.2.2 h'.2.2 he).mono
      subset_closure subset_closure)

/-- A connected set in no cell meets the gasket. -/
theorem meets_gasket {K : Set Sph} (hK : IsPreconnected K) (hne : K.Nonempty)
    (h : ¬ ∃ X u, DirectChild S W s X ∧ X.side u ⊆ W.side s ∧ K ⊆ X.side u) :
    ((⋃₀ cells S W s)ᶜ ∩ K).Nonempty := by
  by_contra hn
  have hsub : ∀ x ∈ K, x ∈ ⋃₀ cells S W s := fun x hx => by_contra fun h' => hn ⟨x, h', hx⟩
  obtain ⟨k, hk⟩ := hne
  obtain ⟨D, hD, hkD⟩ := hsub k hk
  have hKD : K ⊆ D := by
    by_contra hKD
    obtain ⟨q, hq, hqD⟩ := not_subset.1 hKD
    obtain ⟨x, hx, hxf⟩ := meets_frontier hK (cells_open hS hD) ⟨k, hk, hkD⟩ ⟨q, hq, hqD⟩
    obtain ⟨E, hE, hxE⟩ := hsub x hx
    rw [(cells_open hS hD).frontier_eq] at hxf
    rcases cells_disj hS hW hD hE with rfl | hd
    · exact hxf.2 hxE
    · exact (hd.closure_left (cells_open hS hE)).le_bot ⟨hxf.1, hxE⟩
  obtain ⟨n, X, u, hX, rfl⟩ := hD
  exact h ⟨X, u, hX.2.1, hX.2.2, hKD⟩
end

theorem pt_dense {O : Set Sph} (hO : IsOpen O) : O ⊆ closure (pt '' (pt ⁻¹' O)) := by
  rw [image_preimage_eq_inter_range]
  exact (OnePoint.denseRange_coe (X := ℂ)).open_subset_closure_inter hO

theorem open_two {O : Set Sph} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ a b : ℂ, pt a ∈ O ∧ pt b ∈ O ∧ a ≠ b := by
  have h1 : (pt ⁻¹' O).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact (closure_nonempty_iff.1 ⟨x, pt_dense hO hx⟩).of_image
  obtain ⟨a, ha⟩ := h1
  have ho : IsOpen (pt ⁻¹' O) := hO.preimage OnePoint.continuous_coe
  obtain ⟨b, hb, hab⟩ := (infinite_of_mem_nhds a (ho.mem_nhds ha)).nontrivial.exists_ne a
  exact ⟨a, b, ha, hb, hab.symm⟩

/-- **The loss of variance is a distance in the Dirichlet space.** -/
theorem loss_ge {A O : Window} (hA : ZBAdmissible A) (hOA : O ≤ A) (θ : zsSub (points A)) {M : ℝ}
    (h : ∀ f : zsSub (points O), M ≤ gradEnergy fun z => θ.1 z - f.1 z) :
    M ≤ greenCov (points A) (lap θ) (lap θ) - greenCov (points O) (lap θ) (lap θ) := by
  have hO : ZBAdmissible O := Lib.N26_1Fin.adm_mono hA hOA
  obtain ⟨f, h1, h2⟩ := exists_exhaust hO (lap θ)
  have e1 : greenCov (points A) (lap θ) (lap θ) = ‖gd (up θ)‖ ^ 2 := by
    have h3 : rv A (lap θ) = gd (up θ) := rv_lap hA θ
    rw [← h3]
    exact (norm_rv_sq hA (lap θ)).symm
  have h3 : ∀ n, M ≤ ‖gd (up θ)‖ ^ 2 - 2 * (∫ w, lap θ w * (f n).1 w) + ‖gd (up (f n))‖ ^ 2 := by
    intro n
    have h4 : ⟪gd (up θ), gd (up (f n))⟫ = ∫ w, lap θ w * (f n).1 w :=
      inner_pr_gd (cmTest0 (zsTest (up θ).2)) (up (f n))
    rw [← h4, ← norm_sub_sq_real, ← map_sub, norm_gd_sq]
    exact h (f n)
  have h5 := ge_of_tendsto' ((tendsto_const_nhds.sub (h1.const_mul 2)).add h2) h3
  rw [e1]
  linarith

/-- **P1246.Gap5.** -/
theorem Gap5_of : CriticalFK.P1246.Gap5 := by
  intro S W W₂ s s₂ hS hW hW₂ hO θ hθ
  obtain ⟨hKU, hno⟩ := hO
  have hWv := (hS.1 W hW).1
  have t := P209.sides hWv s
  have t₂ := P209.sides hW₂ s₂
  set K := closure (W₂.side s₂.opp) with hKdef
  have hKc : K = (W₂.side s₂)ᶜ := closure_opp hW₂ s₂
  have hV : ∀ z, z ∈ points (sideWindow W₂ s₂) ↔ pt z ∉ K := fun z => by
    rw [P206.points_side, hKc]; simp
  have hpre : (points (sideWindow W₂ s₂))ᶜ = pt ⁻¹' K := by
    ext z; rw [mem_compl_iff, hV, not_not]; rfl
  obtain ⟨N, hN, hKN, hreach⟩ := hθ
  rw [hpre] at hKN
  have hKd : K ⊆ closure (pt '' (pt ⁻¹' K)) := closure_minimal ((pt_dense t₂.openB).trans
    (closure_mono (image_mono (preimage_mono subset_closure)))) isClosed_closure
  obtain ⟨a, b, ha, hb, hab⟩ := open_two t₂.openB t₂.connB.nonempty
  obtain ⟨y, -, hy, -, -⟩ := open_two t.openB t.connB.nonempty
  have hyU : pt y ∉ W.side s := fun h => t.disj.le_bot ⟨h, hy⟩
  have hcl : IsClosed (⋃₀ cells S W s)ᶜ := (isOpen_sUnion fun D hD => cells_open hS hD).isClosed_compl
  rw [tendsto_atTop]
  intro M
  obtain ⟨L, hL, hLN, hLK, hcap⟩ := capacity isClosed_closure t₂.connB.isPreconnected.closure hKd
    (subset_closure ha) (subset_closure hb) hab hcl
    (compl_conn (fun D hD => cells_open hS hD) (fun D hD => cells_frontier hS hD)
      fun D hD E hE => cells_disj hS hW hD hE)
    (meets_gasket hS hW t₂.connB.isPreconnected.closure t₂.connB.nonempty.closure hno)
    (y := y) (by
      rintro ⟨D, ⟨n, X, u, hX, rfl⟩, hyD⟩
      exact hyU (hX.2.2 hyD))
    (fun h => hyU (hKU h)) hN (hKd.trans hKN) M
  filter_upwards [hreach L hL hLN fun z hz => (hV z).2 fun h => (disjoint_left.1 hLK hz h)] with n hn
  refine loss_ge (Lib.N26_1Fin.adm_mono (P206.side_admissible hWv s) inf_le_left)
    (inf_le_inf_right _ (P1210.childWindow_le _ _ _)) (θ n) fun f => ?_
  have hz1 : ∀ {Q : Window} (g : zsSub (points Q)) z, z ∉ points Q → g.1 z = 0 := fun g z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (g.2.2.2 h)
  refine hcap _ ?_ ?_ (fun z hz => ?_) fun z hz hzΓ => ?_
  · exact ((θ n).2.1.sub f.2.1).of_le (by simp)
  · exact (θ n).2.2.1.sub f.2.2.1
  · rw [hz1 (θ n) z fun h => (hV z).1 h.2 hz, hz1 f z fun h => (hV z).1 h.2 hz, sub_zero]
  · rw [hn z hz, hz1 f z fun h => ?_, sub_zero]
    obtain ⟨m, X, u, hX, hzX⟩ := mem_childWindow h.1
    exact hzΓ ⟨_, ⟨m, X, u, hX, rfl⟩, hzX⟩

#print axioms Gap5_of

end CriticalFK.P1320

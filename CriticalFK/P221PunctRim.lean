import CriticalFK.P221FullRim

/-! Full-cell boundary avoidance also in exterior Dirichlet windows.
The point removed from the source disk is sent to infinity; it cannot
create a finite boundary contact. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 P201

theorem punct_image_closed {D U : Window} {q : ℂ} {f g : ℂ → ℂ}
    (P : Punct D U q f g) {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ points D) : IsClosed (f '' (K \ {q})) := by
  apply isClosed_of_closure_subset
  intro z hz
  have he : ∀ᶠ x in 𝓝[≠] q, f x ∉ closedBall z 1 :=
    P.inf.eventually isBounded_closedBall
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhdsWithin_iff.mp he
  have hC : IsCompact (K \ ball q r) := hK.diff isOpen_ball
  have hCd : K \ ball q r ⊆ points (pn D q) := fun x hx =>
    ⟨hKD hx.1, fun h => hx.2 (h ▸ mem_ball_self hr)⟩
  have hc : IsClosed (f '' (K \ ball q r)) :=
    (hC.image_of_continuousOn (P.hf.1.continuousOn.mono hCd)).isClosed
  have hz' : z ∈ closure ((f '' (K \ {q})) ∩ ball z 1) :=
    isOpen_ball.closure_inter ⟨hz, mem_ball_self zero_lt_one⟩
  have hs : (f '' (K \ {q})) ∩ ball z 1 ⊆ f '' (K \ ball q r) := by
    rintro _ ⟨⟨x, hx, rfl⟩, hfx⟩
    exact ⟨x, ⟨hx.1, fun h => hh ⟨h, hx.2⟩ (ball_subset_closedBall hfx)⟩, rfl⟩
  obtain ⟨x, hx, heq⟩ := (closure_minimal hs hc) hz'
  exact ⟨x, ⟨hx.1, (hCd hx).2⟩, heq⟩

theorem punct_closure_image_inside {D U : Window} {q : ℂ} {f g : ℂ → ℂ}
    (P : Punct D U q f g) {C : Set ℂ}
    (hC : closure C ⊆ points D) : closure (f '' (C \ {q})) ⊆ points U := by
  have hc : IsCompact (closure C) :=
    isCompact_of_isClosed_isBounded isClosed_closure (P.bD.subset hC)
  exact (closure_minimal (image_mono (sdiff_subset_sdiff_left subset_closure))
    (punct_image_closed P hc hC)).trans (by
      rintro _ ⟨x, hx, rfl⟩
      exact P.hf.2.mapsTo ⟨hC hx.1, hx.2⟩)

theorem punct_cells_inside {D U : Window} {q : ℂ} {f g : ℂ → ℂ}
    (P : Punct D U q f g) {A : Layer}
    (hA : ∀ n, CellIndex D A n → closure (points (cell D A n)) ⊆ points D) :
    ∀ n, CellIndex U (tr D U (pn D q) U f g A) n →
      closure (points (cell U (tr D U (pn D q) U f g A) n)) ⊆ points U := by
  intro n hn
  let E := cell U (tr D U (pn D q) U f g A) n
  have hEU : points E ⊆ points U := P202.cell_le' _ _ _
  have hs : g '' points E ⊆ points D \ A.trace := by
    rintro _ ⟨x, hx, rfl⟩
    exact (P201.tr_off P.toU (hEU hx)).mp (P214.cell_subset _ _ _ hx)
  obtain ⟨j, hj, hgj⟩ := P211.conn_in_cell
    ((show (points E).Nonempty from ⟨_, P211.cell_nonempty hn⟩).image g)
    ((P211.cell_preconn _ _ _).image g (P.hg.1.continuousOn.mono hEU)) hs
  have hE : points E ⊆ f '' (points (cell D A j) \ {q}) := by
    intro x hx
    exact ⟨g x, ⟨hgj (mem_image_of_mem g hx), (P.hg.2.mapsTo (hEU hx)).2⟩,
      P.fg x (hEU hx)⟩
  exact (closure_mono hE).trans (punct_closure_image_inside P (hA j hj))

/-- A closed input valid in every domain admitted by the family specification. -/
theorem full_rim_ae {U : Window} (hU : IsDirichletDomain U) (m : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => m * heightGap), P211.Rim (rootNode U m h) := by
  rcases hU with hU | hU
  · exact bounded_rim_ae (Or.inl hU) hU.2 m
  · obtain ⟨D, q, f, g, P⟩ := exists_punct hU
    obtain ⟨E, hE, hEk⟩ := exists_inv P (m * heightGap)
    have ha : 0 < 2 * heightGap := by linarith [heightGap_pos]
    have hab : 2 * heightGap ≤ 2 * heightGap + 2 * heightGap := by linarith [heightGap_pos]
    have hF := P201.U6_1a_new.1.1 D (Or.inl P.dir) (m * heightGap)
      (2 * heightGap) (2 * heightGap) ha ha hab
    have hX := ex_map P (Or.inr hU) hE hEk ha ha hF
    have heq := maps_agree (P201.U6_1a_new.2.1 U (Or.inr hU) (m * heightGap)
      (2 * heightGap) (2 * heightGap) ha ha hab).2 hX
    have hh := pull_ae P (Or.inr hU) hE hEk (bounded_rim_ae (Or.inl P.dir) P.bD m)
    filter_upwards [heq, hh] with h he hh
    intro n hn
    have ht : (fullLayer U m h).trace =
        (tr D U (pn D q) U f g (fullLayer D m (E h))).trace := he.1.symm
    change closure (points (cell U (fullLayer U m h) n)) ⊆ points U
    rw [P201.cell_congr' ht]
    exact punct_cells_inside P hh n ((P201.index_congr ht n).mp hn)

end CriticalFK.P221

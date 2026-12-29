import CriticalFK.P221PlaneFrame

/-! The full layer avoids the original rim. This extracts the strict
interior property from P201's proved half-plane construction, without the
superseded version of S10.U6_1a. -/
noncomputable section
open Set Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P221
open S10 P25

theorem chart_cell_closure_inside {φ : ℂ → ℂ} {U : Window}
    (hφ : SupercriticalConformalCovariance.IsConformalBijection φ (points hWin) (points U))
    {f : SphereMap} (hf : Gd f) (hin : f '' closure half ⊆ half) :
    closure (φ '' V f) ⊆ points U := by
  intro z hz
  have hz' : pt z ∈ closure (pt '' (φ '' V f)) :=
    image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt hz)
  obtain ⟨p, hp, he⟩ := P201.gch_closure hφ hf hin hz'
  have hpin := (P201.half_pt (hin (mem_image_of_mem f hp))).1
  have he' : φ (value (f p)) = z := OnePoint.coe_injective he
  exact he' ▸ hφ.2.mapsTo hpin

theorem constructed_cells_inside {φ : ℂ → ℂ} {U : Window}
    (hφ : SupercriticalConformalCovariance.IsConformalBijection φ (points hWin) (points U))
    {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) {m : ℂ → ℝ} {c : ℝ}
    (hch : ∀ x ∈ D, ∃ f, Gd f ∧ connectedComponentIn D x = V f ∧
      f '' closure half ⊆ half) :
    ∀ n, CellIndex U (mkL U φ c D m) n →
      closure (points (cell U (mkL U φ c D m) n)) ⊆ points U := by
  intro n hn
  have hr := hn.1
  rw [mkL_off hφ hD hDH] at hr
  obtain ⟨x, hx, he⟩ := hr
  obtain ⟨f, hf, hc, hi⟩ := hch x hx
  have hcell : points (cell U (mkL U φ c D m) n) = φ '' V f := by
    rw [P202.points_cell hn, mkL_off hφ hD hDH, ← he, P201.cc_image hφ hDH hx, hc]
  rw [hcell]
  exact chart_cell_closure_inside hφ hf hi

/-- Every full cell in a bounded Dirichlet domain has closure inside that
domain. The domain need not itself have a Jordan boundary. -/
theorem full_cells_inside_ae {U : Window} (hU : BoundedDisk U) (c : ℝ)
    {F : Fld U → Layer} (hF : TwoValuedMap U c (2 * lm4) (2 * lm4) F) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ n, CellIndex U (F h) n →
      closure (points (cell U (F h) n)) ⊆ points U := by
  have hl := lm4_pos
  have hP := P201.Tz_ok.prob
  obtain ⟨φ, hφ⟩ := exists_chart hU
  have hA : volume (φ '' H) ≠ ∞ := by
    rw [show φ '' H = points U from hφ.2.image_eq]
    exact hU.2.measure_lt_top.ne
  refine Rgn.transfer hφ hU P201.Tz_rgn (by linarith) (by linarith)
    (show 2 * lm4 ≤ 2 * lm4 + 2 * lm4 by linarith) c hF
    (p := fun A => ∀ n, CellIndex U A n → closure (points (cell U A n)) ⊆ points U)
    (fun A A' he _ h n hn => ?_) ?_
  · rw [← P201.cell_congr' he]
    exact h n ((P201.index_congr he n).2 hn)
  · filter_upwards [P201.ae_picture hφ.1 hφ.2.injOn hA] with ω hω
    apply constructed_cells_inside hφ (P201.Tz_rgn.op ω) (P201.Tz_rgn.sub ω)
    intro x hx
    obtain ⟨ν, hν⟩ := mem_iUnion.1 hx
    obtain ⟨hν, hxν⟩ := mem_iUnion.1 hν
    exact ⟨_, P201.Tz_ok.gd ν ω, P201.cc_rg P201.Tz_ok hν hxν, hω.1 ν hν⟩

theorem bounded_rim_ae {U : Window} (hU : IsDirichletDomain U)
    (hb : Bornology.IsBounded (points U)) (m : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => m * heightGap), P211.Rim (rootNode U m h) := by
  exact full_cells_inside_ae (P201.bounded_disk hU hb) (m * heightGap)
    (P201.U6_1a_new.1.1 U hU _ _ _ (by linarith [lm4_pos])
      (by linarith [lm4_pos]) (by
        change 2 * heightGap ≤ 2 * heightGap + 2 * heightGap
        linarith [heightGap_pos]))

end CriticalFK.P221

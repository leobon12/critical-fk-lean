import CriticalFK.P471TourCuts
import CriticalFK.P214Sweep

/-! A tour's filling is bounded and is avoided until the tour has ended. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44

theorem image_region_open {U V C : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hd : DifferentiableOn ℂ f U)
    (hb : BijOn f U V) (hC : IsOpen C) (hsub : C ⊆ U) : IsOpen (f '' C) := by
  obtain ⟨hi, -, hif, hfi⟩ := P110.inv_facts hU hd hb
  have he : f '' C = V ∩ Function.invFunOn f U ⁻¹' C := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hb.mapsTo (hsub hx), by
        change Function.invFunOn f U (f x) ∈ C
        rwa [hif _ (hsub hx)]⟩
    · rintro ⟨hz, hx⟩
      exact ⟨_, hx, hfi z hz⟩
  exact he ▸ hi.continuousOn.isOpen_inter_preimage hV hC

theorem filling_inside (h : HField) (n : ℕ) : filling h n ⊆ IGBlueprint.H := by
  rintro z ⟨x, hx, rfl⟩
  exact toHalf_bij.mapsTo (interior_subset (P214.cell_subset _ _ _ hx).1)

theorem filling_open (h : HField) (n : ℕ) : IsOpen (filling h n) :=
  image_region_open isOpen_ball QuantumZipper.isOpen_H toHalf_diff toHalf_bij
    (S10.cell _ _ _).isOpen (fun _ hx => interior_subset (P214.cell_subset _ _ _ hx).1)

theorem filling_connected (h : HField) (n : ℕ) : IsPreconnected (filling h n) :=
  (P211.cell_preconn _ _ _).image _
    (toHalf_diff.continuousOn.mono (fun _ hx => interior_subset (P214.cell_subset _ _ _ hx).1))

theorem filling_nonempty {h : HField} {n : ℕ} (hn : Met h n) :
    (filling h n).Nonempty := ⟨_, mem_image_of_mem _ (P211.cell_nonempty hn.1)⟩

theorem filling_disjoint (h : HField) {m n : ℕ} (hne : m ≠ n) :
    Disjoint (filling h m) (filling h n) := by
  refine disjoint_left.2 ?_
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have he' := toHalf_bij.injOn (interior_subset (P214.cell_subset _ _ _ hy).1)
    (interior_subset (P214.cell_subset _ _ _ hx).1) he
  exact hne (P202.cell_unique hx (he' ▸ hy))

theorem ring_off_filling (h : HField) (m n : ℕ) : Disjoint (ring h m) (filling h n) := by
  by_cases he : m = n
  · subst m
    exact disjoint_left.2 fun z hz hz' => hz.2 (by simpa only [(filling_open h n).interior_eq] using hz')
  · exact disjoint_left.2 fun z hz hz' =>
      (closure_minimal (disjoint_left.1 (filling_disjoint h he))
        (filling_open h n).isClosed_compl (frontier_subset_closure hz)) hz'

variable {h : HField} {g : Geometry}

theorem filling_compact {n : ℕ} {a b : ℝ≥0} (H : IsTour h g) (T : Tours h g n a b) :
    IsCompact (closure (filling h n)) := by
  have hk : IsCompact (frontier (filling h n)) := by
    change IsCompact (ring h n)
    rw [← T.onto]
    exact isCompact_Icc.image H.full.1
  obtain ⟨r, hr, hsub⟩ := hk.isBounded.subset_ball_lt 0 (0 : ℂ)
  have hsub' := IGBlueprint.Lib.N15_5.subset_closedBall_of_frontier
    (filling_open h n) (filling_inside h n) (x := 0) hr (hsub.trans ball_subset_closedBall)
  exact (isBounded_closedBall.subset hsub').isCompact_closure

theorem trunk_off_before_contact (H : IsTour h g) (hc : Continuous g.trunk)
    {n : ℕ} {u : ℝ≥0} (hu : u ≤ contact h n) : g.trunk u ∉ filling h n := by
  intro hin
  have h0 : g.trunk 0 = 0 := by
    have ho : ¬ InTour g 0 := by rintro ⟨j, a, b, hj, ha, hb⟩; exact not_lt_of_ge zero_le ha
    rw [← H.clock.2.2.1, ← (H.off 0 ho).1]
    exact H.fine.gen.full0
  have h0off : g.trunk 0 ∉ filling h n := by
    rw [h0]
    exact fun hx => lt_irrefl (0 : ℝ) (filling_inside h n hx)
  obtain ⟨z, ⟨t, ht, rfl⟩, htr⟩ := P211.meets_frontier
    (isPreconnected_Icc.image _ hc.continuousOn) (filling_open h n)
    ⟨g.trunk u, mem_image_of_mem _ ⟨zero_le, le_rfl⟩, hin⟩
    ⟨g.trunk 0, mem_image_of_mem _ ⟨le_rfl, zero_le⟩, h0off⟩
  have htu : t < u := lt_of_le_of_ne ht.2 (by
    intro he
    subst t
    exact htr.2 (by simpa only [(filling_open h n).interior_eq] using hin))
  have hct : contact h n ≤ t := csInf_le (OrderBot.bddBelow _) (by
    change trunkAt h t ∈ ring h n
    rwa [← H.trunk])
  exact htu.not_ge (hu.trans hct)

theorem full_off_until_tour (H : IsTour h g) (hc : Continuous g.trunk)
    {n : ℕ} {a b : ℝ≥0} (T : Tours h g n a b) :
    ∀ t ≤ b, g.full t ∉ filling h n := by
  intro t ht
  by_cases hi : InTour g t
  · obtain ⟨j, c, e, hj, hce⟩ := hi
    obtain ⟨m, hm, T'⟩ := H.tours j c e hj
    exact fun hx => disjoint_left.1 (ring_off_filling h m n)
      (T'.onto ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hce)) hx
  · rw [(H.off t hi).1]
    apply trunk_off_before_contact H hc
    exact (H.clock.2.1 ht).trans_eq (T.still b ⟨T.lt.le, le_rfl⟩)

#print axioms full_off_until_tour
end CriticalFK.P471

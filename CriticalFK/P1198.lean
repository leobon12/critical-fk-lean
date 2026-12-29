import CriticalFK.P1198Field
import CriticalFK.P1121Geom

/-! P1198: the forest under a generator. The tree is the image of the tree,
all heights are raised by one period multiple. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1198
open S10 P801 P203 P1018 P1064

theorem frontier_side {W : S10.Wall} (hW : W.Valid) (s : Side) :
    frontier (W.side s) = W.loop.trace := by
  obtain ⟨B, hB⟩ := P205.side_twoSides hW s
  exact hB.frontierA

theorem frontier_push (g : Generator) {W : S10.Wall} (hW : W.Valid)
    (h0 : g.homeo.symm (pt 0) ∉ W.loop.trace) (hp : g.homeo.symm pole ∉ W.loop.trace)
    (s : Side) : frontier (g.homeo '' W.side s) ⊆ onSphere deletedPlane := by
  rw [← g.homeo.image_frontier, frontier_side hW s]
  rintro _ ⟨x, hx, rfl⟩
  rcases he : g.homeo x with _ | z
  · exact (hp (by rwa [show pole = g.homeo x from he.symm, g.homeo.symm_apply_apply])).elim
  · refine ⟨z, ?_, rfl⟩
    rw [Lib.N35_1.points_deletedPlane]
    rintro rfl
    exact h0 (by rwa [show pt 0 = g.homeo x from he.symm, g.homeo.symm_apply_apply])

theorem fullLevel_push (g : Generator) {h k : PlaneField} {m : ℤ}
    (hr : Reads g h k ((m : ℝ) * commonPeriod)) {W : S10.Wall} (hW : W.Valid)
    (h0 : g.homeo.symm (pt 0) ∉ W.loop.trace) (hp : g.homeo.symm pole ∉ W.loop.trace)
    {c : ℝ} (hc : FullLevel h W c) :
    FullLevel k (mapWall g.homeo W) (c + (m : ℝ) * commonPeriod) := by
  obtain ⟨⟨j, hj⟩, hs⟩ := hc
  refine ⟨⟨j + m, ?_⟩, fun s => ?_⟩
  · change _ = integerHeight W.level + _
    rw [hj]; push_cast; ring
  · rw [sideHeight_add, side_mapWall g.homeo hW s]
    exact fullTrace_push g hr (frontier_push g hW h0 hp s) (hs s)

theorem realSideMean_push (g : Generator) {h k : PlaneField} {m : ℤ}
    (hr : Reads g h k ((m : ℝ) * commonPeriod)) {W : S10.Wall} (hW : W.Valid)
    (h0 : g.homeo.symm (pt 0) ∉ W.loop.trace) (hp : g.homeo.symm pole ∉ W.loop.trace)
    (hl : ∃ c, FullLevel h W c) (s : Side) :
    realSideMean k (mapWall g.homeo W) s = realSideMean h W s + (m : ℝ) * commonPeriod := by
  obtain ⟨c, hc⟩ := hl
  have hW' : (mapWall g.homeo W).Valid := P204.wallImage_valid g.homeo hW
  have h1 := P205.level_unique (isActualLevel_actual hW ⟨c, hc⟩) (isActualLevel_of_full hW hc)
  have hc' := fullLevel_push g hr hW h0 hp hc
  have h2 := P205.level_unique (isActualLevel_actual hW' ⟨_, hc'⟩) (isActualLevel_of_full hW' hc')
  unfold realSideMean
  rw [h1, h2, sideHeight_add]

/-- Null sets of the plane chart stay null. -/
theorem null_push (g : Generator) (Y : Set ST3.Sphere) (h : volume (pt ⁻¹' Y) = 0) :
    volume (pt ⁻¹' (g.homeo.symm ⁻¹' Y)) = 0 := by
  have hd : DifferentiableOn ℂ (fwd g) (pt ⁻¹' Y ∩ {0}ᶜ) :=
    fun z hz => (fwd_diff g hz.2).differentiableWithinAt
  have h1 : volume (fwd g '' (pt ⁻¹' Y ∩ {0}ᶜ)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hd.restrictScalars ℝ) (measure_mono_null inter_subset_left h)
  refine measure_mono_null (fun z hz => ?_)
    (measure_union_null h1 (measure_union_null (measure_singleton (0 : ℂ))
      (measure_singleton (fwd g 0))))
  by_cases hz0 : z = 0
  · exact Or.inr (Or.inl hz0)
  by_cases hb : g.backCoord z = 0
  · exact Or.inr (Or.inr (by rw [mem_singleton_iff, ← hb, fwd_back]))
  · refine Or.inl ⟨g.backCoord z, ⟨?_, hb⟩, fwd_back g z⟩
    show pt _ ∈ Y
    rw [← symm_pt g hz0]
    exact hz

/-- No vertex is renamed. -/
theorem ren_id (D : JordanHierarchy) :
    P1121.Ren D D.tree.active (fun s => s) (fun _ i => i) where
  root := D.root_active
  par := D.tree.parent_active
  nil _ := Iff.rfl
  cons _ _ := rfl
  act _ h := h
  bij _ _ := bijOn_id _
  inj := injOn_id _

theorem jordan_pre (g : Generator) (D : JordanHierarchy) (s : Address) (hs : s ≠ [])
    (ha : D.tree.active s) : JordanDisk (g.homeo.symm ⁻¹' D.tree.domain s) := by
  rw [← g.homeo.image_eq_preimage_symm]
  exact jordan_push g (D.jordan s hs ha)

theorem sideForest_push (g : Generator) {p : Bool} {h k : PlaneField} {S : WallSystem} {m : ℤ}
    (hr : Reads g h k ((m : ℝ) * commonPeriod)) (hS : ValidSystem p S)
    (h0 : Avoids (g.homeo.symm (pt 0)) S) (hp : Avoids (g.homeo.symm pole) S)
    (hl : ∀ W, Occurs S W → ∃ c, FullLevel h W c)
    {W : S10.Wall} (hW : Occurs S W) {s : Side} (hf : SideForest h S W s) :
    SideForest k (mapSystem g.homeo S) (mapWall g.homeo W) s := by
  obtain ⟨D, ⟨h1, h2, h3, h4⟩, h5, h6⟩ := hf
  have mean : ∀ V, Occurs S V → ∀ t, realSideMean k (mapWall g.homeo V) t =
      realSideMean h V t + (m : ℝ) * commonPeriod := fun V hV t =>
    realSideMean_push g hr (hS.1 V hV).1 (h0 V hV) (hp V hV) (hl V hV) t
  have side : ∀ V, Occurs S V → ∀ t, (mapWall g.homeo V).side t =
      g.homeo.symm ⁻¹' V.side t := fun V hV t => by
    rw [side_mapWall g.homeo (hS.1 V hV).1, g.homeo.image_eq_preimage_symm]
  let E := P1121.moved (ren_id D) g.homeo.symm (jordan_pre g D)
  obtain ⟨n1, n2⟩ := P1121.moved_regular (ren_id D) g.homeo.symm (jordan_pre g D)
    (null_push g) ⟨h5, h6⟩
  refine ⟨raise E ((m : ℝ) * commonPeriod), ⟨?_, ?_, ?_, ?_⟩, n1, ?_⟩
  · change g.homeo.symm ⁻¹' D.tree.domain [] = _
    rw [h1, side W hW]
  · change D.height [] + _ = _
    rw [h2, mean W hW]
  · intro a ha hact
    obtain ⟨V, t, hV, hVt, hm⟩ := h3 a ha hact
    refine ⟨mapWall g.homeo V, t, occurs_mapSystem hV, ?_, ?_⟩
    · rw [side V hV, hVt]; rfl
    · rw [mean V hV, hm]; rfl
  · rintro _ ⟨n, hn⟩ hsub
    obtain ⟨V, hV, rfl⟩ := (P1063.mapSystem_eq_some g.homeo).1 hn
    have hV' : Occurs S V := ⟨n, hV⟩
    have hsub' : V.loop.trace ⊆ W.side s := by
      change (V.loop.map g.homeo).trace ⊆ _ at hsub
      rwa [P38.loop_map_trace, side_mapWall g.homeo (hS.1 W hW).1,
        image_subset_image_iff g.homeo.injective] at hsub
    obtain ⟨a, t, ha, hact, he⟩ := h4 V hV' hsub'
    refine ⟨a, t, ha, hact, ?_⟩
    rw [side V hV', he]; rfl
  · intro a ha σ hσ
    refine (n2 a ha σ hσ).mono fun i hi => ⟨hi.1, ?_⟩
    change E.height (i :: a) + _ = E.height a + _ + _
    rw [hi.2]
    ring

theorem Gap5_of : CriticalFK.P1064.Gap5 := by
  intro p g J S h k hS _ _ h0 hp hh hk ⟨hl, hs⟩
  obtain ⟨m, hr⟩ := exists_reads g hh hk
  constructor
  · rintro _ ⟨n, hn⟩
    obtain ⟨W, hW, rfl⟩ := (P1063.mapSystem_eq_some g.homeo).1 hn
    obtain ⟨c, hc⟩ := hl W ⟨n, hW⟩
    exact ⟨_, fullLevel_push g hr (hS.1 W ⟨n, hW⟩).1 (h0 W ⟨n, hW⟩) (hp W ⟨n, hW⟩) hc⟩
  · rintro _ ⟨n, hn⟩ s hroot
    obtain ⟨W, hW, rfl⟩ := (P1063.mapSystem_eq_some g.homeo).1 hn
    have hW' : Occurs S W := ⟨n, hW⟩
    refine sideForest_push g hr hS h0 hp hl hW' (hs W hW' s fun h => hroot ?_)
    rw [side_mapWall g.homeo (hS.1 W hW').1]
    exact mem_image_of_mem _ h

end CriticalFK.P1198

#print axioms CriticalFK.P1198.Gap5_of

import CriticalFK.P490Exit
import CriticalFK.P365Hull
import CriticalFK.S48DefsLevel

/-! P490: the closed side of a frame is the closed disc; the ring is near the circle. -/
noncomputable section
open Set Topology Metric
open scoped Classical unitInterval
namespace CriticalFK.P490
open ST1 S03 I01 S48 P84

variable {D : S08.Filling}

theorem outer_connected : IsPreconnected (closedDiscᶜ : Set ST3.Sphere) := by
  have h1 : IsPreconnected ((OnePoint.some : ℂ → ST3.Sphere) '' (closedBall (0:ℂ) 1)ᶜ) :=
    (P365.compl_closedBall 0 zero_le_one).image _ OnePoint.continuous_coe.continuousOn
  have hsub : (OnePoint.some : ℂ → ST3.Sphere) '' (closedBall (0:ℂ) 1)ᶜ ⊆ closedDiscᶜ := by
    rintro _ ⟨w, hw, rfl⟩ ⟨u, hu, he⟩
    exact hw (OnePoint.coe_injective he ▸ hu)
  refine h1.subset_closure hsub fun x hx => ?_
  rw [_root_.mem_closure_iff]
  intro V hV hxV
  have hC : IsClosed closedDisc := ((isCompact_closedBall (0:ℂ) 1).image OnePoint.continuous_coe).isClosed
  obtain ⟨w, hw⟩ := (OnePoint.denseRange_coe (X := ℂ)).exists_mem_open (hV.inter hC.isOpen_compl) ⟨x, hxV, hx⟩
  exact ⟨_, hw.1, w, fun h => hw.2 ⟨w, h, rfl⟩, rfl⟩

theorem disc_closed : IsClosed closedDisc := ((isCompact_closedBall (0:ℂ) 1).image OnePoint.continuous_coe).isClosed

theorem plane_some (w : ℂ) : plane (OnePoint.some w) = w := rfl

theorem plane_mem {x : ST3.Sphere} (h : x ∈ closedDisc) : plane x ∈ closedBall (0:ℂ) 1 := by
  obtain ⟨w, hw, rfl⟩ := h; exact hw

theorem some_plane {x : ST3.Sphere} (h : x ∈ closedDisc) : OnePoint.some (plane x) = x := by
  obtain ⟨w, hw, rfl⟩ := h; rfl

theorem plane_continuous : ContinuousOn plane closedDisc := by
  rintro _ ⟨w, hw, rfl⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [OnePoint.continuousAt_coe]
  exact continuousAt_id

theorem plane_uniform {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x ∈ closedDisc, ∀ y ∈ closedDisc, dist x y < δ →
    dist (plane x) (plane y) < ε :=
  Metric.uniformContinuousOn_iff.1 (disc_closed.isCompact.uniformContinuousOn_of_continuous plane_continuous) ε hε

/-- **The closed side of a frame is the closed disc.** -/
theorem frame_side (F : Frame D) (v : Cap F.cap) : F.place v ∈ closedDisc ↔ v ∈ capSide F.cap := by
  let X := interfaceTrace (mp F.cap).1.val (mp F.cap).2 (capLoop F.cap)
  have hX : F.place '' X = OnePoint.some '' sphere (0:ℂ) 1 := F.seam
  have hred : redPoint F.cap ∈ Xᶜ := fun h => by
    have : F.place (redPoint F.cap) ∈ OnePoint.some '' sphere (0:ℂ) 1 := hX ▸ mem_image_of_mem _ h
    rw [F.outer] at this
    obtain ⟨w, -, hw⟩ := this
    exact OnePoint.coe_ne_infty w hw
  have h1 : F.place '' connectedComponentIn Xᶜ (redPoint F.cap) =
      connectedComponentIn (OnePoint.some '' sphere (0:ℂ) 1)ᶜ OnePoint.infty := by
    rw [F.place.image_connectedComponentIn hred, F.outer, image_compl_eq F.place.bijective, hX]
  have h2 : connectedComponentIn (OnePoint.some '' sphere (0:ℂ) 1)ᶜ (OnePoint.infty : ST3.Sphere) = closedDiscᶜ := by
    have hinf : (OnePoint.infty : ST3.Sphere) ∈ closedDiscᶜ := by rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
    have hsub : (closedDiscᶜ : Set ST3.Sphere) ⊆ (OnePoint.some '' sphere (0:ℂ) 1)ᶜ :=
      compl_subset_compl.2 (image_mono sphere_subset_closedBall)
    apply Subset.antisymm
    · refine isPreconnected_connectedComponentIn.subset_right_of_subset_union
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_ball (x := (0:ℂ)) (ε := 1))) disc_closed.isOpen_compl ?_ ?_
        ⟨_, mem_connectedComponentIn (hsub hinf), hinf⟩
      · rw [disjoint_left]
        rintro _ ⟨w, hw, rfl⟩ h
        exact h ⟨w, ball_subset_closedBall hw, rfl⟩
      · refine (connectedComponentIn_subset _ _).trans fun x hx => ?_
        by_cases h : x ∈ closedDisc
        · obtain ⟨w, hw, rfl⟩ := h
          refine .inl ⟨w, lt_of_le_of_ne hw fun h => hx ⟨w, h, rfl⟩, rfl⟩
        · exact .inr h
    · exact outer_connected.subset_connectedComponentIn hinf hsub
  change _ ↔ v ∈ (connectedComponentIn Xᶜ (redPoint F.cap))ᶜ
  rw [h2] at h1
  rw [mem_compl_iff, ← F.place.injective.mem_set_image, h1, mem_compl_iff, not_not]

theorem circle_ring (F : Frame D) {w : ℂ} (hw : ‖w‖ = 1) : F.place.symm (OnePoint.some w) ∉ inner F.cap := by
  have h1 : (OnePoint.some w : ST3.Sphere) ∈ F.place '' interfaceTrace (mp F.cap).1.val (mp F.cap).2 (capLoop F.cap) := by
    rw [F.seam]; exact ⟨w, by simpa using hw, rfl⟩
  obtain ⟨x, ⟨u, hu, s, hs⟩, hx⟩ := h1
  rw [← hx, Homeomorph.symm_apply_apply]
  exact fun h => h u _ hs.symm ((ring_comp F.exact u).1 hu)

theorem ring_name {J : JoinedDisk D.1 D.2} {t : Flag (ST4.size J.index)} (h : Ring J t) :
    ∃ i s, ringFlag J i s = some t := by
  obtain ⟨⟨⟨i, hi⟩, s⟩, h⟩ := h
  refine ⟨i, s, ?_⟩
  unfold ringFlag
  have : J.darts.symm (.inr (⟨i, hi⟩, s)) = .inl t := by rw [← h, Equiv.symm_apply_apply]
  rw [dite_eq_left hi, this]

/-- All ring flags are near a point of the circle, in the plane. -/
def RingNear (ε : ℝ) (F : Frame D) : Prop := ∀ t, Ring F.cap t → ∃ w : ℂ, ‖w‖ = 1 ∧
  ∀ p, spot F.cap t p ∈ capSide F.cap → dist (plane (F.place (spot F.cap t p))) w < ε

theorem ring_near {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (D : S08.Filling) (F : Frame D) (y : LoopDisk),
    (∀ t, ‖y.label t‖ = 1) → BoundaryNear δ F y → RingNear ε F := by
  obtain ⟨δ, hδ, h⟩ := plane_uniform hε
  refine ⟨δ, hδ, fun D F y hy hB t ht => ?_⟩
  obtain ⟨i, s, hi⟩ := ring_name ht
  refine ⟨_, hy (i / D.1), fun p hp => ?_⟩
  have h1 := (frame_side F _).2 hp
  exact h _ h1 _ ⟨_, mem_closedBall_zero_iff.2 (hy _).le, rfl⟩ (hB i s t hi p h1)

variable {J : JoinedDisk D.1 D.2} {P : Piece D} {G : Cap J → ℂ} {φ : ℂ → ℂ} {ε r δ : ℝ} {z w w₀ : ℂ}

theorem limit_continuous (F : Frame D) (hφ : ContinuousOn φ (closedBall 0 1)) :
    ContinuousOn (fun v => φ (plane (F.place v))) (capSide F.cap) :=
  hφ.comp (plane_continuous.comp F.place.continuous.continuousOn fun v hv => (frame_side F v).2 hv)
    fun v hv => plane_mem ((frame_side F v).2 hv)

/-- A segment of the closed disc, read in the frame. -/
def framePath (F : Frame D) (u w : ℂ) : Path (F.place.symm (OnePoint.some u)) (F.place.symm (OnePoint.some w)) where
  toFun s := F.place.symm (OnePoint.some (AffineMap.lineMap u w s.val))
  continuous_toFun := F.place.symm.continuous.comp (OnePoint.continuous_coe.comp
    ((AffineMap.lineMap_continuous (R := ℝ)).comp continuous_subtype_val))
  source' := by simp
  target' := by simp

theorem framePath_plane (F : Frame D) (u w : ℂ) (s : I) :
    plane (F.place (framePath F u w s)) = AffineMap.lineMap u w s.val := by
  change plane (F.place (F.place.symm _)) = _
  rw [Homeomorph.apply_symm_apply]; rfl

theorem line_dist (u w : ℂ) (s : I) : dist (AffineMap.lineMap u w s.val : ℂ) w ≤ dist u w := by
  rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (by linarith [s.2.2])]
  exact mul_le_of_le_one_left dist_nonneg (by linarith [s.2.1])

/-- **Near the circle**: a point of the piece whose limit coordinate is near `w`, `|w| = 1`. -/
theorem frame_exit (hJ : J.Exact) (hP : Sub D P) (F : Frame P.filling) (hφ : ContinuousOn φ (closedBall 0 1))
    (hG : ∀ v y, Rel J P F.cap v y → dist (G y) (φ (plane (F.place v))) < ε)
    (hw : ‖w‖ = 1) (hδ : ∀ u ∈ closedBall (0:ℂ) 1, dist u w < 3 * δ → dist (φ u) z < r) (hR : RingNear δ F)
    {v : Cap F.cap} (hv : v ∈ capSide F.cap) (hvw : dist (plane (F.place v)) w < δ) {y : Cap J} (hy : Rel J P F.cap v y) :
    ∃ b, Slot P.filling.2 b ∧ ∃ x, (x = origin J (P.dart b) ∨
      x = origin J (diskFlip D.2 (P.dart b))) ∧ JoinedIn (W J G z (r + ε)) y x := by
  have hd := (frame_side F v).2 hv
  have hv' : F.place.symm (OnePoint.some (plane (F.place v))) = v := by rw [some_plane hd, Homeomorph.symm_apply_apply]
  have hpos : 0 < δ := dist_nonneg.trans_lt hvw
  have hwb : w ∈ closedBall (0:ℂ) 1 := by simp [hw]
  have hseg : ∀ s : I, (AffineMap.lineMap (plane (F.place v)) w s.val : ℂ) ∈ closedBall (0:ℂ) 1 := fun s =>
    (convex_closedBall (0:ℂ) 1).lineMap_mem (plane_mem hd) hwb s.2
  refine exit_walk (H := fun v => φ (plane (F.place v))) hJ F.exact hP hG (limit_continuous F hφ)
    ((framePath F (plane (F.place v)) w).cast hv'.symm rfl) (fun s => ?_) (circle_ring F hw) (fun t ht s p hp q hq => ?_) hy
  · change dist (φ (plane (F.place (framePath F _ w s)))) z < r
    rw [framePath_plane]
    exact hδ _ (hseg s) ((line_dist _ _ s).trans_lt (by linarith))
  · have hp : spot F.cap t p = framePath F (plane (F.place v)) w s := hp
    obtain ⟨x, -, hx⟩ := hR t ht
    have h1 := hx q hq
    have h2 := hx p ((frame_side F _).1 (by
      rw [hp]; exact ⟨_, hseg s, by rw [← framePath_plane F, some_plane]; exact ⟨_, hseg s, by
        change _ = F.place (F.place.symm _); rw [Homeomorph.apply_symm_apply]⟩⟩))
    rw [hp, framePath_plane] at h2
    refine hδ _ (plane_mem ((frame_side F _).2 hq)) ?_
    have h3 := line_dist (plane (F.place v)) w s
    have h4 := dist_triangle (plane (F.place (spot F.cap t q))) x (AffineMap.lineMap (plane (F.place v)) w s.val)
    have h5 := dist_triangle (plane (F.place (spot F.cap t q))) (AffineMap.lineMap (plane (F.place v)) w s.val : ℂ) w
    rw [dist_comm] at h2
    linarith

/-- **Away from the circle**: two points of the piece near one point `w`, `|w| < 1`. -/
theorem frame_inside (hJ : J.Exact) (hP : Sub D P) (F : Frame P.filling)
    (hG : ∀ v y, Rel J P F.cap v y → dist (G y) (φ (plane (F.place v))) < ε)
    (hw : ‖w‖ + 2 * δ ≤ 1) (hδ : ∀ u ∈ closedBall (0:ℂ) 1, dist u w < δ → dist (φ u) z < r) (hR : RingNear δ F)
    {v v' : Cap F.cap} (hv : v ∈ capSide F.cap) (hv' : v' ∈ capSide F.cap) (hvw : dist (plane (F.place v)) w < δ)
    (hvw' : dist (plane (F.place v')) w < δ) {y y' : Cap J} (hy : Rel J P F.cap v y) (hy' : Rel J P F.cap v' y') :
    JoinedIn (W J G z (r + ε)) y y' := by
  have hd := (frame_side F v).2 hv
  have hd' := (frame_side F v').2 hv'
  have e : F.place.symm (OnePoint.some (plane (F.place v))) = v := by rw [some_plane hd, Homeomorph.symm_apply_apply]
  have e' : F.place.symm (OnePoint.some (plane (F.place v'))) = v' := by rw [some_plane hd', Homeomorph.symm_apply_apply]
  have hpos : 0 < δ := dist_nonneg.trans_lt hvw
  have hseg : ∀ s : I, (AffineMap.lineMap (plane (F.place v)) (plane (F.place v')) s.val : ℂ) ∈ ball w δ := fun s =>
    (convex_ball w δ).lineMap_mem hvw hvw' s.2
  have hnorm : ∀ {u : ℂ}, dist u w < δ → ‖u‖ < 1 - δ := fun {u} hu => by
    have := norm_sub_norm_le u w; rw [← dist_eq_norm] at this; linarith
  let γ := (framePath F (plane (F.place v)) (plane (F.place v'))).cast e.symm e'.symm
  have hγ : ∀ s, plane (F.place (γ s)) = AffineMap.lineMap (plane (F.place v)) (plane (F.place v')) s.val :=
    framePath_plane F _ _
  refine inside_walk (H := fun v => φ (plane (F.place v))) (K := range γ) hJ F.exact hP hG ?_ ?_ ⟨γ, fun s => ⟨s, rfl⟩⟩ hy hy'
  · rintro _ ⟨s, rfl⟩ t p hp ht
    obtain ⟨x, hx1, hx⟩ := hR t ht
    have h1 : γ s ∈ capSide F.cap := (frame_side F _).1 ⟨_, by
      have := hnorm (hseg s); rw [mem_closedBall_zero_iff]; linarith, by
        change _ = F.place (F.place.symm _); rw [Homeomorph.apply_symm_apply]⟩
    have h2 := hx p (hp ▸ h1)
    rw [hp, hγ] at h2
    have h3 := hnorm (hseg s)
    have h4 := norm_sub_norm_le x (AffineMap.lineMap (plane (F.place v)) (plane (F.place v')) s.val : ℂ)
    rw [← dist_eq_norm, dist_comm] at h4
    linarith
  · rintro _ ⟨s, rfl⟩
    simp only [hγ]
    exact hδ _ (by have := hnorm (hseg s); rw [mem_closedBall_zero_iff]; linarith) (hseg s)

end CriticalFK.P490

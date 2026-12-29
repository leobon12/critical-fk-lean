import CriticalFK.S48StatementsLevel
import CriticalFK.S48StatementsFinite
import CriticalFK.P192JordanBase

/-! Compact chart images and uniform estimates for the one-level comparison. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P491
open S48

lemma ext_continuous (φ : S07.ClosureMap) : ContinuousOn (ext φ) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert φ.continuous using 1
  funext z
  simp [S48.ext, z.property]

lemma ext_image_compact (φ : S07.ClosureMap) {K : Set ℂ} (hK : IsCompact K) :
    IsCompact (ext φ '' K) := by
  by_cases h : K ⊆ closedBall 0 1
  · exact hK.image_of_continuousOn ((ext_continuous φ).mono h)
  · have he : ext φ '' K = ext φ '' (K ∩ closedBall 0 1) ∪ {0} := by
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        by_cases hb : u ∈ closedBall (0 : ℂ) 1
        · exact Or.inl ⟨u, ⟨hu, hb⟩, rfl⟩
        · exact Or.inr (by simp [S48.ext, hb])
      · rintro (⟨u, hu, rfl⟩ | rfl)
        · exact ⟨u, hu.1, rfl⟩
        · obtain ⟨u, hu, hb⟩ := not_subset.1 h
          exact ⟨u, hu, by simp [S48.ext, hb]⟩
    rw [he]
    exact ((hK.inter_right isClosed_closedBall).image_of_continuousOn
      ((ext_continuous φ).mono inter_subset_right)).union (isCompact_singleton)

lemma frame_side (hcap : S48.CapSphere) {D : S08.Filling} (hD : 0 < D.1) (F : Frame D) :
    F.place '' capSide F.cap = closedDisc := by
  obtain ⟨_, _, hr, B, hB, hBD⟩ := (hcap D hD).2 F.cap F.exact
  have hc : redPoint F.cap ∉ ST1.interfaceTrace
      (ST1.representative F.cap.sample.1).1.val
      (ST1.representative F.cap.sample.1).2 (capLoop F.cap) := by
    exact connectedComponentIn_subset _ _ (not_not.1 hr)
  have hF := F.place.image_connectedComponentIn (show redPoint F.cap ∈ (ST1.interfaceTrace
    (ST1.representative F.cap.sample.1).1.val
    (ST1.representative F.cap.sample.1).2 (capLoop F.cap))ᶜ from hc)
  have hBb : B.place '' capSide B.cap =
      (connectedComponentIn (OnePoint.some '' sphere (0 : ℂ) 1)ᶜ
        (OnePoint.infty : ST3.Sphere))ᶜ := by
    unfold capSide
    rw [image_compl_eq B.place.bijective, B.place.image_connectedComponentIn]
    · rw [image_compl_eq B.place.bijective, B.seam, B.outer]
    · change redPoint B.cap ∉ _
      rw [hB]
      exact hc
  rw [hBD] at hBb
  unfold capSide
  rw [image_compl_eq F.place.bijective, hF, image_compl_eq F.place.bijective,
    F.seam, F.outer, ← hBb]

lemma frame_side_iff (hcap : S48.CapSphere) {D : S08.Filling} (hD : 0 < D.1) (F : Frame D)
    (u : Cap F.cap) : u ∈ capSide F.cap ↔ F.place u ∈ closedDisc := by
  rw [← frame_side hcap hD F, F.place.injective.mem_set_image]

lemma cell_disc (hcap : S48.CapSphere) {D : S08.Filling} (hD : 0 < D.1) (F : Frame D)
    (a : S03.DiskDart D.2) : F.place '' dartCell F.cap a ⊆ closedDisc := by
  rintro _ ⟨u, hu, rfl⟩
  exact (frame_side_iff hcap hD F u).1 (((hcap D hD).2 F.cap F.exact).2.1 a hu)

lemma plane_mem {z : ST3.Sphere} (hz : z ∈ closedDisc) : plane z ∈ closedBall 0 1 := by
  obtain ⟨w, hw, rfl⟩ := hz
  exact hw

lemma coe_plane {z : ST3.Sphere} (hz : z ∈ closedDisc) : OnePoint.some (plane z) = z := by
  obtain ⟨w, _, rfl⟩ := hz
  rfl

lemma uniform_some {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ u ∈ closedBall (0 : ℂ) 1,
    ∀ v ∈ closedBall (0 : ℂ) 1, dist u v < δ →
      dist (OnePoint.some u : ST3.Sphere) (OnePoint.some v) < ε := by
  exact Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
      OnePoint.continuous_coe.continuousOn) ε hε

lemma uniform_plane {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ u ∈ closedDisc,
    ∀ v ∈ closedDisc, dist u v < δ → dist (plane u) (plane v) < ε := by
  apply Metric.uniformContinuousOn_iff.1 _ ε hε
  apply ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).uniformContinuousOn_of_continuous
  intro z hz
  exact (P192.planeValue_continuousAt (by
    obtain ⟨w, _, rfl⟩ := hz
    exact OnePoint.coe_ne_infty w)).continuousWithinAt

/-- A compact set near the closed disc can be tested on its intersection with the disc.
This requires no continuity of the map whose image is the compact set. -/
lemma compact_inter_near {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ K, dist x y < δ →
      ∃ z ∈ K ∩ closedBall (0 : ℂ) 1, dist x z < ε := by
  let U := ⋃ z ∈ K ∩ closedBall (0 : ℂ) 1, ball z ε
  have hU : IsOpen U := isOpen_biUnion fun z _ => isOpen_ball
  have hdis : Disjoint (closedBall (0 : ℂ) 1 \ U) K := by
    rw [disjoint_left]
    intro x hx hxK
    exact hx.2 (mem_iUnion.2 ⟨x, mem_iUnion.2 ⟨⟨hxK, hx.1⟩, mem_ball_self hε⟩⟩)
  have hC : IsCompact (closedBall (0 : ℂ) 1 \ U) :=
    (isCompact_closedBall (0 : ℂ) 1).diff hU
  obtain ⟨δ, hδ, hd⟩ := Metric.exists_pos_forall_lt_edist hC hK.isClosed hdis
  refine ⟨(δ : ℝ), hδ, fun x hx y hy hxy => ?_⟩
  have hxU : x ∈ U := by
    by_contra hn
    have hd' : (δ : ℝ) < dist x y := by
      have hh := (ENNReal.toReal_lt_toReal (by simp) (edist_ne_top x y)).2
        (hd x ⟨hx, hn⟩ y hy)
      simpa [edist_dist] using hh
    exact (not_lt_of_ge hd'.le) hxy
  obtain ⟨z, hzx⟩ := mem_iUnion.1 hxU
  obtain ⟨hz, hzx⟩ := mem_iUnion.1 hzx
  exact ⟨z, hz, hzx⟩

end CriticalFK.P491

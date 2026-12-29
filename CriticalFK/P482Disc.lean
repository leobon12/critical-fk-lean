import CriticalFK.P482Rado
import CriticalFK.P482Outer
import CriticalFK.F06Final
import IGBlueprint.Lib.N30_1DiskEmbedding
import IGBlueprint.Lib.N14_1FinTrcInnDom

/-! Lemma 5.15 for the closed disc: maps of the disc into itself with uniform lifts and dense images, which are
near the identity on the circle, are near homeomorphisms of the pair (disc, circle). -/
noncomputable section
open Set Filter Topology Metric
namespace CriticalFK.P482
open InteractingSLE.WangWu

/-- Uniform lifts and dense images on the closed disc. -/
def DiscLifts (G : ℕ → ℂ → ℂ) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ u ∈ closedBall (0 : ℂ) 1, ∀ u' ∈ closedBall (0 : ℂ) 1,
    dist (G n u) (G n u') < δ →
      ∃ p : Path u u', ∀ t, p t ∈ closedBall (0 : ℂ) 1 ∧ dist (G n (p t)) (G n u) < ε) ∧
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) 1, ∃ u ∈ closedBall (0 : ℂ) 1, dist (G n u) z < ε

theorem outMap_disc {G : ℂ → ℂ} {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    outMap G (OnePoint.some z) = OnePoint.some (G z) := by
  rw [outMap_coe, extend_disc (mem_closedBall_zero_iff.1 hz)]

theorem lifts_sphere {G : ℕ → ℂ → ℂ}
    (hm : ∀ n, MapsTo (G n) (closedBall 0 1) (closedBall 0 1))
    (hb : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u ∈ sphere (0 : ℂ) 1, dist (G n u) u < ε)
    (hl : DiscLifts G) : F06.UniformLifts fun n => outMap (G n) := by
  intro ε hε
  obtain ⟨a, ha, hA⟩ := outer_lift (show 0 < ε / 16 by linarith)
  obtain ⟨b, hb0, hB⟩ := hl.1 (ε / 64) (by linarith)
  obtain ⟨c, hc, hC⟩ := outer_near_circle (show 0 < min (a / 2) (min (b / 8) (ε / 16)) by positivity)
  set δ := min (a / 4) (min (b / 8) (min (c / 4) (ε / 16))) with hδ
  have hδ0 : 0 < δ := by positivity
  have d1 : δ ≤ a / 4 := min_le_left _ _
  have d2 : δ ≤ b / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ c / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have d4 : δ ≤ ε / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hB.and (hb (δ / 4) (by linarith)))
  refine ⟨δ, hδ0, N, fun n hn => ?_⟩
  obtain ⟨hB', hη⟩ := hN n hn
  have near {x : ST3.Sphere} (hx : x ∈ outer) : dist (outMap (G n) x) x ≤ δ := by
    have := outMap_near (G := G n) (η := δ / 4) (by linarith) (fun u hu => (hη u hu).le) hx
    linarith
  -- both points in the disc
  have dd (z w : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (hw : w ∈ closedBall (0 : ℂ) 1)
      (h : dist (outMap (G n) (OnePoint.some z)) (outMap (G n) (OnePoint.some w)) < b) :
      ∃ p : Path (OnePoint.some z : ST3.Sphere) (OnePoint.some w), ∀ t,
        dist (outMap (G n) (p t)) (outMap (G n) (OnePoint.some z)) < ε / 16 := by
    rw [outMap_disc hz, outMap_disc hw] at h
    obtain ⟨p, hp⟩ := hB' z hz w hw ((dist_le_coe (mem_closedBall_zero_iff.1 (hm n hz))
      (mem_closedBall_zero_iff.1 (hm n hw))).trans_lt h)
    refine ⟨p.map OnePoint.continuous_coe, fun t => ?_⟩
    change dist (outMap (G n) (OnePoint.some (p t))) _ < _
    rw [outMap_disc (hp t).1, outMap_disc hz]
    exact (dist_coe_le _ _).trans_lt (by linarith [(hp t).2])
  -- one point in the disc, the other one outside
  have dO (z : ℂ) (x : ST3.Sphere) (hz : z ∈ closedBall (0 : ℂ) 1) (hx : x ∈ outer)
      (h : dist (outMap (G n) (OnePoint.some z)) (outMap (G n) x) < δ) :
      ∃ p : Path (OnePoint.some z : ST3.Sphere) x, ∀ t,
        dist (outMap (G n) (p t)) (outMap (G n) (OnePoint.some z)) < ε / 2 := by
    have h1 : dist (outMap (G n) (OnePoint.some z)) x < c := by
      have := dist_triangle (outMap (G n) (OnePoint.some z)) (outMap (G n) x) x
      linarith [near hx]
    have h1' := h1
    rw [outMap_disc hz] at h1'
    obtain ⟨u, hu, hux⟩ := hC _ (hm n hz) x hx h1'
    obtain ⟨u1, u2'⟩ := lt_min_iff.1 hux
    obtain ⟨u2, u3⟩ := lt_min_iff.1 u2'
    have huo : (OnePoint.some u : ST3.Sphere) ∈ outer :=
      coe_mem_outer.2 (mem_sphere_zero_iff_norm.1 hu).ge
    have h2 : dist (outMap (G n) (OnePoint.some z)) (outMap (G n) (OnePoint.some u)) < 2 * δ + b / 4 := by
      have e1 := dist_triangle4 (outMap (G n) (OnePoint.some z)) (outMap (G n) x) x (OnePoint.some u)
      have e2 := dist_triangle_right (outMap (G n) (OnePoint.some z)) (outMap (G n) (OnePoint.some u))
        (OnePoint.some u)
      have e3 := near huo
      have e4 := near hx
      rw [dist_comm x] at e1
      -- one of the two copies of the error is absorbed
      linarith
    obtain ⟨p, hp⟩ := dd z u hz (sphere_subset_closedBall hu) (by linarith)
    obtain ⟨q, hq⟩ := hA _ huo x hx (by linarith)
    refine ⟨p.trans q, fun t => ?_⟩
    have ht : (p.trans q) t ∈ range p ∪ range q := by rw [← Path.trans_range]; exact mem_range_self t
    rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]; linarith [hp s]
    · rw [← hs]
      have e1 := dist_triangle4 (outMap (G n) (q s)) (q s) (OnePoint.some u) (outMap (G n) (OnePoint.some z))
      have e2 := dist_triangle (OnePoint.some u : ST3.Sphere) x (outMap (G n) (OnePoint.some z))
      have e3 := dist_triangle x (outMap (G n) x) (outMap (G n) (OnePoint.some z))
      rw [dist_comm x (outMap (G n) x), dist_comm (outMap (G n) x) (outMap (G n) (OnePoint.some z))] at e3
      linarith [near (hq s).1, (hq s).2, near hx]
  intro x y hxy
  change dist (outMap (G n) x) (outMap (G n) y) < δ at hxy
  change ∃ p : Path x y, ∀ t, dist (outMap (G n) (p t)) (outMap (G n) x) < ε
  rcases mem_disc_or_outer x with ⟨z, hz, rfl⟩ | hx <;> rcases mem_disc_or_outer y with ⟨w, hw, rfl⟩ | hy
  · obtain ⟨p, hp⟩ := dd z w hz hw (by linarith)
    exact ⟨p, fun t => (hp t).trans (by linarith)⟩
  · obtain ⟨p, hp⟩ := dO z y hz hy hxy
    exact ⟨p, fun t => (hp t).trans (by linarith)⟩
  · obtain ⟨p, hp⟩ := dO w x hw hx (by rwa [dist_comm])
    refine ⟨p.symm, fun t => ?_⟩
    have e1 := dist_triangle_right (outMap (G n) (p.symm t)) (outMap (G n) x) (outMap (G n) (OnePoint.some w))
    have e2 := hp (unitInterval.symm t)
    change dist (outMap (G n) (p.symm t)) _ < _ at e2
    linarith
  · obtain ⟨p, hp⟩ := hA x hx y hy (by
      have := dist_triangle4 x (outMap (G n) x) (outMap (G n) y) y
      rw [dist_comm x (outMap (G n) x)] at this
      linarith [near hx, near hy])
    refine ⟨p, fun t => ?_⟩
    have e1 := dist_triangle4 (outMap (G n) (p t)) (p t) x (outMap (G n) x)
    rw [dist_comm x] at e1
    linarith [near (hp t).1, (hp t).2, near hx]

theorem dense_sphere {G : ℕ → ℂ → ℂ}
    (hb : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u ∈ sphere (0 : ℂ) 1, dist (G n u) u < ε)
    (hl : DiscLifts G) : F06.DenseImages fun n => outMap (G n) := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hl.2 (ε / 4) (by linarith)).and (hb (ε / 8) (by linarith)))
  refine ⟨N, fun n hn x => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  rcases mem_disc_or_outer x with ⟨z, hz, rfl⟩ | hx
  · obtain ⟨u, hu, h⟩ := h1 z hz
    refine ⟨OnePoint.some u, ?_⟩
    change dist (outMap (G n) (OnePoint.some u)) _ < ε
    rw [outMap_disc hu]
    exact (dist_coe_le _ _).trans_lt (by linarith)
  · exact ⟨x, (outMap_near (G := G n) (by linarith) (fun u hu => (h2 u hu).le) hx).trans_lt (by linarith)⟩

/-- A lift of a continuous map through an embedding of a compact set is continuous. -/
theorem lift_continuousOn {f g h : ℂ → ℂ} {K S : Set ℂ} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hi : InjOn f K) (hg : ContinuousOn g S) (hh : MapsTo h S K) (e : ∀ z ∈ S, f (h z) = g z) :
    ContinuousOn h S := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have he : IsClosedEmbedding (K.domRestrict f) := hf.domRestrict.isClosedEmbedding hi.injective
  rw [continuousOn_iff_continuous_domRestrict]
  let k : S → K := fun u => ⟨h u, hh u.2⟩
  have : Continuous k := by
    rw [he.isInducing.continuous_iff]
    have e' : (K.domRestrict f) ∘ k = S.domRestrict g := funext fun u => e u u.2
    rw [e']; exact hg.domRestrict
  exact continuous_subtype_val.comp this

/-- **Lemma 5.15 for the closed disc.** -/
theorem disc_near {G : ℕ → ℂ → ℂ} (hc : ∀ n, ContinuousOn (G n) (closedBall 0 1))
    (hm : ∀ n, MapsTo (G n) (closedBall 0 1) (closedBall 0 1))
    (hb : ∀ ε > 0, ∀ᶠ n in atTop, ∀ u ∈ sphere (0 : ℂ) 1, dist (G n u) u < ε)
    (hl : DiscLifts G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ W : ℂ ≃ₜ ℂ, W '' closedBall 0 1 = closedBall 0 1 ∧ W '' sphere 0 1 = sphere 0 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, dist (W z) (G n z) < ε := by
  obtain ⟨δ, hδ, hR⟩ := rado (show 0 < ε / 4 by linarith)
  obtain ⟨a, ha, hP⟩ := plane_near (show 0 < min (δ / 2) (ε / 4) by positivity)
  obtain ⟨N, hN⟩ := F06.sphere_recovery P180.TargetSphereTopology_of
    (fun _ => P180.TargetSphereTopology_of) (fun n => outMap (G n)) (fun n => outMap_continuous (hc n))
    (dense_sphere hb hl) (lifts_sphere hm hb hl) ha
  filter_upwards [eventually_ge_atTop N, hb (δ / 2) (by linarith)] with n hn hη
  obtain ⟨H, hH⟩ := hN n hn
  let v : ℂ → ℂ := fun z => P192.planeValue (H (OnePoint.some z))
  have key (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      H (OnePoint.some z) ≠ OnePoint.infty ∧ dist (v z) (G n z) < min (δ / 2) (ε / 4) :=
    hP _ (hm n hz) _ (by have := hH (OnePoint.some z); rwa [outMap_disc hz] at this)
  have hvc : ContinuousOn v (closedBall 0 1) := fun z hz =>
    ((P192.planeValue_continuousAt (key z hz).1).comp (f := fun z : ℂ => H (OnePoint.some z))
      (H.continuous.comp OnePoint.continuous_coe).continuousAt).continuousWithinAt
  have hvi : InjOn v (closedBall 0 1) := fun z hz w hw e => by
    have h1 := congrArg (OnePoint.some : ℂ → ST3.Sphere) e
    rw [P192.coe_planeValue (key z hz).1, P192.coe_planeValue (key w hw).1] at h1
    exact OnePoint.coe_injective (H.injective h1)
  have hsc : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hvo : IsOpen (v '' ball 0 1) := IGBlueprint.Lib.N14_1FinTrcInn.open_image isOpen_ball
    (hvc.mono ball_subset_closedBall) (hvi.mono ball_subset_closedBall)
  have hvb := IGBlueprint.Lib.N30_1DiskEmbedding.image_disk_eq_jordanIn hvc hvi hvo
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := hR v (hvc.mono hsc) (hvi.mono hsc) fun u hu => by
    have e1 := (lt_min_iff.1 (key u (hsc hu)).2).1
    have e2 := dist_triangle (v u) (G n u) u
    linarith [hη u hu]
  have hex (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : ∃ y ∈ closedBall (0 : ℂ) 1, f y = v z := by
    rw [← ball_union_sphere] at hz
    rcases hz with hz | hz
    · have : v z ∈ f '' ball 0 1 := by rw [f4, ← hvb]; exact mem_image_of_mem v hz
      obtain ⟨y, hy, e⟩ := this
      exact ⟨y, ball_subset_closedBall hy, e⟩
    · exact ⟨z, hsc hz, f3 hz⟩
  choose! h h1 h2 using hex
  have hhc : ContinuousOn h (closedBall 0 1) := lift_continuousOn (isCompact_closedBall _ _) f1 f2 hvc h1 h2
  have hhi : InjOn h (closedBall 0 1) := fun z hz w hw e =>
    hvi hz hw (by rw [← h2 z hz, ← h2 w hw, e])
  have hhs (u : ℂ) (hu : u ∈ sphere (0 : ℂ) 1) : h u = u :=
    f2 (h1 u (hsc hu)) (hsc hu) ((h2 u (hsc hu)).trans (f3 hu).symm)
  have hho : IsOpen (h '' ball 0 1) := IGBlueprint.Lib.N14_1FinTrcInn.open_image isOpen_ball
    (hhc.mono ball_subset_closedBall) (hhi.mono ball_subset_closedBall)
  have hS : h '' sphere 0 1 = sphere 0 1 := (image_congr hhs).trans (image_id' _)
  have hB : h '' ball 0 1 = ball 0 1 := by
    rw [IGBlueprint.Lib.N30_1DiskEmbedding.image_disk_eq_jordanIn hhc hhi hho, hS]
    exact IGBlueprint.Lib.N30_1Disk.jordanIn_sphere
  obtain ⟨W, hW⟩ := IGBlueprint.Lib.N30_1DiskEmbedding.exists_homeo_extending_disk hhc hhi hho
  refine ⟨W, ?_, (image_congr (hW.mono hsc)).trans hS, fun z hz => ?_⟩
  · rw [image_congr hW, ← ball_union_sphere, image_union, hB, hS]
  · rw [hW hz]
    have e2 := f5 _ (h1 z hz)
    rw [h2 z hz] at e2
    have e3 := (lt_min_iff.1 (key z hz).2).2
    have e4 := dist_triangle_left (h z) (G n z) (v z)
    linarith

#print axioms disc_near
end CriticalFK.P482

import CriticalFK.P1257Red
import CriticalFK.P1258Shortcut

/-! P1257, tests of the red distance: (1) along the sites of a separator it is at most the number of
steps; (2) the red corners are never the cap point; (3) one edge of each kind against the graph
distance of an ARBITRARY sphere with bounded face degrees; (4) the whole chain distance, for a disk
which is placed in such a sphere. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1257
open I01 ST1 S03 P490 P1260

section Sites
variable {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) (ell : ℝ)

/-- Codes of vertex sites (no midpoint) which do not lie at the cap point. -/
def RealSite (u : ℕ) : Prop :=
  u < 4*(J.index+1) ∧ siteMidpoint u = false ∧ cornerOf J.sample u ≠ capPoint J

theorem blue_eq {n : ℕ+} (M : Decorated n) {d d' : Dart n}
    (h : (vertexGraph M.1.val).connectedComponentMk d = (vertexGraph M.1.val).connectedComponentMk d') :
    bluePoint M d = bluePoint M d' := by
  refine (P266.corner_eq_iff M.1.val ((d, false), 0) ((d', false), 0)).2 ?_
  simp [P266.label, h, -SimpleGraph.ConnectedComponent.eq]

theorem blue_vertex {n : ℕ+} (M : Decorated n) {d d' : Dart n} (h : bluePoint M d = bluePoint M d') :
    (vertexGraph M.1.val).connectedComponentMk d = (vertexGraph M.1.val).connectedComponentMk d' := by
  have h1 := (P266.corner_eq_iff M.1.val ((d, false), 0) ((d', false), 0)).1 h
  simpa [P266.label, -SimpleGraph.ConnectedComponent.eq] using h1

/-- The tip reader of a red disk never shows the cap point (nor any primal vertex). -/
theorem red_ne_cap (z : ST1.Sphere) :
    cornerOf J.sample (redRepresentative J.sample z) ≠ capPoint J := by
  intro h
  unfold cornerOf redRepresentative at h
  rw [ite_eq_right (by omega)] at h
  have h1 := (P266.corner_eq_iff _ (_, 2) ((J.anchor.1, false), 0)).1 h
  simp [P266.label] at h1

/-- Adjacent sites of a separator, open or closed edge, are at distance at most one. -/
theorem redDistance_site {u v : ℕ} (hu : RealSite J u) (hv : RealSite J v)
    (h : siteAdjacent J.sample u v) : redDistance J ell u v ≤ 1 := by
  have h3 := h.2.2
  rw [ite_eq_right (by simp [hu.2.1]), ite_eq_right (by simp [hv.2.1])] at h3
  refine redDistance_primal J ell ⟨siteDart J.index u, ?_, ?_, hu.2.2, hv.2.2⟩
  · unfold cornerOf; rw [ite_eq_left hu.1]
  · unfold cornerOf; rw [ite_eq_left hv.1]; exact (blue_eq _ h3).symm

/-- **Separator clause, main part**: along the vertices of a path in the disk the red distance is at
most the number of its steps. -/
theorem redDistance_path (l : List ℕ) (u : ℕ) (hr : ∀ w ∈ u :: l, RealSite J w)
    (h : (u :: l).IsChain (siteAdjacent J.sample)) : ∀ v ∈ u :: l,
    redDistance J ell u v ≤ l.length := by
  induction l generalizing u with
  | nil => intro v hv; rw [List.mem_singleton.1 hv, redDistance_self]; simp
  | cons a l ih =>
    intro v hv
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 hv with rfl | hv
    · rw [redDistance_self]; positivity
    · have h1 := redDistance_site J ell (hr u (by simp)) (hr a (by simp)) h.1
      have h2 := ih a (fun w hw => hr w (List.mem_cons_of_mem _ hw)) h.2 v hv
      have h3 := redDistance_triangle J ell u a v
      rw [List.length_cons]; push_cast; linarith

end Sites

/-! ### Against an arbitrary sphere -/
section Sphere
variable {n : ℕ+} (M : Decorated n)

/-- Graph distance of the primal vertices of two darts. -/
def dartDist (d d' : Dart n) : ℝ := graphDistance M.1.val
  ((vertexGraph M.1.val).connectedComponentMk d) ((vertexGraph M.1.val).connectedComponentMk d')

theorem dart_joined {M : Decorated n} {m : ℕ} {d d' : Dart n} (h : P388.Joined M.1.val m
    ((vertexGraph M.1.val).connectedComponentMk d) ((vertexGraph M.1.val).connectedComponentMk d')) :
    dartDist M d d' ≤ m := by
  obtain ⟨w, hw⟩ := h
  unfold dartDist graphDistance
  exact_mod_cast (SimpleGraph.dist_le w).trans hw

/-- A dart at a primal vertex point is a dart of this vertex. -/
theorem at_blue {d e : Dart n} (h : At M d (bluePoint M e)) :
    (vertexGraph M.1.val).connectedComponentMk d = (vertexGraph M.1.val).connectedComponentMk e := by
  obtain ⟨b, p, hp⟩ := h
  have h1 := P266.label_eqv M.1.val (Quotient.exact hp)
  have h2 := h1.2 0 h1.1
  simpa [P266.label, -SimpleGraph.ConnectedComponent.eq] using h2

/-- **Primal edge** (open or closed): at most one. -/
theorem primal_edge_cost (e d d' : Dart n) (h : At M d (bluePoint M e))
    (h' : At M d' (bluePoint M (edgeFlip n e))) : dartDist M d d' ≤ 1 := by
  unfold dartDist
  rw [at_blue M h, at_blue M h']
  obtain ⟨w, hw⟩ := P1258.walk_edge M e
  exact_mod_cast (SimpleGraph.dist_le w).trans hw

/-- **Any edge of the triangulation** (blue-red, red-red, blue-blue): at most `4D + 10`, if all face
degrees are at most `D`, for all darts at its two ends. -/
theorem side_edge_cost {D : ℕ} (hD : ∀ a, S19.incidenceDegree (faceRotation M.1.val) a ≤ D)
    (x : TutteSide M) (d d' : Dart n) (h : At M d (sideOrigin M x))
    (h' : At M d' (sideOrigin M (tutteFlip M x))) : dartDist M d d' ≤ 4 * D + 10 := by
  refine (dart_joined (link_cost hD (link_flip x) (origin_corner M x) h h')).trans ?_
  push_cast; linarith

theorem dartDist_triangle (hc : (primalGraph M.1.val).Connected) (a b c : Dart n) :
    dartDist M a c ≤ dartDist M a b + dartDist M b c := by
  unfold dartDist graphDistance
  exact_mod_cast hc.dist_triangle

/-- **The whole distance.** `φ` puts the corners of the disk of `J` into the sphere `M`, so that primal
edges without the cap point go to primal edges and sides of the disk go to sides. If `ell` is at least
`4D + 10`, then the graph distance in `M` is at most the red distance. The last hypothesis says that the
image of the disk is connected by few links; there the cap point has no say. -/
theorem sphere_le_red {p : ℕ} {F : Disk p} (J : JoinedDisk p F) (ell : ℝ)
    (φ : Corner J → FlagSphere M.1.val) (rep : Corner J → Dart n) (hrep : ∀ x, At M (rep x) (φ x))
    {D : ℕ} (hD : ∀ a, S19.incidenceDegree (faceRotation M.1.val) a ≤ D) (hell : 4 * D + 10 ≤ ell)
    (h1 : ∀ x y, PrimalStep J x y → ∃ e, φ x = bluePoint M e ∧ φ y = bluePoint M (edgeFlip n e))
    (h2 : ∀ x y, DiskStep J x y → ∃ a, φ x = sideOrigin M a ∧ φ y = sideOrigin M (tutteFlip M a))
    (h3 : ∀ x y, dartDist M (rep x) (rep y) ≤ jumpCost J ell) (u v : ℕ) :
    dartDist M (rep (cornerOf J.sample u)) (rep (cornerOf J.sample v)) ≤ redDistance J ell u v := by
  refine le_chainDist (d := fun x y => dartDist M (rep x) (rep y))
    (fun x y z => dartDist_triangle M (P266.primal_connected M.1) _ _ _) (fun x y => ?_) _ _
  have hs : ∀ x y, DiskStep J x y → dartDist M (rep x) (rep y) ≤ max 1 ell := by
    intro x y h
    obtain ⟨a, ha, hb⟩ := h2 x y h
    exact (side_edge_cost M hD a _ _ (ha ▸ hrep x) (hb ▸ hrep y)).trans (hell.trans (le_max_right _ _))
  unfold stepCost
  split_ifs with h4 h5 h6
  · rw [h4]; simp [dartDist, graphDistance]
  · obtain ⟨e, ha, hb⟩ := h1 x y h5
    exact primal_edge_cost M e _ _ (ha ▸ hrep x) (hb ▸ hrep y)
  · rcases h6 with h | h
    · exact hs x y h
    · have := hs y x h
      rwa [dartDist, graphDistance, SimpleGraph.dist_comm] at this
  · exact h3 x y

end Sphere

/-- The bad-time bound of the red experiment does not depend on `ell`. -/
theorem badTimeBound_ell (red : Bool) (l l' ξ : ℝ) (e : S19.Exponents) (c : S19.Buffers) (B C : ℝ) :
    S19.BadTimeBound (colouredExperiment red l ξ) e c B C ↔
      S19.BadTimeBound (colouredExperiment red l' ξ) e c B C := by
  have h : ∀ (scale T : ℝ) (k N q : ℕ) (x : S03.Disk q × (ℕ → Bool)),
      S19.BadTimeSuccess ((colouredExperiment red l ξ).geometry q x) e c scale T k N ↔
        S19.BadTimeSuccess ((colouredExperiment red l' ξ).geometry q x) e c scale T k N := by
    intro scale T k N q x
    change S19.BadTimeSuccess (drawing red l q x) _ _ _ _ _ _ ↔
      S19.BadTimeSuccess (drawing red l' q x) _ _ _ _ _ _
    unfold S19.BadTimeSuccess S19.badCount
    rw [badTimes_ell red l l']
  unfold S19.BadTimeBound
  simp only [h]
  rfl

#print axioms sphere_le_red
#print axioms redDistance_path
#print axioms red_ne_cap
#print axioms badTimeBound_ell
end CriticalFK.P1257

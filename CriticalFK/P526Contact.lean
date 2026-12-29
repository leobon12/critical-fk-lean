import CriticalFK.P526Base

/-! P526: a path of the map which leaves a surrounding circuit has a vertex near the circuit (p. 180). -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P526
open ST1

variable {n : ℕ}

/-- The drawing of the flag surface on the sphere. -/
def place (s : S19.FiniteSample n) : FlagSphere (representative s.1).1.val ≃ₜ Sphere :=
  P508.placement (representative s.1).1 s.2

theorem location_eq (s : S19.FiniteSample n) (a : S19.FiniteDart n) :
    S19.location s a = place s (P368.V (representative s.1).1.val a) := by
  unfold place
  rw [P508.placement_apply]
  unfold S19.location
  simp only
  rw [P418.vertexPoint_mk]
  rfl

theorem halfEdge_eq (s : S19.FiniteSample n) (a : S19.FiniteDart n) (t : unitInterval) :
    S19.halfEdgePoint s a t =
      place s (flagInclusion (representative s.1).1.val (a, false) (P368.halfPoint t)) := by
  unfold place
  rw [P508.placement_apply]
  rfl

theorem halfEdge_continuous (s : S19.FiniteSample n) (a : S19.FiniteDart n) :
    Continuous (S19.halfEdgePoint s a) := by
  have h : S19.halfEdgePoint s a = fun t => place s
      (flagInclusion (representative s.1).1.val (a, false) (P368.halfPoint t)) :=
    funext fun t => halfEdge_eq s a t
  rw [h]
  exact (place s).continuous.comp
    ((P368.inclusion_continuous _ _).comp P368.halfPoint_continuous)

theorem halfEdge_zero (s : S19.FiniteSample n) (a : S19.FiniteDart n) :
    S19.halfEdgePoint s a 0 = S19.location s a := by
  rw [halfEdge_eq, location_eq]
  have : P368.halfPoint 0 = triangleCorner 0 := by simp [P368.halfPoint, triangleCorner]
  rw [this]; rfl

theorem halfEdge_one (s : S19.FiniteSample n) (a : S19.FiniteDart n) :
    S19.halfEdgePoint s a 1 = S19.halfEdgePoint s (edgeFlip _ a) 1 := by
  have : P368.halfPoint 1 = triangleCorner 1 := by simp [P368.halfPoint, triangleCorner]
  rw [halfEdge_eq, halfEdge_eq, this, P368.corner_one, P368.corner_one]
  rfl

theorem edgeTrace_connected (s : S19.FiniteSample n) (a : S19.FiniteDart n) :
    IsPreconnected (S19.edgeTrace s a) :=
  (isPreconnected_range (halfEdge_continuous s a)).union' ⟨_, ⟨1, rfl⟩, ⟨1, (halfEdge_one s a).symm⟩⟩
    (isPreconnected_range (halfEdge_continuous s _))

theorem origin_rotate {n : ℕ+} (σ : Rotation n) (a : Dart n) :
    (vertexGraph σ).connectedComponentMk (σ a) = (vertexGraph σ).connectedComponentMk a := by
  by_cases h : a = σ a
  · rw [← h]
  · exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
      (show (vertexGraph σ).Adj a (σ a) from ⟨h, Or.inl rfl⟩))).symm

theorem origin_across_one {n : ℕ+} (σ : Rotation n) (t : Flag n) :
    (vertexGraph σ).connectedComponentMk (across σ 1 t).1 =
      (vertexGraph σ).connectedComponentMk t.1 := by
  rcases t with ⟨a, b⟩
  cases b
  · simpa [across] using origin_rotate σ a
  · simpa [across] using (origin_rotate σ (σ.symm a)).symm

theorem origin_chain {n : ℕ+} (σ : Rotation n) {p : Triangle} (hp : barycentric p 0 ≠ 0)
    {t t' : Flag n} (h : P368.Chain σ p t t') :
    (vertexGraph σ).connectedComponentMk t.1 = (vertexGraph σ).connectedComponentMk t'.1 := by
  induction h with
  | rel t t' h =>
    obtain ⟨i, hi, rfl⟩ := h
    fin_cases i
    · exact (hp hi).elim
    · exact (origin_across_one σ t).symm
    · simp [across]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem flip_distance {n : ℕ+} (σ : Rotation n) (a : Dart n) :
    graphDistance σ ((vertexGraph σ).connectedComponentMk a)
      ((vertexGraph σ).connectedComponentMk (edgeFlip n a)) ≤ 1 := by
  by_cases ho : (vertexGraph σ).connectedComponentMk a =
      (vertexGraph σ).connectedComponentMk (edgeFlip n a)
  · rw [← ho]; simp [graphDistance]
  · exact SimpleGraph.dist_le (SimpleGraph.Adj.toWalk
      (show (primalGraph σ).Adj _ _ from ⟨ho, Or.inl ⟨a, rfl, rfl⟩⟩))

theorem same_edge_distance {n : ℕ+} (σ : Rotation n) {a b : Dart n} (h : a.1 = b.1) :
    graphDistance σ ((vertexGraph σ).connectedComponentMk a)
      ((vertexGraph σ).connectedComponentMk b) ≤ 1 := by
  have he : a = b ∨ edgeFlip n a = b := by
    rcases a with ⟨a, u⟩; rcases b with ⟨b, v⟩
    dsimp at h; subst b
    cases u <;> cases v <;> simp [edgeFlip]
  rcases he with rfl | rfl
  · simp [graphDistance]
  · exact flip_distance σ a

/-- Half edges which meet start at vertices at distance at most one. -/
theorem halfEdge_contact (s : S19.FiniteSample n) {a b : S19.FiniteDart n} {z : Sphere}
    (ha : z ∈ range (S19.halfEdgePoint s a)) (hb : z ∈ range (S19.halfEdgePoint s b)) :
    S19.primalDistance s a b ≤ 1 := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  have he : flagInclusion (representative s.1).1.val (a, false) (P368.halfPoint u) =
      flagInclusion (representative s.1).1.val (b, false) (P368.halfPoint v) := by
    apply (place s).injective
    rw [← halfEdge_eq, ← halfEdge_eq, hu, hv]
  unfold S19.primalDistance
  simp only
  have goal : graphDistance (representative s.1).1.val
      ((vertexGraph (representative s.1).1.val).connectedComponentMk a)
      ((vertexGraph (representative s.1).1.val).connectedComponentMk b) ≤ 1 := by
    by_cases hp : barycentric (P368.halfPoint u) 0 = 0
    · have hq : barycentric (P368.halfPoint u) 1 ≠ 0 := by
        simp only [barycentric, P368.halfPoint] at hp ⊢
        simp at hp ⊢
        intro h0
        rw [h0] at hp
        simp at hp
      rcases P368.vertex_or_same_edge (representative s.1).1.val
        (show barycentric (P368.halfPoint u) 2 = 0 by rfl) he with hh | hh
      · have eqp := (P368.chain_of_eq _ hh).1
        have : barycentric (P368.halfPoint u) 1 = 0 := by
          rw [eqp]; simp [triangleCorner, barycentric]
        exact (hq this).elim
      · exact same_edge_distance _ hh
    · have ho := origin_chain (representative s.1).1.val hp (P368.chain_of_eq _ he).2
      dsimp only at ho
      rw [ho]
      simp [graphDistance]
  exact_mod_cast goal

theorem primal_triangle (s : S19.FiniteSample n) (u v w : S19.FiniteDart n) :
    S19.primalDistance s u w ≤ S19.primalDistance s u v + S19.primalDistance s v w := by
  have h := (P266.primal_connected (representative s.1).1).dist_triangle
    (u := S19.origin s u) (v := S19.origin s v) (w := S19.origin s w)
  change ((primalGraph (representative s.1).1.val).dist (S19.origin s u) (S19.origin s w) : ℝ) ≤
    ((primalGraph (representative s.1).1.val).dist (S19.origin s u) (S19.origin s v) : ℝ) +
      ((primalGraph (representative s.1).1.val).dist (S19.origin s v) (S19.origin s w) : ℝ)
  exact_mod_cast h

theorem flip_le (s : S19.FiniteSample n) (a : S19.FiniteDart n) :
    S19.primalDistance s a (edgeFlip _ a) ≤ 1 := by
  unfold S19.primalDistance
  simp only
  exact_mod_cast flip_distance (representative s.1).1.val a

theorem location_congr (s : S19.FiniteSample n) {a b : S19.FiniteDart n}
    (h : S19.origin s a = S19.origin s b) : S19.location s a = S19.location s b := by
  unfold S19.origin at h
  unfold S19.location
  simp only
  rw [h]

theorem primal_congr (s : S19.FiniteSample n) {a a' b b' : S19.FiniteDart n}
    (h : S19.origin s a = S19.origin s a') (h' : S19.origin s b = S19.origin s b') :
    S19.primalDistance s a b = S19.primalDistance s a' b' := by
  unfold S19.origin at h h'
  unfold S19.primalDistance
  simp only
  rw [h, h']

/-- One edge which leaves `O` touches the circuit. -/
theorem edge_leaves (s : S19.FiniteSample n) {w : List (S19.FiniteDart n)} {O : Set Sphere}
    (ho : IsOpen O) (hf : frontier O = S19.circuitTrace s w) (d : S19.FiniteDart n)
    (h0 : S19.location s d ∈ O) (h1 : S19.location s (edgeFlip _ d) ∉ O) :
    ∃ a ∈ w, S19.primalDistance s d a ≤ 3 := by
  have hm0 : S19.location s d ∈ S19.edgeTrace s d := Or.inl ⟨0, halfEdge_zero s d⟩
  have hm1 : S19.location s (edgeFlip _ d) ∈ S19.edgeTrace s d := Or.inr ⟨0, halfEdge_zero s _⟩
  obtain ⟨z, hz, hz'⟩ : (S19.edgeTrace s d ∩ frontier O).Nonempty := by
    by_contra hn
    refine h1 ((edgeTrace_connected s d).subset_of_closure_inter_subset ho ⟨_, hm0, h0⟩ ?_ hm1)
    rintro z ⟨hz, hr⟩
    by_contra hz'
    exact hn ⟨z, hr, ho.frontier_eq.symm ▸ ⟨hz, hz'⟩⟩
  rw [hf] at hz'
  simp only [S19.circuitTrace, mem_iUnion] at hz'
  obtain ⟨a, ha, hza⟩ := hz'
  refine ⟨a, ha, ?_⟩
  have key : ∀ d' a' : S19.FiniteDart n, S19.primalDistance s d d' ≤ 1 →
      S19.primalDistance s a' a ≤ 1 → z ∈ range (S19.halfEdgePoint s d') →
      z ∈ range (S19.halfEdgePoint s a') → S19.primalDistance s d a ≤ 3 := by
    intro d' a' h2 h3 h4 h5
    have h6 := halfEdge_contact s h4 h5
    have h7 := primal_triangle s d d' a
    have h8 := primal_triangle s d' a' a
    linarith
  have hd0 : S19.primalDistance s d d ≤ 1 := by rw [primalDistance_self]; norm_num
  have ha0 : S19.primalDistance s a a ≤ 1 := by rw [primalDistance_self]; norm_num
  have ha1 : S19.primalDistance s (edgeFlip _ a) a ≤ 1 := by
    rw [primalDistance_comm]; exact flip_le s a
  rcases hz with hz | hz <;> rcases hza with hza | hza
  · exact key d a hd0 ha0 hz hza
  · exact key d _ hd0 ha1 hz hza
  · exact key _ a (flip_le s d) ha0 hz hza
  · exact key _ _ (flip_le s d) ha1 hz hza

/-- A path from inside `O` to outside of `O` comes near the circuit `w`. -/
theorem contact (s : S19.FiniteSample n) {w : List (S19.FiniteDart n)} {O : Set Sphere}
    (ho : IsOpen O) (hf : frontier O = S19.circuitTrace s w) (u v : S19.FiniteDart n)
    (hu : S19.location s u ∈ O) (hv : S19.location s v ∉ O) :
    ∃ a ∈ w, S19.primalDistance s u a ≤ S19.primalDistance s u v + 3 := by
  obtain ⟨p, hp⟩ := (P266.primal_connected (representative s.1).1).exists_walk_length_eq_dist
    (S19.origin s u) (S19.origin s v)
  have key : ∀ (U W : Vertex (representative s.1).1.val)
      (p : (primalGraph (representative s.1).1.val).Walk U W) (u : S19.FiniteDart n),
      S19.origin s u = U → W = S19.origin s v → S19.location s u ∈ O →
      ∃ a ∈ w, S19.primalDistance s u a ≤ p.length + 3 := by
    intro U W p
    induction p with
    | nil =>
      intro u h1 h2 h3
      exact absurd (location_congr s (h1.trans h2) ▸ h3) hv
    | @cons U U' W h p ih =>
      intro u h1 h2 h3
      obtain ⟨d, hd, hd'⟩ : ∃ d : S19.FiniteDart n, S19.origin s d = U ∧
          S19.origin s (edgeFlip _ d) = U' := by
        rcases h.2 with ⟨d, h, h'⟩ | ⟨d, h, h'⟩
        · exact ⟨d, h, h'⟩
        · refine ⟨edgeFlip _ d, h', ?_⟩
          rw [P368.flip_flip]; exact h
      have h3' : S19.location s d ∈ O := location_congr s (h1.trans hd.symm) ▸ h3
      have hlen : ((SimpleGraph.Walk.cons h p).length : ℝ) = p.length + 1 := by
        rw [SimpleGraph.Walk.length_cons]; push_cast; ring
      rw [hlen]
      by_cases hin : S19.location s (edgeFlip _ d) ∈ O
      · obtain ⟨a, ha, hle⟩ := ih (edgeFlip _ d) hd' h2 hin
        refine ⟨a, ha, ?_⟩
        rw [primal_congr s (h1.trans hd.symm) (rfl : S19.origin s a = _)]
        have h5 := primal_triangle s d (edgeFlip _ d) a
        have h6 := flip_le s d
        linarith
      · obtain ⟨a, ha, hle⟩ := edge_leaves s ho hf d h3' hin
        refine ⟨a, ha, ?_⟩
        rw [primal_congr s (h1.trans hd.symm) (rfl : S19.origin s a = _)]
        have : (0 : ℝ) ≤ p.length := Nat.cast_nonneg _
        linarith
  obtain ⟨a, ha, h⟩ := key _ _ p u rfl rfl hu
  refine ⟨a, ha, ?_⟩
  rw [hp] at h
  exact h

/-- Two vertices of a primal circuit are joined along the circuit. -/
theorem circuit_diameter (s : S19.FiniteSample n) {w : List (S19.FiniteDart n)}
    (hw : S19.IsPrimalCircuit s w) {a a' : S19.FiniteDart n} (ha : a ∈ w) (ha' : a' ∈ w) :
    S19.primalDistance s a a' ≤ w.length := by
  obtain ⟨-, -, h⟩ := hw
  have step : ∀ i j : ℕ, i ≤ j → j < w.length →
      S19.primalDistance s (w.getD i (root _)) (w.getD j (root _)) ≤ (j : ℝ) - i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; rw [primalDistance_self]; simp
    | succ j hij ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := h j (by omega)
      rw [Nat.mod_eq_of_lt hj] at h2
      have h3 := primal_triangle s (w.getD i (root _)) (w.getD j (root _)) (w.getD (j+1) (root _))
      have h4 := flip_le s (w.getD j (root _))
      rw [primal_congr s rfl h2] at h4
      push_cast
      linarith
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha'
  have hgi : w.getD i (root _) = w[i] := by simp [hi]
  have hgj : w.getD j (root _) = w[j] := by simp [hj]
  rcases le_total i j with hij | hij
  · have := step i j hij hj
    rw [hgi, hgj] at this
    have h1 : (j : ℝ) ≤ w.length := by exact_mod_cast hj.le
    have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    linarith
  · have := step j i hij hi
    rw [hgi, hgj] at this
    rw [primalDistance_comm]
    have h1 : (i : ℝ) ≤ w.length := by exact_mod_cast hi.le
    have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith

end CriticalFK.P526

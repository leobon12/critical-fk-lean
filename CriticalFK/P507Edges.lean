import CriticalFK.I01DefsSegments
import CriticalFK.P368Flags
import CriticalFK.P266Geometry

/-! Real half edges in the fixed flag embedding. Meeting ports have primal
origins at distance at most one, including two ports at the same midpoint. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P507
open ST1 I01

theorem placement_spec {n : ℕ+} (M : PlanarMap n) (x : MarkTriple M.val) :
    IsNormalized M.val x (ST4.uniformization M x) :=
  ST4.uniformization_spec_of P266.uniformizationExists M x

theorem placement_continuous {n : ℕ+} (M : PlanarMap n) (x : MarkTriple M.val) :
    Continuous (ST4.uniformization M x) := by
  obtain ⟨h,he⟩ := (placement_spec M x).1.1
  exact he ▸ h.continuous

theorem placement_injective {n : ℕ+} (M : PlanarMap n) (x : MarkTriple M.val) :
    Function.Injective (ST4.uniformization M x) := by
  obtain ⟨h,he⟩ := (placement_spec M x).1.1
  exact he ▸ h.injective

theorem origin_rotate {n : ℕ+} (σ : Rotation n) (a : Dart n) :
    (vertexGraph σ).connectedComponentMk (σ a) =
      (vertexGraph σ).connectedComponentMk a := by
  by_cases h : a = σ a
  · rw [← h]
  · exact (SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable (show (vertexGraph σ).Adj a (σ a) from
        ⟨h, Or.inl rfl⟩))).symm

theorem origin_across_one {n : ℕ+} (σ : Rotation n) (t : Flag n) :
    (vertexGraph σ).connectedComponentMk (across σ 1 t).1 =
      (vertexGraph σ).connectedComponentMk t.1 := by
  rcases t with ⟨a,b⟩
  cases b
  · simpa [across] using origin_rotate σ a
  · simpa [across] using (origin_rotate σ (σ.symm a)).symm

theorem origin_chain {n : ℕ+} (σ : Rotation n) {p : Triangle}
    (hp : barycentric p 0 ≠ 0) {t t' : Flag n} (h : P368.Chain σ p t t') :
    (vertexGraph σ).connectedComponentMk t.1 =
      (vertexGraph σ).connectedComponentMk t'.1 := by
  induction h with
  | rel t t' h =>
    obtain ⟨i,hi,rfl⟩ := h
    fin_cases i
    · exact (hp hi).elim
    · exact (origin_across_one σ t).symm
    · simp [across]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem same_edge_distance {n : ℕ+} (σ : Rotation n) {a b : Dart n}
    (h : a.1 = b.1) :
    graphDistance σ ((vertexGraph σ).connectedComponentMk a)
      ((vertexGraph σ).connectedComponentMk b) ≤ 1 := by
  have he : a = b ∨ edgeFlip n a = b := by
    rcases a with ⟨a,u⟩; rcases b with ⟨b,v⟩
    dsimp at h; subst b
    cases u <;> cases v <;> simp [edgeFlip]
  rcases he with rfl | rfl
  · simp [graphDistance]
  · by_cases ho : (vertexGraph σ).connectedComponentMk a =
        (vertexGraph σ).connectedComponentMk (edgeFlip n a)
    · simp [graphDistance,ho]
    · exact SimpleGraph.dist_le (SimpleGraph.Adj.toWalk
        (show (primalGraph σ).Adj _ _ from ⟨ho, Or.inl ⟨a,rfl,rfl⟩⟩))

theorem halfEdge_continuous {n : ℕ} (s : ST1.Sample (ST4.size n))
    (a : Dart (ST4.size n)) : Continuous (S19.halfEdgePoint s a) :=
  (placement_continuous _ _).comp
    ((P368.inclusion_continuous _ _).comp P368.halfPoint_continuous)

theorem halfEdge_contact {n : ℕ} (s : ST1.Sample (ST4.size n))
    {a b : Dart (ST4.size n)} {z : Sphere}
    (ha : z ∈ range (S19.halfEdgePoint s a))
    (hb : z ∈ range (S19.halfEdgePoint s b)) :
    graphDistance (representative s.1).1.val (S19.origin s a) (S19.origin s b) ≤ 1 := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  have he := placement_injective (representative s.1).1 s.2 (hu.trans hv.symm)
  change flagInclusion _ (a,false) (P368.halfPoint u) =
    flagInclusion _ (b,false) (P368.halfPoint v) at he
  by_cases hp : barycentric (P368.halfPoint u) 0 = 0
  · have hq : barycentric (P368.halfPoint u) 1 ≠ 0 := by
      simp [barycentric, P368.halfPoint] at hp ⊢
      intro h0; rw [h0] at hp; norm_num at hp
    have hh := P368.vertex_or_same_edge (representative s.1).1.val
      (show barycentric (P368.halfPoint u) 2 = 0 by rfl) he
    rcases hh with hh | hh
    · have eqp := (P368.chain_of_eq _ hh).1
      have : barycentric (P368.halfPoint u) 1 = 0 := by
        rw [eqp]; simp [triangleCorner,barycentric]
      exact (hq this).elim
    · exact same_edge_distance _ hh
  · have ho := origin_chain (representative s.1).1.val hp
      (P368.chain_of_eq _ he).2
    change S19.origin s a = S19.origin s b at ho
    rw [ho]; exact (SimpleGraph.dist_self (G := primalGraph _)).le.trans zero_le_one

theorem trace_half {n : ℕ} (s : ST1.Sample (ST4.size n)) {u v : ℕ}
    (h : siteAdjacent s u v) {z : Sphere} (hz : z ∈ siteEdgeTrace s u v) :
    ∃ w, (w = u ∨ w = v) ∧ ∃ a : Dart (ST4.size n),
      z ∈ range (S19.halfEdgePoint s a) ∧ siteOrigin s w = S19.origin s a := by
  obtain ⟨-, -, h3⟩ := h
  unfold siteEdgeTrace at hz
  by_cases mu : siteMidpoint u = true
  · simp only [mu, ite_true] at hz
    exact ⟨u,Or.inl rfl,siteDart n u,hz,rfl⟩
  · have mu : siteMidpoint u = false := by simpa using mu
    by_cases mv : siteMidpoint v = true
    · simp only [mu, mv, Bool.false_eq_true, ite_false, ite_true] at hz
      exact ⟨u,Or.inl rfl,siteDart n u,hz,rfl⟩
    · have mv : siteMidpoint v = false := by simpa using mv
      simp only [mu, mv, Bool.false_eq_true, ite_false] at hz h3
      rcases hz with hz | hz
      · exact ⟨u,Or.inl rfl,siteDart n u,hz,rfl⟩
      · exact ⟨v,Or.inr rfl,edgeFlip _ (siteDart n u),hz,h3.symm⟩

theorem edge_contact {n : ℕ} (s : ST1.Sample (ST4.size n)) {u v a b : ℕ}
    (h : siteAdjacent s u v) (h' : siteAdjacent s a b) {z : Sphere}
    (hz : z ∈ siteEdgeTrace s u v) (hz' : z ∈ siteEdgeTrace s a b) :
    ∃ w, (w = u ∨ w = v) ∧ ∃ w', (w' = a ∨ w' = b) ∧ siteDistance s w w' ≤ 1 := by
  obtain ⟨w,hw,d,hd,he⟩ := trace_half s h hz
  obtain ⟨w',hw',d',hd',he'⟩ := trace_half s h' hz'
  refine ⟨w,hw,w',hw',?_⟩
  unfold siteDistance
  rw [he,he']
  exact_mod_cast halfEdge_contact s hd hd'

end CriticalFK.P507

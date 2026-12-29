import CriticalFK.P70BoundaryInterfaces
import CriticalFK.P70JoinEdge

/-! P192: every planar map has open edges for which some loop has a coloured perimeter in a
given wide window. One edge changes the largest perimeter by a bounded factor only, and for
a spanning tree there is only one loop. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P192
open ST1

variable {n : ℕ+}

/-- Number of flags of a loop at edges of `S`. -/
def load (σ : Rotation n) (A S : Finset (Edge n)) (L : Interface σ A) : ℕ :=
  (Finset.univ.filter (fun t : ST1.Flag n =>
    (interfaceGraph σ A).connectedComponentMk t = L ∧ t.1.1 ∈ S)).card

theorem reach_prop {α : Type*} {G : SimpleGraph α} {Q : α → Prop}
    (hQ : ∀ a b, G.Adj a b → Q a → Q b) {a b : α} (h : G.Reachable a b) (ha : Q a) : Q b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ha
  | cons h p ih => exact ih (hQ _ _ h ha)

theorem across_edge (σ : Rotation n) (A : Finset (Edge n)) (t : ST1.Flag n) :
    (across σ (if t.1.1 ∈ A then 0 else 2) t).1.1 = t.1.1 := by
  split_ifs
  · rw [P70.across_zero, P70.edgeFlip_apply]
  · rw [P70.across_two]

/-- Off the edge `e` the two loop graphs agree. -/
theorem adj_off {σ : Rotation n} {A B : Finset (Edge n)} {e : Edge n}
    (hAB : ∀ f, f ≠ e → (f ∈ A ↔ f ∈ B)) {t u : ST1.Flag n}
    (h : (interfaceGraph σ B).Adj t u) (hu : u.1.1 ≠ e) : (interfaceGraph σ A).Adj t u := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with (h1 | h1) | (h1 | h1)
  · exact Or.inl (Or.inl h1)
  · have ht : t.1.1 ≠ e := by
      rw [← across_edge σ B t, h1]; exact hu
    exact Or.inl (Or.inr (by simpa only [hAB _ ht] using h1))
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (by simpa only [hAB _ hu] using h1))

theorem load_step {σ : Rotation n} {A B S S' : Finset (Edge n)} {e : Edge n}
    (hAB : ∀ f, f ≠ e → (f ∈ A ↔ f ∈ B)) (hS : ∀ f, f ≠ e → f ∈ S' → f ∈ S) {K : ℕ}
    (hK : ∀ L, load σ A S L ≤ K) (L : Interface σ B) : load σ B S' L ≤ 5 * K + 4 := by
  refine L.ind ?_
  intro t₀
  let E : Finset (ST1.Flag n) := Finset.univ.image (fun p : Bool × Bool => ((e, p.1), p.2))
  have hE : E.card ≤ 4 := Finset.card_image_le.trans (by simp)
  have hmem (t : ST1.Flag n) : t ∈ E ↔ t.1.1 = e := by
    rcases t with ⟨⟨f, b⟩, c⟩
    simp only [E, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, ⟨h, -⟩, -⟩; exact h.symm
    · rintro rfl; exact ⟨b, c, ⟨rfl, rfl⟩, rfl⟩
  let W : ST1.Flag n → Finset (ST1.Flag n) := fun u => Finset.univ.filter (fun t =>
    (interfaceGraph σ A).connectedComponentMk t = (interfaceGraph σ A).connectedComponentMk u ∧
      t.1.1 ∈ S)
  have hsub : (Finset.univ.filter (fun t : ST1.Flag n => (interfaceGraph σ B).connectedComponentMk t =
      (interfaceGraph σ B).connectedComponentMk t₀ ∧ t.1.1 ∈ S')) ⊆
      E ∪ (insert t₀ E).biUnion W := by
    intro t ht
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ht).2
    by_cases hte : t.1.1 = e
    · exact Finset.mem_union_left _ ((hmem t).2 hte)
    have hQ : ∃ u ∈ insert t₀ E, (interfaceGraph σ A).Reachable t u := by
      refine reach_prop (G := interfaceGraph σ B)
        (Q := fun t => ∃ u ∈ insert t₀ E, (interfaceGraph σ A).Reachable t u) ?_
        (SimpleGraph.ConnectedComponent.eq.1 h1).symm ⟨t₀, Finset.mem_insert_self _ _, .rfl⟩
      rintro a b hab ⟨u, hu, hau⟩
      by_cases hb : b.1.1 = e
      · exact ⟨b, Finset.mem_insert_of_mem ((hmem b).2 hb), .rfl⟩
      · exact ⟨u, hu, (adj_off hAB hab hb).symm.reachable.trans hau⟩
    obtain ⟨u, hu, htu⟩ := hQ
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2
      ⟨Finset.mem_univ _, SimpleGraph.ConnectedComponent.eq.2 htu, hS _ hte h2⟩⟩)
  have h1 : ((insert t₀ E).biUnion W).card ≤ (insert t₀ E).card * K :=
    Finset.card_biUnion_le_card_mul _ _ _ fun u _ => hK _
  have h2 : (insert t₀ E).card ≤ 5 := (Finset.card_insert_le _ _).trans (by omega)
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h4 := Nat.mul_le_mul_right K h2
  change (Finset.univ.filter _).card ≤ _
  omega

/-- Discrete intermediate values along a growing set of edges of one colour. -/
theorem middle (σ : Rotation n) (fam : Finset (Edge n) → Finset (Edge n))
    (hfam : ∀ D e f, f ≠ e → (f ∈ fam D ↔ f ∈ fam (insert e D))) (K : ℕ) (D : Finset (Edge n)) :
    (∃ L, K ≤ load σ (fam D) D L) →
      ∃ D' L, K ≤ load σ (fam D') D' L ∧ load σ (fam D') D' L ≤ 5 * K + 4 := by
  induction D using Finset.induction_on with
  | empty =>
    rintro ⟨L, hL⟩
    refine ⟨∅, L, hL, ?_⟩
    simp [load]
  | insert e D he ih =>
    rintro ⟨L, hL⟩
    by_cases h : ∃ L, K ≤ load σ (fam D) D L
    · exact ih h
    · push Not at h
      exact ⟨insert e D, L, hL, load_step (hfam D e)
        (fun f hf hm => (Finset.mem_insert.1 hm).resolve_left hf) (fun L => (h L).le) L⟩

/-- A spanning tree: only one loop. -/
theorem exists_single_loop (M : PlanarMap n) :
    ∃ A : Finset (Edge n), interfaceCount M.val A = 1 := by
  let T : Finset (Finset (Edge n)) :=
    Finset.univ.filter (fun A => k M.val A + A.card = vertexCount M.val)
  have hT : T.Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Finset.card_empty, add_zero, P70.k_eq_natcard, P70.clusterGraph_empty,
      Nat.card_eq_fintype_card]
    rfl
  obtain ⟨A, hA, hmax⟩ := T.exists_max_image Finset.card hT
  have hA' := (Finset.mem_filter.1 hA).2
  have hjoin (e : Edge n) : (clusterGraph M.val A).connectedComponentMk (e, false) =
      (clusterGraph M.val A).connectedComponentMk (e, true) := by
    by_contra hne
    have he : e ∉ A := by
      intro he
      apply hne
      apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      exact ⟨by simp, Or.inl (Or.inr ⟨he, by simp [P70.edgeFlip_apply]⟩)⟩
    have hk : k M.val (insert e A) + 1 = k M.val A := by
      rw [P70.k_eq_natcard, P70.k_eq_natcard, P70.cluster_insert_graph]
      exact P70.joinEdge_card_different _ _ _ hne
    have hc := Finset.card_insert_of_notMem he
    have := hmax (insert e A) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
    omega
  have hr (x y : Dart n) : (clusterGraph M.val A).Reachable x y := by
    refine SimpleGraph.ConnectedComponent.eq.1 (P70.reachable_invariant
      (clusterGraph M.val Finset.univ) (clusterGraph M.val A).connectedComponentMk ?_
      (M.property.1 x y))
    have hflip (a : Dart n) : (clusterGraph M.val A).connectedComponentMk a =
        (clusterGraph M.val A).connectedComponentMk (edgeFlip n a) := by
      rcases a with ⟨f, b⟩
      rw [P70.edgeFlip_apply]
      cases b
      · exact hjoin f
      · exact (hjoin f).symm
    have hrot (a : Dart n) : (clusterGraph M.val A).connectedComponentMk a =
        (clusterGraph M.val A).connectedComponentMk (M.val a) :=
      SimpleGraph.ConnectedComponent.eq.2 (P70.cluster_rotation M.val A a)
    rintro a b ⟨-, (h | ⟨-, h⟩) | (h | ⟨-, h⟩)⟩
    · rw [← h]; exact hrot a
    · rw [← h]; exact hflip a
    · rw [← h]; exact (hrot b).symm
    · rw [← h]; exact (hflip b).symm
  have hk1 : k M.val A = 1 := by
    letI : Subsingleton (clusterGraph M.val A).ConnectedComponent :=
      SimpleGraph.Preconnected.subsingleton_connectedComponent hr
    letI : Unique (clusterGraph M.val A).ConnectedComponent :=
      { default := (clusterGraph M.val A).connectedComponentMk (root n)
        uniq := fun _ => Subsingleton.elim _ _ }
    exact Fintype.card_unique
  have he := P70.interface_euler (M, A)
  refine ⟨A, ?_⟩
  dsimp only at he
  omega

/-- Some colour of some loop is in the window, in flags. -/
theorem exists_load (M : PlanarMap n) {K : ℕ} (hK : K ≤ 2 * (n : ℕ)) :
    ∃ (A : Finset (Edge n)) (L : Interface M.val A) (c : Bool),
      K ≤ load M.val A (if c then Aᶜ else A) L ∧
      load M.val A (if c then Aᶜ else A) L ≤ 5 * K + 4 := by
  obtain ⟨A, hA⟩ := exists_single_loop M
  obtain ⟨L, hL⟩ := Fintype.card_eq_one_iff.1 hA
  have hsum : load M.val A A L + load M.val A Aᶜ L = 4 * (n : ℕ) := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ST1.Flag n)))
      (fun t => t.1.1 ∈ A)
    have hc : (Finset.univ : Finset (ST1.Flag n)).card = 4 * (n : ℕ) := by
      simp [ST1.Flag, ST1.Dart]; ring
    rw [hc] at h
    simpa only [load, hL, true_and, Finset.mem_compl] using h
  by_cases h : K ≤ load M.val A A L
  · obtain ⟨D, L', h1, h2⟩ := middle M.val id
      (fun D e f hf => by simp [hf]) K A ⟨L, h⟩
    exact ⟨D, L', false, h1, h2⟩
  · have h' : ∀ B, B = A → ∃ L, K ≤ load M.val B Aᶜ L := by
      rintro _ rfl
      exact ⟨L, by omega⟩
    obtain ⟨D, L', h1, h2⟩ := middle M.val compl
      (fun D e f hf => by simp [hf]) K Aᶜ (h' _ (compl_compl A))
    refine ⟨Dᶜ, L', true, ?_, ?_⟩
    · simpa only [ite_true, compl_compl] using h1
    · simpa only [ite_true, compl_compl] using h2

#print axioms exists_load
end CriticalFK.P192

import CriticalFK.P73Duality

noncomputable section
open scoped Classical BigOperators
namespace CriticalFK.P73
open ST1 S03 SimpleGraph

variable {n : ℕ+}

def inTriangleLoop (T : Decorated n) (L : TriangleLoop T) (a : Dart n) : Prop :=
  ∃ h : a.1 ∈ T.2, (loopGraph T).connectedComponentMk ⟨a, h⟩ = L

theorem inTriangleLoop_crossed (T : Decorated n) (L : TriangleLoop T) {a : Dart n}
    (ha : inTriangleLoop T L a) : a.1 ∈ T.2 := ha.choose

theorem inTriangleLoop_exists (T : Decorated n) (L : TriangleLoop T) :
    ∃ a, inTriangleLoop T L a := by
  obtain ⟨a, rfl⟩ := Quot.exists_rep L
  exact ⟨a.val, a.property, rfl⟩

theorem inTriangleLoop_of_face (T : Decorated n) (L : TriangleLoop T) {a b : Dart n}
    (ha : inTriangleLoop T L a) (hb : b.1 ∈ T.2) (hf : faceOf T.1 a = faceOf T.1 b) :
    inTriangleLoop T L b := by
  obtain ⟨ha, hL⟩ := ha
  refine ⟨hb, ?_⟩
  rw [← hL]
  apply ConnectedComponent.eq.mpr
  by_cases h : a = b
  · subst b; exact .rfl
  · exact (Adj.reachable (show (loopGraph T).Adj ⟨a, ha⟩ ⟨b, hb⟩ from
      ⟨fun hab => h (congrArg Subtype.val hab), Or.inl (Or.inl hf)⟩)).symm

theorem inTriangleLoop_flip (T : Decorated n) (L : TriangleLoop T) (a : Dart n) :
    inTriangleLoop T L (edgeFlip n a) ↔ inTriangleLoop T L a := by
  have step : ∀ a : Dart n, inTriangleLoop T L a → inTriangleLoop T L (edgeFlip n a) := by
    intro a ha
    obtain ⟨ha, hL⟩ := ha
    have hb : (edgeFlip n a).1 ∈ T.2 := by simpa [P70.edgeFlip_apply] using ha
    refine ⟨hb, ?_⟩
    rw [← hL]
    apply ConnectedComponent.eq.mpr
    exact (Adj.reachable (show (loopGraph T).Adj ⟨a, ha⟩ ⟨edgeFlip n a, hb⟩ from
      ⟨fun h => (edgeFlip_ne' a) (congrArg Subtype.val h).symm, Or.inl (Or.inr rfl)⟩)).symm
  exact ⟨fun h => by simpa only [edgeFlip_involutive'] using step (edgeFlip n a) h, step a⟩

def loopEdgeSet (T : Decorated n) (L : TriangleLoop T) : Finset (Edge n) :=
  Finset.univ.filter (fun i => inTriangleLoop T L (i, false))

def loopFaceSet (T : Decorated n) (L : TriangleLoop T) : Finset (Face T.1.val) :=
  Finset.univ.filter (fun f => ∃ a, faceOf T.1 a = f ∧ inTriangleLoop T L a)

def loopDartSet (T : Decorated n) (L : TriangleLoop T) : Finset (Dart n) :=
  Finset.univ.filter (inTriangleLoop T L)

theorem mem_loopEdgeSet (T : Decorated n) (L : TriangleLoop T) (a : Dart n) :
    a.1 ∈ loopEdgeSet T L ↔ inTriangleLoop T L a := by
  rcases a with ⟨i, b⟩
  cases b
  · simp [loopEdgeSet]
  · simp only [loopEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [P70.edgeFlip_apply] using inTriangleLoop_flip T L (i, true)

theorem mem_loopFaceSet (T : Decorated n) (L : TriangleLoop T) (f : Face T.1.val) :
    f ∈ loopFaceSet T L ↔ ∃ a, faceOf T.1 a = f ∧ inTriangleLoop T L a := by
  simp [loopFaceSet]

theorem loopFaceSet_nonempty (T : Decorated n) (L : TriangleLoop T) :
    (loopFaceSet T L).Nonempty := by
  obtain ⟨a, ha⟩ := inTriangleLoop_exists T L
  exact ⟨faceOf T.1 a, (mem_loopFaceSet T L _).mpr ⟨a, rfl, ha⟩⟩

theorem crossed_not_boundary {p : ℕ} {T : Decorated n} (h : IsDisk p T)
    {a : Dart n} (ha : a.1 ∈ T.2) : faceOf T.1 a ≠ faceOf T.1 (root n) := by
  intro hf
  have hm : a ∈ (faceDarts T.1 (faceOf T.1 (root n))).filter (fun d => d.1 ∈ T.2) := by
    simp [faceDarts, hf, ha]
  have hc := Finset.card_pos.mpr ⟨a, hm⟩
  change 0 < crossedDegree T (faceOf T.1 (root n)) at hc
  rw [h.2.2.1] at hc
  omega

theorem boundary_not_loopFaceSet {p : ℕ} {T : Decorated n} (h : IsDisk p T)
    (L : TriangleLoop T) : faceOf T.1 (root n) ∉ loopFaceSet T L := by
  rintro hf
  obtain ⟨a, ha, hL⟩ := (mem_loopFaceSet T L _).mp hf
  exact crossed_not_boundary h (inTriangleLoop_crossed T L hL) ha

theorem loopDartSet_by_edge (T : Decorated n) (L : TriangleLoop T) :
    loopDartSet T L = (loopEdgeSet T L) ×ˢ Finset.univ := by
  ext a
  simp [loopDartSet, ← mem_loopEdgeSet T L a]

theorem loopDartSet_card (T : Decorated n) (L : TriangleLoop T) :
    (loopDartSet T L).card = 2 * (loopEdgeSet T L).card := by
  rw [loopDartSet_by_edge, Finset.card_product]
  simp [Nat.mul_comm]

theorem loopDartSet_face (T : Decorated n) (L : TriangleLoop T) (f : Face T.1.val)
    (hf : f ∈ loopFaceSet T L) :
    (loopDartSet T L).filter (fun a => faceOf T.1 a = f) =
      (faceDarts T.1 f).filter (fun a => a.1 ∈ T.2) := by
  obtain ⟨b, hbf, hb⟩ := (mem_loopFaceSet T L f).mp hf
  ext a
  simp only [loopDartSet, faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ha, haf⟩
    exact ⟨haf, inTriangleLoop_crossed T L ha⟩
  · rintro ⟨haf, ha⟩
    exact ⟨inTriangleLoop_of_face T L hb ha (hbf.trans haf.symm), haf⟩

theorem loop_faces_edges {p : ℕ} {T : Decorated n} (h : IsDisk p T)
    (L : TriangleLoop T) : (loopFaceSet T L).card = (loopEdgeSet T L).card := by
  have hs : ∑ f ∈ loopFaceSet T L,
      ((loopDartSet T L).filter (fun a => faceOf T.1 a = f)).card = (loopDartSet T L).card := by
    refine (Finset.sum_card_fiberwise_eq_card_filter
      (loopDartSet T L) (loopFaceSet T L) (faceOf T.1)).trans ?_
    apply congrArg Finset.card
    apply Finset.filter_eq_self.mpr
    intro a ha
    have ha' : inTriangleLoop T L a := (Finset.mem_filter.mp ha).2
    exact (mem_loopFaceSet T L _).mpr ⟨a, rfl, ha'⟩
  have ht : ∀ f ∈ loopFaceSet T L,
      ((loopDartSet T L).filter (fun a => faceOf T.1 a = f)).card = 2 := by
    intro f hf
    rw [loopDartSet_face T L f hf]
    change crossedDegree T f = 2
    exact (h.2.2.2.1 f (fun he => boundary_not_loopFaceSet h L (he ▸ hf))).2
  simp only [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul] at hs
  rw [loopDartSet_card] at hs
  omega

#print axioms loop_faces_edges
#print axioms boundary_not_loopFaceSet
end CriticalFK.P73

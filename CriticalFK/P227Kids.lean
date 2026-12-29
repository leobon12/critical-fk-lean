import CriticalFK.P227Atlas
import CriticalFK.P231Callers
import CriticalFK.P221StageLabels

/-! P227: two big callers with one picture have the same small children, hence the same subtrees below them. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P227
open S10 S11

/-- A component which stays in the common window is a component of the other set. -/
theorem comp_eq {S S' V : Set ℂ} {x : ℂ} (hx : x ∈ S) (hS : IsOpen S) (e : S ∩ V = S' ∩ V) (hc : closure (connectedComponentIn S x) ⊆ V) :
    connectedComponentIn S x = connectedComponentIn S' x := by
  have hsub : connectedComponentIn S x ⊆ S' := fun z hz => (e.subset ⟨connectedComponentIn_subset _ _ hz, hc (subset_closure hz)⟩).1
  have hxm := mem_connectedComponentIn hx
  refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxm hsub) ?_
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (u := connectedComponentIn S x) (v := (closure (connectedComponentIn S x))ᶜ) hS.connectedComponentIn isClosed_closure.isOpen_compl
    (Set.disjoint_left.2 fun z h1 h2 => h2 (subset_closure h1)) (fun z hz => ?_) ⟨x, mem_connectedComponentIn (hsub hxm), hxm⟩
  by_cases hzc : z ∈ closure (connectedComponentIn S x)
  · left
    have hzS : z ∈ S := (e.superset ⟨connectedComponentIn_subset _ _ hz, hc hzc⟩).1
    have h1 : IsPreconnected (insert z (connectedComponentIn S x)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hzc subset_closure)
    exact h1.subset_connectedComponentIn (mem_insert_of_mem _ hxm) (insert_subset hzS (connectedComponentIn_subset _ _)) (mem_insert _ _)
  · exact Or.inr hzc

theorem node_mk {V V' D D' : Window} {F : Fld D} {F' : Fld D'} {x x' : ℝ} {p p' a a' : Bool} (h1 : V = V') (h2 : x = x') (h3 : restrictField V F = restrictField V F')
    (h4 : p = p') (h5 : a = a') : (⟨V, x, restrictField V F, p, a⟩ : HalfNode) = ⟨V', x', restrictField V' F', p', a'⟩ := by
  subst h1 h2 h4 h5; rw [h3]

variable {K₂ : Set ℂ} {U : Window} {δ : ℝ} {m : ℕ} {A : Balls K₂ U δ m} {O : Fin m → Window} {d : DepthReader} {b : ComparisonBase} {C C' : UnroutedCaller} {s s' : ℕ}

theorem off_open (D : Window) (B : Layer) : IsOpen (points D \ B.trace) := by
  rw [← P202.points_offL]; exact (P202.offL D B).isOpen

theorem raw_cell {D : Window} {B : Layer} {i : ℕ} (h : CellIndex D B i) : points (cell D B i) = rawCell D B i := by
  unfold cell
  rw [ite_eq_left h]
  exact (off_open D B).connectedComponentIn.interior_eq

/-- **The small children agree.** -/
theorem same_child (H : Base d b U A O) (hC : CanonicalCaller d (b.scalar s) (b.roots s) C) (hC' : CanonicalCaller d (b.scalar s') (b.roots s') C')
    (hbig : A.Big C) (hbig' : A.Big C') (h : A.pic O C = A.pic O C') (lv' : P214.Live C'.node) {c : ℝ} {i : ℕ} (hp : (nextHalf c C.node i).present = true)
    {V : Window} (hV : points V ⊆ K₂) (hVU : V ≤ U) (hin : closure (points (nextHalf c C.node i).domain) ⊆ points V) (hb : Bornology.IsBounded (points V)) :
    nextHalf c C.node i = nextHalf c C'.node i := by
  obtain ⟨lv, hi, -⟩ := P231.child_flags hp
  have hi : CellIndex C.node.domain (hl C) i := hi
  have hD : points (nextHalf c C.node i).domain = rawCell C.node.domain (hl C) i := raw_cell hi
  rw [hD] at hin
  obtain ⟨p1, p2⟩ := pic_dom H hC hC' hbig hbig' h
  have cut : ∀ {S S' : Set ℂ}, S ∩ K₂ = S' ∩ K₂ → ∀ z ∈ points V, z ∈ S ↔ z ∈ S' := fun h z hz => ⟨fun hh => (h.subset ⟨hh, hV hz⟩).1, fun hh => (h.superset ⟨hh, hV hz⟩).1⟩
  have eS : (points C.node.domain \ (hl C).trace) ∩ points V = (points C'.node.domain \ (hl C').trace) ∩ points V := by
    ext z
    refine and_congr_left fun hz => ?_
    rw [Set.mem_sdiff, Set.mem_sdiff, cut p1 z hz, cut p2 z hz]
  have oS : IsOpen (points C.node.domain \ (hl C).trace) := off_open _ _
  have eq : rawCell C.node.domain (hl C) i = rawCell C'.node.domain (hl C') i := comp_eq hi.1 oS eS hin
  have hqm : rationalPoint i ∈ rawCell C.node.domain (hl C) i := mem_connectedComponentIn hi.1
  have hi' : CellIndex C'.node.domain (hl C') i := by
    refine ⟨(eS.subset ⟨hi.1, hin (subset_closure hqm)⟩).1, fun n hn => ?_⟩
    rw [← eq]; exact hi.2 n hn
  have eV : cell C.node.domain (hl C) i = cell C'.node.domain (hl C') i := by
    unfold cell; rw [ite_eq_left hi, ite_eq_left hi', eq]
  -- a boundary point of the cell lies on the layer
  have oD : IsOpen (rawCell C.node.domain (hl C) i) := oS.connectedComponentIn
  obtain ⟨j, z, hz, hzB⟩ : ∃ j, ∃ z ∈ frontier (rawCell C.node.domain (hl C) i), z ∈ points (A.B j) ∧ z ∈ (hl C).trace ∧ z ∈ K₂ := by
    have hne : (frontier (rawCell C.node.domain (hl C) i)).Nonempty := by
      by_contra hh
      rw [Set.not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hh
      rcases hh with hh | hh
      · rw [hh] at hqm; exact hqm
      · have hu : points V = univ := univ_subset_iff.1 (hh ▸ (subset_closure.trans hin))
        rw [hu] at hb
        exact NormedSpace.unbounded_univ ℝ ℂ hb
    obtain ⟨z, hz⟩ := hne
    have hzV := hin (frontier_subset_closure hz)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (A.cover (hV hzV))
    refine ⟨j, z, hz, hj, ?_, hV hzV⟩
    by_contra hzT
    have hzd : z ∈ closure (points C.node.domain) := closure_mono ((connectedComponentIn_subset _ _).trans sdiff_subset) (frontier_subset_closure hz)
    have hzD : z ∈ points C.node.domain := by
      by_contra hh
      refine hzT ((H.fine j s C hC).1.1 ?_)
      exact ⟨hzd, fun hi => hh (interior_subset hi)⟩
    rw [oD.frontier_eq] at hz
    refine hz.2 ?_
    have h1 : IsPreconnected (insert z (rawCell C.node.domain (hl C) i)) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hz.1 subset_closure)
    have hzS : z ∈ points C.node.domain \ (hl C).trace := ⟨hzD, hzT⟩
    exact h1.subset_connectedComponentIn (mem_insert_of_mem _ hqm) (insert_subset hzS (connectedComponentIn_subset _ _)) (mem_insert _ _)
  have hne : ((hl C).trace ∩ points (A.B j)).Nonempty := ⟨z, hzB.2.1, hzB.1⟩
  have hp' := (pic_agree H hC hC' hbig hbig' h j).pat hne
  -- the labels
  have hm : C.node.mean = C'.node.mean := congrArg (fun x : Pic m => x.2.1) h
  have eL : (hl C).label i = (hl C').label i := by
    obtain ⟨y, hy⟩ : (points (A.B j) ∩ rawCell C.node.domain (hl C) i).Nonempty := mem_closure_iff.1 (frontier_subset_closure hz) _ (A.B j).isOpen hzB.1
    obtain ⟨n, hn⟩ : ∃ n, rationalPoint n ∈ points (A.B j) ∩ rawCell C.node.domain (hl C) i := by
      obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 ((A.B j).isOpen.inter oD) y hy
      obtain ⟨n, hn⟩ := P201.rat_dense (z := y) hε
      exact ⟨n, hs hn⟩
    have k1 := connectedComponentIn_subset _ _ hn.2
    have k2 : rationalPoint n ∈ points C'.node.domain \ (hl C').trace := connectedComponentIn_subset _ _ (eq ▸ hn.2 : rationalPoint n ∈ rawCell C'.node.domain (hl C') i)
    have hL := congrFun (congrArg Layer.label (congrFun (congrArg CellPattern.layers hp') 0)) n
    have t0 : stageTrace C 0 = (hl C).trace := stage_zero (H.fine j s C hC).1.1
    have t0' : stageTrace C' 0 = (hl C').trace := stage_zero (H.fine j s' C' hC').1.1
    change (if _ then _ else _) = if _ then _ else _ at hL
    rw [ite_eq_left ⟨⟨hn.1, k1.1⟩, by rw [t0]; exact k1.2⟩, ite_eq_left ⟨⟨hn.1, k2.1⟩, by rw [t0']; exact k2.2⟩] at hL
    have mean : ∀ {C : UnroutedCaller}, CellIndex C.node.domain (hl C) i → rationalPoint n ∈ rawCell C.node.domain (hl C) i →
        stageMean C 0 (rationalPoint n) = (hl C).label i - C.node.mean * heightGap := fun {C} hi hn => by
      have hmem : rationalPoint n ∈ points (cell C.node.domain (hl C) i) := by rw [raw_cell hi]; exact hn
      have hx : cellIndexAt C.node.domain (hl C) (rationalPoint n) = i := P221.cellIndexAt_of_mem hmem
      unfold stageMean
      rw [ite_eq_left (show (0 : Fin 2).val = 0 from rfl)]
      show layerMean C.node.domain (hl C) (rationalPoint n) - _ = _
      unfold layerMean
      rw [ite_eq_left ⟨i, hmem⟩, hx]
    rw [mean hi hn.2, mean hi' (eq ▸ hn.2), hm] at hL
    exact sub_left_injective hL
  have hsub : points (cell C.node.domain (hl C) i) ⊆ points V := by rw [raw_cell hi]; exact subset_closure.trans hin
  have hF : restrictField (cell C.node.domain (hl C) i) C.node.field = restrictField (cell C.node.domain (hl C) i) C'.node.field := by
    refine pic_field H hC hC' hbig hbig' h ⟨z, hzB.2.1, hzB.2.2⟩ (fun x hx => hVU (hsub hx)) (P202.cell_le' _ _ _) ?_
    rw [eV]; exact P202.cell_le' _ _ _
  have l1 : (C.node.present = true ∧ C.node.active = true ∧ CellIndex C.node.domain (halfLayer C.node.domain C.node.mean C.node.field) i) := ⟨lv.1, lv.2, hi⟩
  have l2 : (C'.node.present = true ∧ C'.node.active = true ∧ CellIndex C'.node.domain (halfLayer C'.node.domain C'.node.mean C'.node.field) i) := ⟨lv'.1, lv'.2, hi'⟩
  have ed : (halfLayer C.node.domain C.node.mean C.node.field).label i / heightGap = (halfLayer C'.node.domain C'.node.mean C'.node.field).label i / heightGap := congrArg (· / heightGap) eL
  exact node_mk eV ed hF (decide_eq_decide.2 (iff_of_true l1 l2)) (decide_eq_decide.2 (and_congr (iff_of_true l1 l2) (by rw [ed])))

end CriticalFK.P227
#print axioms CriticalFK.P227.same_child

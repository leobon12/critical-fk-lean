import CriticalFK.P2008Rims
import CriticalFK.P2043Moved
import CriticalFK.P1551Pair

/-! P2008, part 4: **the source number of a root** (`P1553.Roots`) for one pair. `number_same`: two fresh visits with one region in U, one touching point and one source on the sphere have the same source
number, if both explorations have one real field on U. `roots_copies`: two copies which are locally the same (`K13.SameLocal`): if the cell of a root lies in P, the central loop lies in O, so the central
loops and the root points are the same, and an address with the same cell is a root too. `roots_moved`: two explorations with one signed field and one central wall (`P1993.Alike`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2008
open CriticalFK.I01 hiding region
open P1552 P1553
open P598 (core)
open P1855 (Nest cell region centreOf)
open P2043 (Plain Measured)
open P209 (TwoSides)
open S10 (Occurs walls Wall)

section Sides
/-- The two sides of a loop are determined by its trace. -/
theorem one_of {T A B A' B' : Set Sph} (h : TwoSides T A B) (h' : TwoSides T A' B') : A' = A ∨ A' = B := by
  have e : A ∪ B = A' ∪ B' := h.union.trans h'.union.symm
  have key : ∀ {A B : Set Sph}, TwoSides T A B → A ∪ B = A' ∪ B' → A' ⊆ A → A' = A := fun {A B} h e s => by
    refine s.antisymm ?_
    refine (h.connA.isPreconnected.subset_or_subset h'.openA h'.openB h'.disj (e ▸ subset_union_left)).resolve_right fun k => ?_
    obtain ⟨x,hx⟩ := h'.connA.nonempty
    exact disjoint_left.1 h'.disj hx (k (s hx))
  rcases h'.connA.isPreconnected.subset_or_subset h.openA h.openB h.disj (e ▸ subset_union_left) with k | k
  · exact .inl (key h e k)
  · exact .inr (key h.symm (by rw [union_comm, e]) k)
end Sides

section One
variable {w : Full} {V : Visits}

/-- The cell of a fresh address is its region, without slits. -/
theorem fresh_region (hT : Tour w V) (hc : ∀ n, K13.Met w.2.1 n → S11.ValidQuantumChart K13.depth (K13.alone w.2.1).1 0 n) {a : S12.Address} (h0 : (V a).start = 0) :
    core .marks w.1.1 a = closure (region (w.1.1,w.2) (V a).caller) ∧ interior (closure (region (w.1.1,w.2) (V a).caller)) = region (w.1.1,w.2) (V a).caller ∧
      cell (w.1.1,w.2) (V a) = region (w.1.1,w.2) (V a).caller := by
  have e : cell (w.1.1,w.2) (V a) = region (w.1.1,w.2) (V a).caller := by
    unfold cell region
    rw [(P2043.fresh_data hT.1 a h0).2.1]; rfl
  refine ⟨((hT.2 a).2.1).trans (congrArg closure e),?_,e⟩
  exact P2067.fits_regular (P1864.fits_of (hc _ (P1991.tour_met hT.1 a)))

theorem root_start (hT : K13.IsTour w.2 V) {a : S12.Address} (ha : a = [] ∨ a = [0]) : (V a).start = 0 ∧ (K13.quantum w.2.1 (V a).caller).embed (V a).touch = w.2.2 := by
  rcases ha with rfl | rfl
  · exact ⟨hT.blue.start,by rw [hT.blue.caller]; exact hT.blue.touch⟩
  · exact ⟨hT.red.start,by rw [hT.red.caller]; exact hT.red.touch⟩

/-- The region of a root is a side of the central loop. -/
theorem root_sides (hw : Plain w) (hT : Tour w V) {a : S12.Address} (ha : a = [] ∨ a = [0]) : ∃ B, TwoSides (centreOf (w.1.1,w.2)) (region (w.1.1,w.2) (V a).caller) B := by
  have hs := hw.whole.able.known.seen
  have hc := P1551.centred (r := (w.1.1,w.2)) hw.whole.able.known.shown
  have key : ∀ (b : Bool) n, K13.IsRoot w.2.1 b n → ∃ B, TwoSides (centreOf (w.1.1,w.2)) (region (w.1.1,w.2) n) B := fun b n hn => by
    obtain ⟨W,t,h1,h2,h3⟩ := P1551.root_side (r := (w.1.1,w.2)) hs hn hc
    exact ⟨W.side t.opp,by rw [h2, ← h3]; exact P209.sides (P202.valid_of (hs.nice.valid false) h1) t⟩
  rcases ha with rfl | rfl
  · exact key true _ (by rw [hT.1.blue.caller]; exact hT.1.roots true)
  · exact key false _ (by rw [hT.1.red.caller]; exact hT.1.roots false)

/-- **A fresh address whose region is a side of the central loop is a root.** -/
theorem is_root (hw : Plain w) (hT : Tour w V) {b : S12.Address} (h0 : (V b).start = 0) {B : Set Sph}
    (hB : TwoSides (centreOf (w.1.1,w.2)) (region (w.1.1,w.2) (V b).caller) B) : b = [] ∨ b = [0] := by
  have hc := hw.whole.able.known.shown.charts
  obtain ⟨B₁,h₁⟩ := root_sides hw hT (.inl rfl)
  obtain ⟨B₂,h₂⟩ := root_sides hw hT (.inr rfl)
  have hN := hw.rimmed.sound.nest V hT.1 fun a => (hT.2 a).2.1
  have hd : Disjoint (region (w.1.1,w.2) (V []).caller) (region (w.1.1,w.2) (V [0]).caller) := by
    have := hN.roots
    rwa [(fresh_region hT hc hT.1.blue.start).2.2, (fresh_region hT hc hT.1.red.start).2.2] at this
  have e₂ : region (w.1.1,w.2) (V [0]).caller = B₁ := (one_of h₁ h₂).resolve_left fun k => by
    obtain ⟨x,hx⟩ := h₂.connA.nonempty
    exact disjoint_left.1 hd (k ▸ hx) hx
  have eq : ∀ a, (V a).start = 0 → region (w.1.1,w.2) (V b).caller = region (w.1.1,w.2) (V a).caller → b = a := fun a h e =>
    hw.unique hT _ _ (by rw [(fresh_region hT hc h0).1, (fresh_region hT hc h).1, e])
  rcases one_of h₁ hB with k | k
  · exact .inl (eq _ hT.1.blue.start k)
  · exact .inr (eq _ hT.1.red.start (k.trans e₂.symm))
end One

section Two
variable {U P O : Window} {w w' : Full} {V V' : Visits}

/-- **One region, one touching point, one source: one source number.** -/
theorem number_same (hT : K13.IsTour w.2 V) (hT' : K13.IsTour w'.2 V') (M : Measured w V) (M' : Measured w' V') (hL : restrictField U w.2.1.1.2.1 = restrictField U w'.2.1.1.2.1)
    {a b : S12.Address} (h0 : (V a).start = 0) (h0' : (V' b).start = 0) (e : region (w.1.1,w.2) (V a).caller = region (w'.1.1,w'.2) (V' b).caller)
    (hU : region (w.1.1,w.2) (V a).caller ⊆ onSphere U) (ht : (K13.quantum w.2.1 (V a).caller).embed (V a).touch = (K13.quantum w'.2.1 (V' b).caller).embed (V' b).touch)
    (hs : S11.sourcePoint (K13.alone w.2.1) 0 (V a).caller = S11.sourcePoint (K13.alone w'.2.1) 0 (V' b).caller) :
    (V a).sourceNumber w.2.1 = (V' b).sourceNumber w'.2.1 := by
  obtain ⟨f1,-,f3,-⟩ := P2043.fresh_data hT a h0
  obtain ⟨f1',-,f3',-⟩ := P2043.fresh_data hT' b h0'
  have C := (M.callers _ ⟨a,rfl⟩ (V a).goal).1
  have C' := (M'.callers _ ⟨b,rfl⟩ (V' b).goal).1
  obtain ⟨_,_,_,G⟩ := C.node
  obtain ⟨_,_,_,G'⟩ := C'.node
  unfold K13.Visit.sourceNumber
  rw [ite_eq_left f1, ite_eq_left f1']
  exact P2043.turn_same C.fits C'.fits C.chart.2.2 C'.chart.2.2 hL (M.disks _ ⟨a,rfl⟩) (M'.disks _ ⟨b,rfl⟩) e hU f3 G.marks.1 f3' G'.marks.1 ht hs

variable (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hF' : Finish w' V')
include h h' hF hF'

/-- The two regions are the same. -/
theorem start_region (hc : ∀ n, K13.Met w.2.1 n → S11.ValidQuantumChart K13.depth (K13.alone w.2.1).1 0 n)
    (hc' : ∀ n, K13.Met w'.2.1 n → S11.ValidQuantumChart K13.depth (K13.alone w'.2.1).1 0 n) {a b : S12.Address} (h0 : (V a).start = 0) (h0' : (V' b).start = 0)
    (T : Together P O w.2 V (V a).caller (V a).goal 0 w'.2 V' (V' b).caller (V' b).goal 0) :
    core .marks w.1.1 a = core .marks w'.1.1 b ∧ region (w.1.1,w.2) (V a).caller = region (w'.1.1,w'.2) (V' b).caller ∧ closure (region (w.1.1,w.2) (V a).caller) ⊆ onSphere P := by
  have e := T.same
  have i := T.inside
  rw [← h0, ← P2043.core_remnant h hF a] at i
  have e1 := P2043.core_remnant h hF a
  have e2 := P2043.core_remnant h' hF' b
  rw [h0] at e1
  rw [h0'] at e2
  have k : core .marks w.1.1 a = core .marks w'.1.1 b := e1.trans (e.trans e2.symm)
  obtain ⟨c1,c2,-⟩ := fresh_region h.tour hc h0
  obtain ⟨c1',c2',-⟩ := fresh_region h'.tour hc' h0'
  refine ⟨k,?_,c1 ▸ i⟩
  rw [← c2, ← c1, k, c1', c2']

/-- **Roots of two copies.** -/
theorem roots_copies (hw : Plain w) (hw' : Plain w') (hS : K13.SameLocal P O w.2 w'.2) (hL : restrictField U w.2.1.1.2.1 = restrictField U w'.2.1.1.2.1)
    (hPO : onSphere P ⊆ onSphere O) (hPU : onSphere P ⊆ onSphere U) : Roots P O w V w' V' := by
  intro a b ha h0' T
  have hc := hw.whole.able.known.shown.charts
  have hc' := hw'.whole.able.known.shown.charts
  obtain ⟨h0,ht⟩ := root_start h.tour.1 ha
  obtain ⟨-,e,i⟩ := start_region h h' hF hF' hc hc' h0 h0' T
  have mn := P1991.tour_met h.tour.1 a
  have mm := P1991.tour_met h'.tour.1 b
  have hin : S11.InternalCaller (K13.caller w.2.1 (V a).caller) (points O) := fun z hz => by
    refine P201.mem_onSphere.1 (hPO (i ?_))
    refine image_closure_subset_closure_image P209.hcoe.continuous (mem_image_of_mem _ hz) |> closure_mono ?_
    rintro _ ⟨y,hy,rfl⟩
    exact (P1864.mem_region (hc _ mn)).2 hy
  obtain ⟨hsrc,-⟩ := hS.1.2.2.1 _ _ mn.1 mm.1 hin (T.look.2 (.inl hin))
  -- the central loop is the rim of the region
  obtain ⟨B,hB⟩ := root_sides hw h.tour ha
  have hcO : centreOf (w.1.1,w.2) ⊆ onSphere O := hB.clA.trans (i.trans hPO)
  have hcc : centreOf (w.1.1,w.2) = centreOf (w'.1.1,w'.2) := hS.1.2.1 hcO
  have hρ : w.2.2 = w'.2.2 := hS.2 (.inl hcO)
  rw [e, hcc] at hB
  obtain ⟨-,ht'⟩ := root_start h'.tour.1 (is_root hw' h'.tour h0' hB)
  exact number_same h.tour.1 h'.tour.1 (hw.measured h.tour) (hw'.measured h'.tour) hL h0 h0' e (subset_closure.trans (i.trans hPU)) (ht.trans (hρ.trans ht'.symm)) hsrc

/-- **Roots of the moved exploration w and of r'.** -/
theorem roots_alike {W U₀ V₀ : Window} (hc : ∀ n, K13.Met w.2.1 n → S11.ValidQuantumChart K13.depth (K13.alone w.2.1).1 0 n) (hM : Measured w V) (hw' : Plain w')
    (al : P1993.Alike U₀ V₀ W w V w') (hPW : onSphere P ⊆ onSphere W) (hPU : onSphere P ⊆ onSphere U₀) : Roots P O w V w' V' := by
  intro a b ha h0' T
  have hc' := hw'.whole.able.known.shown.charts
  have o : P1853.Over (w.1.1,w.2) (w'.1.1,w'.2) := ⟨al.signed.symm,al.root.symm⟩
  obtain ⟨h0,ht⟩ := root_start h.tour.1 ha
  obtain ⟨h1',ht'⟩ := root_start h'.tour.1 ha
  obtain ⟨k,e,i⟩ := start_region h h' hF hF' hc hc' h0 h0' T
  have mn := P1991.tour_met h.tour.1 a
  -- the caller has the same number in both
  have en : (V a).caller = (V' a).caller := by
    rcases ha with rfl | rfl
    · rw [h.tour.1.blue.caller, h'.tour.1.blue.caller]; exact P1853.root_over o true
    · rw [h.tour.1.red.caller, h'.tour.1.red.caller]; exact P1853.root_over o false
  have er : region (w.1.1,w.2) (V a).caller = region (w'.1.1,w'.2) (V a).caller := by
    have f := P1864.fits_of (hc _ mn)
    rw [show K13.caller w.2.1 (V a).caller = K13.caller w'.2.1 (V a).caller from P1853.caller_over o _] at f
    exact P2056.region_fits f (P1864.fits_of (hc' _ ((P1853.met_over o _).1 mn)))
  obtain rfl : b = a := by
    refine hw'.unique h'.tour _ _ ?_
    rw [← k, (fresh_region h.tour hc h0).1, (fresh_region h'.tour hc' h1').1, er, en]
  refine number_same h.tour.1 h'.tour.1 hM (hw'.measured h'.tour) al.real.symm h0 h0' e (subset_closure.trans (i.trans hPU)) (ht.trans (al.spot.symm.trans ht'.symm)) ?_
  rw [← en]
  refine (al.source _ ⟨b,rfl⟩ ?_).symm
  obtain ⟨B,hB⟩ := root_sides hw' h'.tour ha
  obtain ⟨x,hx⟩ := hB.connA.nonempty
  rw [← e] at hx
  exact ⟨x,subset_closure hx,hPW (i (subset_closure hx))⟩

end Two
end CriticalFK.P2008
#print axioms CriticalFK.P2008.roots_copies
#print axioms CriticalFK.P2008.roots_alike

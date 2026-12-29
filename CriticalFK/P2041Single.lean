import CriticalFK.P2041Once

/-! P2041: **`P2058.Single` for one exploration** (`single_of`), with no probability. A route runs in the open region only on the half-layer of its caller (`P227.SFan.Ok.onE`); if the nodes of two callers
have a common point which lies on both half-layers, they are one node (`one_node`), since a node below another one misses its half-layer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2041
open CriticalFK.I01
open S10 P214 P223 P202 P231
open P1552 P1553
open P2072 (Room)
open P227 (Slot slotFan slot_ok slot_test slot_path slot_region)

/-- A node strictly below N misses the half-layer of N. -/
theorem miss {J : AuxiliaryField} {W : Wall} {s : Side} {a l : List ℕ} (hl : l ≠ []) {z : ℂ} (hz : z ∈ points (swp J W s (a ++ l)).domain) : z ∉ (lay (swp J W s a)).trace := by
  obtain ⟨i,l,rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [swp_append] at hz
  have h1 : z ∈ points (cell (swp J W s a).domain (lay (swp J W s a)) i) := fold_domain_le l (nextHalf (baseMean W s) (swp J W s a) i) hz
  have h2 : z ∈ points (P202.offL (swp J W s a).domain (lay (swp J W s a))) := P202.cell_le _ _ _ h1
  rw [P202.points_offL] at h2; exact h2.2

/-- **A common point on both half-layers.** -/
theorem one_node {J : AuxiliaryField} (hJ : Fair J) {W V R : Wall} (hW : Occurs (walls false J) W) (hV : Occurs (walls false J) V) (hR : Occurs (walls false J) R) {s t : Side}
    (rW : W = R ∨ Disjoint R.loop.trace (W.side s)) (rV : V = R ∨ Disjoint R.loop.trace (V.side t)) {a b : List ℕ} (la : Live (swp J W s a)) (lb : Live (swp J V t b)) {z : ℂ}
    (za : z ∈ points (swp J W s a).domain) (zb : z ∈ points (swp J V t b).domain) (ta : z ∈ (lay (swp J W s a)).trace) (tb : z ∈ (lay (swp J V t b)).trace) :
    swp J W s a = swp J V t b := by
  have hS := hJ.good.valid false
  have vW := valid_of hS hW
  have vV := valid_of hS hV
  have hzW : pt z ∈ W.side s := by
    have h := swp_le J W s _ za
    rwa [P209.points_sideWindow vW] at h
  have hzV : pt z ∈ V.side t := by
    have h := swp_le J V t _ zb
    rwa [P209.points_sideWindow vV] at h
  by_cases hl : W.loop = V.loop
  · obtain ⟨k₁, w₁⟩ := id hW
    obtain ⟨k₂, w₂⟩ := id hV
    have e := hS.2.1 _ _ _ _ w₁ w₂ hl
    have eW : W = V := by rw [e] at w₁; exact Option.some_injective _ (w₁.symm.trans w₂)
    subst eW
    have es : s = t := by
      rcases P209.side_cases s t with h | h
      · exact h.symm
      · rw [h] at hzV; exact ((P209.sides vW s).disj.le_bot ⟨hzW, hzV⟩).elim
    subst es
    rcases fold_prefix a b _ la.1 lb.1 z za zb with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · by_cases h : l = []
      · rw [h, List.append_nil]
      · exact absurd ta (miss h zb)
    · by_cases h : l = []
      · rw [h, List.append_nil]
      · exact absurd tb (miss h za)
  · exfalso
    rcases nested hS hW hV hR hl rW rV ⟨_, hzW, hzV⟩ with h | h
    · exact disjoint_left.1 (drawn_miss hJ.good hW hV hl h a la) (swp_le J V t _ zb) ta
    · exact disjoint_left.1 (drawn_miss hJ.good hV hW (Ne.symm hl) h b lb) (swp_le J W s _ za) tb

variable {w : Full} {V : Visits}

/-- A point of a route in the region is on the half-layer. -/
theorem on_layer (H : Good w V) (slots : ∀ n, K13.Met w.2.1 n → Slot K13.depth (K13.alone w.2.1) 0 n) {n j : ℕ} (hn : Visited V n) {y : Sph} (hy : y ∈ route w.2 n j)
    (hR : y ∈ P1862.region (tr w) n) {O : Window} (hO : y ∈ onSphere O) :
    ∃ z, pt z = y ∧ z ∈ (lay (K13.caller w.2.1 n).node).trace ∧ z ∈ points (K13.caller w.2.1 n).node.domain := by
  have hM : K13.Met w.2.1 n := by obtain ⟨a,rfl⟩ := id hn; exact P1991.tour_met H.tour.1 a
  have hS := slots n hM
  have ok := slot_ok hS.all.ok
  have yj := slot_test hS.all.ok j
  obtain ⟨a,b,a0,ab,b1,ea,-,-⟩ := (H.level.line n hn j _ _).1 (route_iff.1 hy)
  have ht : y ∈ ((slotFan ∅ K13.depth (K13.alone w.2.1) 0 n).P (S11.targetPoint (K13.alone w.2.1) 0 n j)).trace := by
    rw [slot_path hS.all.ok yj]
    exact ⟨a,⟨a0,ab.trans b1⟩,ea⟩
  obtain ⟨g,hg,hgy⟩ := ok.onE _ yj y ht (by rw [slot_region]; exact hR)
  have h1 : y ∈ (slotFan ∅ K13.depth (K13.alone w.2.1) 0 n).lay ∩ onSphere O := ⟨⟨g,hg,hgy⟩,hO⟩
  rw [hS.all.lay O] at h1
  obtain ⟨z,⟨h2,h3⟩,h4⟩ := h1
  exact ⟨z,h4,h2,h3.1⟩

/-- **Two callers which look the same in O and have a common arc there.** -/
theorem single_of (H : Good w V) (R : Room (tr w)) (slots : ∀ n, K13.Met w.2.1 n → Slot K13.depth (K13.alone w.2.1) 0 n) : P2058.Single w V := by
  intro O n m hn hm hl j k u r hur hr harc
  have met' : ∀ {n}, Visited V n → K13.Met w.2.1 n := fun ⟨a,h⟩ => h ▸ P1991.tour_met H.tour.1 a
  have hMn := met' hn
  have hMm := met' hm
  have hS := slots n hMn
  have ok := slot_ok hS.all.ok
  have yj := slot_test hS.all.ok j
  have hu : (u : ℝ≥0∞) < life w.2 n j := lt_trans (by exact_mod_cast hur) hr
  -- a point of the arc in the open region
  obtain ⟨x,hx,hxR⟩ : ∃ x ∈ Icc u r, track w.2 n j x ∈ P1862.region (tr w) n := by
    obtain ⟨a,b,a0,ab,b1,ea,eb,hf⟩ := (H.level.line n hn j _ _).1 ⟨u,r,hur.le,hr,rfl,rfl⟩
    have hab : a < b := lt_of_le_of_ne ab fun h => hur.ne (H.level.inj n hn j hu hr (by rw [← ea, ← eb, h]))
    obtain ⟨c,hc,hcR⟩ := ok.enters _ yj a b a0 hab b1
    rw [slot_path hS.all.ok yj, slot_region] at hcR
    have hcf : (S11.fanPortion K13.depth (K13.alone w.2.1) 0 n (S11.targetPoint (K13.alone w.2.1) 0 n j)).run c ≠
        (S11.fanPortion K13.depth (K13.alone w.2.1) 0 n (S11.targetPoint (K13.alone w.2.1) 0 n j)).finish := fun h => by
      have hs := ok.simple _ yj
      rw [slot_path hS.all.ok yj] at hs
      have : c = 1 := hs ⟨a0.trans hc.1.le,hc.2.le.trans b1⟩ ⟨zero_le_one,le_rfl⟩ h
      linarith [hc.2]
    obtain ⟨x1,x2,g1,g2,g3,g4⟩ := (H.level.line n hn j _ _).2 ⟨a,c,a0,hc.1.le,hc.2.le.trans b1,ea,rfl,hcf⟩
    obtain ⟨x3,x4,h1,h2,h3,h4⟩ := (H.level.line n hn j _ _).2 ⟨c,b,a0.trans hc.1.le,hc.2.le,b1,rfl,eb,hf⟩
    obtain rfl := H.level.inj n hn j (lt_of_le_of_lt (by exact_mod_cast g1) g2) hu g3
    obtain rfl := H.level.inj n hn j h2 hr h4
    obtain rfl := H.level.inj n hn j g2 (lt_of_le_of_lt (by exact_mod_cast h1) h2) (g4.trans h3.symm)
    exact ⟨x2,⟨g1,h1⟩,g4 ▸ hcR⟩
  obtain ⟨hO,γ,hγ,eγ⟩ := harc x hx
  have hxl : (x : ℝ≥0∞) < life w.2 n j := lt_of_le_of_lt (by exact_mod_cast hx.2) hr
  have hRm : track w.2 n j x ∈ P1862.region (tr w) m := ((region_of R R hMn hMm hl.1).subset ⟨hxR,hO⟩).1
  obtain ⟨z,e1,t1,d1⟩ := on_layer H slots hn (self_mem hxl) hxR hO
  obtain ⟨z',e2,t2,d2⟩ := on_layer H slots hm (j := k) (y := track w.2 n j x) ⟨γ,hγ,eγ⟩ hRm hO
  obtain rfl : z' = z := P202.pt_inj (e2.trans e1.symm)
  -- one node
  have live : ∀ {n}, Visited V n → Live (K13.caller w.2.1 n).node := fun ⟨a,h⟩ => h ▸ P2072.visited_live R (r := tr w) H.tour.1 a
  have ln := live hn
  have lm := live hm
  obtain ⟨s,a,W,hC,e⟩ := R.facts.own n hMn
  obtain ⟨t,b,X,hC',e'⟩ := R.facts.own m hMm
  have nn : (K13.caller w.2.1 n).node = swp (P1901.signs (tr w)) W s a := by
    refine (congrArg S11.UnroutedCaller.node e).trans ?_
    exact P231.caller_node hC.wall
  have nm : (K13.caller w.2.1 m).node = swp (P1901.signs (tr w)) X t b := by
    refine (congrArg S11.UnroutedCaller.node e').trans ?_
    exact P231.caller_node hC'.wall
  obtain ⟨C,c1,c2⟩ := P2072.rooted R.good
  have key : (K13.caller w.2.1 n).node = (K13.caller w.2.1 m).node := by
    rw [nn] at t1 d1 ln
    rw [nm] at t2 d2 lm
    rw [nn, nm]
    exact one_node R.facts.fair (P231.occurs_of R.facts.fair hC.wall hC.parity) (P231.occurs_of R.facts.fair hC'.wall hC'.parity) (P231.occurs_of R.facts.fair c1 c2)
      (P2072.root_off hC c1) (P2072.root_off hC' c1) ln lm d1 d2 t1 t2
  exact P1896.slot_unique (b := P1853.baseOf w.2) (s := 0) R.facts.fair (P2072.rooted R.good) hMn.1 hMm.1 (congrArg (fun N : HalfNode => N.domain) key) (congrArg S11.CellPattern.kind hl.1)

end CriticalFK.P2041
#print axioms CriticalFK.P2041.single_of

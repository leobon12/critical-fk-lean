import CriticalFK.P1260Segment
import CriticalFK.P1260Root
import CriticalFK.P1259Count
import CriticalFK.P526Base
import CriticalFK.P526Contact

/-! P1260: climbing in the recursion. From a vertex of a root disk the chain of its trunks leads
back to the root; each step costs one trunk diameter and one bounded number of links. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1260
open S03 I01 F14 S19

variable {n : ℕ} {x : I01.FiniteSample n}

/-- Joined vertices are at most as far as the length of the walk. -/
theorem joined_distance {m : ℕ} {u v : S19.FiniteDart n}
    (h : P388.Joined (ST1.representative x.1.1).1.val m
      ((ST1.vertexGraph (ST1.representative x.1.1).1.val).connectedComponentMk u)
      ((ST1.vertexGraph (ST1.representative x.1.1).1.val).connectedComponentMk v)) :
    primalDistance x.1 u v ≤ m := by
  obtain ⟨w, hw⟩ := h
  have h : ((ST1.primalGraph (ST1.representative x.1.1).1.val).dist _ _) ≤ m :=
    (SimpleGraph.dist_le w).trans hw
  change (((ST1.primalGraph (ST1.representative x.1.1).1.val).dist _ _ : ℕ) : ℝ) ≤ m
  exact_mod_cast h

/-- The cost of three links, when all faces have degree at most `D`. -/
def linkCost (D : ℕ) : ℝ := 4 * (2*D+5)

theorem link_distance {D : ℕ}
    (hD : ∀ a, incidenceDegree (ST1.faceRotation (ST1.representative x.1.1).1.val) a ≤ D)
    {y y' : ST1.FlagSphere (ST1.representative x.1.1).1.val}
    (h : Link (ST1.representative x.1.1) 3 y y') (hy : IsCorner (ST1.representative x.1.1) y')
    {u v : S19.FiniteDart n} (hu : At _ u y) (hv : At _ v y') :
    primalDistance x.1 v u ≤ linkCost D := by
  have h1 := joined_distance (x := x) (link_cost hD h.symm hy hv hu)
  refine h1.trans (le_of_eq ?_)
  simp only [linkCost]; push_cast; ring

theorem has_corner {n : ℕ+} {M : ST1.Decorated n} {T : EmbeddedDisk M} (hp : 0 < T.filling.1) {y}
    (h : Has T y) : IsCorner M y := by
  rcases h with ⟨a, rfl⟩ | ⟨h, -⟩
  · exact origin_corner M _
  · omega

/-- The sum of the costs along the line of `a`, from place `i` on (place `i` not counted). -/
def lineCost (F : ℕ → ℝ) (c : ℝ) : ℕ → DiskCode → List ℕ → ℝ
  | _, _, [] => 0
  | i, d, j :: a => match (recursiveChildren d)[j]? with
    | none => 0
    | some e => match i with
      | 0 => F e.perimeter + c + lineCost F c 0 e a
      | i+1 => lineCost F c i e a

theorem climb {D : ℕ}
    (hD : ∀ a, incidenceDegree (ST1.faceRotation (ST1.representative x.1.1).1.val) a ≤ D)
    (F : ℕ → ℝ) (fuel : ℕ) : ∀ z : EmbeddedCode (ST1.representative x.1.1), P1253.Good z →
    0 < z.1.perimeter → z.1.nodes < fuel →
    (∀ w ∈ balancedNodes fuel z, 0 < w.1.perimeter →
      ∀ u ∈ Icc 0 (originalTrunk x.1 w).lifetime, ∀ v ∈ Icc 0 (originalTrunk x.1 w).lifetime,
        primalDistance x.1 (siteAt x w u) (siteAt x w v) ≤ F w.1.perimeter) →
    ∀ d y, At _ d y → Has z.2 y →
      ∃ a, codeAt a z.1 ≠ none ∧ ∀ i ≤ a.length,
        ∃ w ∈ balancedNodes fuel z, (i = 0 → w = z) ∧ codeAt (a.take i) z.1 = some w.1 ∧ 0 < w.1.perimeter ∧
          ∃ t ∈ Icc 0 (originalTrunk x.1 w).lifetime,
            primalDistance x.1 d (siteAt x w t) ≤ linkCost D + lineCost F (linkCost D) i z.1 a := by
  induction fuel with
  | zero => intro z _ _ h; omega
  | succ fuel ih =>
    intro z hz hp hn hF d y hd hy
    have hzp : 0 < z.2.filling.1 := by rw [← P503.represents_perimeter hz.rep]; exact hp
    have hyc := has_corner hzp hy
    obtain ⟨s1, s2⟩ := segment_link z.1.perimeter (segmentBudget z.1.perimeter) z.1 z.2 hz
    have hself : z ∈ balancedNodes (fuel+1) z := by rw [balancedNodes]; exact List.mem_cons_self
    rcases s2 y hy with ⟨q, hq, hqp, hqy⟩ | ⟨U, hU, hl⟩
    · have hq' : q ∈ balancedChildren z := List.mem_filter.2 ⟨hq, by simpa using hqp⟩
      obtain ⟨gq, -, hqn⟩ := P1253.children_good z hz hp q hq'
      have hsub : ∀ w ∈ balancedNodes fuel q, w ∈ balancedNodes (fuel+1) z := fun w hw => by
        rw [balancedNodes]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨q, hq', hw⟩)
      obtain ⟨a, ha, hw⟩ := ih q gq hqp (by omega) (fun w hw => hF w (hsub w hw)) d y hd hqy
      obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hq'
      have hc : (recursiveChildren z.1)[j]? = some q.1 := by
        rw [← P1259.children_codes z hz, List.getElem?_map, List.getElem?_eq_getElem hj, hjq]; rfl
      refine ⟨j :: a, by simpa [codeAt, hc] using ha, ?_⟩
      intro i hi
      cases i with
      | succ i =>
        obtain ⟨w, h1, -, h2, h3, t, h4, h5⟩ := hw i (by simpa using hi)
        refine ⟨w, hsub w h1, by simp, by simpa [codeAt, hc] using h2, h3, t, h4, ?_⟩
        simpa only [lineCost, hc] using h5
      | zero =>
        obtain ⟨w, h1, h2, -, h3, t, h4, h5⟩ := hw 0 (Nat.zero_le _)
        obtain rfl := h2 rfl
        obtain ⟨U, hU, hl⟩ := s1 w hq hqp
        obtain ⟨t0, ht0, ht⟩ := trunk_visits x.1 z hz hp hU
        refine ⟨z, hself, fun _ => rfl, rfl, hp, t0, ht0, ?_⟩
        have hhead : w.2 ∈ embeddedSegment w.1.perimeter (segmentBudget w.1.perimeter) w.1 w.2 :=
          List.mem_of_getElem? (P1288.segment_head _ _ _ _)
        obtain ⟨t1, ht1, htt⟩ := trunk_visits x.1 w gq hqp hhead
        have a1 : At (ST1.representative x.1.1) (siteAt x w t1) w.2.tip := by
          unfold siteAt; rw [htt]; exact read_at x.1 _
        have a0 : At (ST1.representative x.1.1) (siteAt x z t0) U.tip := by
          unfold siteAt; rw [ht]; exact read_at x.1 _
        have hwp : 0 < w.2.filling.1 := by rw [← P503.represents_perimeter gq.rep]; exact hqp
        have e1 := link_distance hD hl (has_corner hwp (tip_has _)) a0 a1
        have e2 := hF w (hsub w h1) hqp t h4 t1 ht1
        have e3 := P526.primal_triangle x.1 d (siteAt x w t) (siteAt x w t1)
        have e4 := P526.primal_triangle x.1 d (siteAt x w t1) (siteAt x z t0)
        simp only [lineCost, hc]
        linarith
    · obtain ⟨t, ht, htU⟩ := trunk_visits x.1 z hz hp hU
      refine ⟨[], by simp [codeAt], fun i hi => ⟨z, hself, fun _ => rfl, by simp [codeAt], hp, t, ht, ?_⟩⟩
      have h1 : At _ (siteAt x z t) U.tip := by
        unfold siteAt; rw [htU]; exact read_at x.1 _
      have := link_distance hD hl hyc h1 hd
      simpa [lineCost] using this

end CriticalFK.P1260

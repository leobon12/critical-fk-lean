import CriticalFK.P1991Defs
import CriticalFK.P1863Size
import CriticalFK.P1860Visit

/-! P1991: orders on the rim. The order of the lengths from a point x to points of the circle does not depend on the measure of length, and is kept by automorphisms of the disk
(`turn_order`); so offsets and labels have the same order in two charts of one caller (`spot_order`, `spot_sign`, `label_late`). Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open CriticalFK.I01
open K13 (Data)
open P1552 (Full Visits Tour Visited life track side jump piece)
open P1553 (aim height rimSpot)
open S04 (CircleLength lengthTurn boundaryCircle autMap DiskAut turn)

theorem turn_iff {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : CircleLength ν s) {x : ℂ} (hx : x ∈ boundaryCircle) (y z : ℂ) :
    lengthTurn ν x y < lengthTurn ν x z ↔ turn x y < turn x z := by
  rw [P91.coord_eq hs H, P91.coord_eq hs H]
  exact (P91.cdf_strict hs H hx).lt_iff_lt ⟨(P91.turn_mem x y).1,(P91.turn_mem x y).2.le⟩ ⟨(P91.turn_mem x z).1,(P91.turn_mem x z).2.le⟩

/-- **Orders on the circle**, for two lengths and two charts. -/
theorem turn_order {ν ν' : Measure ℂ} {s s' : ℝ} (hs : 0 < s) (H : CircleLength ν s) (hs' : 0 < s') (H' : CircleLength ν' s') (A : DiskAut) {x y z : ℂ}
    (hx : x ∈ boundaryCircle) (hy : y ∈ boundaryCircle) (hz : z ∈ boundaryCircle) :
    lengthTurn ν' x y < lengthTurn ν' x z ↔ lengthTurn ν (autMap A x) (autMap A y) < lengthTurn ν (autMap A x) (autMap A z) := by
  set μ := ν'.map (autMap A) with hμ
  have hm := P88.measurable_autMap A
  have Hμ : CircleLength μ s' := by
    have h := (P228.circleGood_of_length H').map_aut A
    exact ⟨h.1,by rw [hμ, Measure.map_apply hm .univ, preimage_univ]; exact H'.2.1,h.2.1,h.2.2⟩
  have e : ∀ w ∈ boundaryCircle, lengthTurn ν' x w = lengthTurn μ (autMap A x) (autMap A w) := fun w hw => by
    unfold S04.lengthTurn
    rw [P1863.arc_move hμ H'.1 hx hw, Hμ.2.1, H'.2.1]
  have hAx : autMap A x ∈ boundaryCircle := P88.autMap_circle A hx
  rw [e y hy, e z hz, turn_iff hs' Hμ hAx, turn_iff hs H hAx]

theorem turn_pos_iff {ν : Measure ℂ} {s : ℝ} (hs : 0 < s) (H : CircleLength ν s) {x y : ℂ} (hx : x ∈ boundaryCircle) :
    0 < lengthTurn ν x y ↔ lengthTurn ν x x < lengthTurn ν x y := by rw [P1860.turn_self hs H hx]

section One
variable {D : Data} {n j : ℕ}

/-- The place of a point of the rim of n, seen from the goal j: the part of the length from j on. -/
def place (D : Data) (n j : ℕ) (y : ℂ) : ℝ := lengthTurn (K13.rim D.1 n) (K13.target D.1 n j) y

/-- **The offset of a target** in words of its place. -/
theorem spot_val (F : P1860.NiceFan D.1 n) {s : ℝ} (hs : 0 < s) (H : CircleLength (K13.rim D.1 n) s) {u : ℝ≥0} (hp : 0 < sInf (side D n j .right '' Iic u)) {i : ℕ}
    {z : ℝ} (h : rimSpot D n j u i = some z) :
    (place D n j (K13.target D.1 n i) < place D n j (K13.source D.1 n) ∧ z = s * place D n j (K13.target D.1 n i)) ∨
    (place D n j (K13.source D.1 n) < place D n j (K13.target D.1 n i) ∧ z = s * (place D n j (K13.target D.1 n i) - 1)) := by
  have co : K13.source D.1 n ∈ boundaryCircle := F.ends.1
  have cj : K13.target D.1 n j ∈ boundaryCircle := (F.ends.2.2 j).1
  have ci : K13.target D.1 n i ∈ boundaryCircle := (F.ends.2.2 i).1
  have hinf : ∀ σ, sInf (side D n j σ '' Iic u) ≤ side D n j σ 0 := fun σ =>
    csInf_le ⟨0,by rintro _ ⟨t,-,rfl⟩; exact (F.run j).nonneg _ _⟩ ⟨0,mem_Iic.2 zero_le,rfl⟩
  have hR : height D n j .right i = s * place D n j (K13.target D.1 n i) := P1860.arc_turn hs H _ _
  have sR : side D n j .right 0 = s * place D n j (K13.source D.1 n) := (F.right j).trans (P1860.arc_turn hs H _ _)
  -- the length back to the goal
  have back : ∀ y ∈ boundaryCircle, y ≠ K13.target D.1 n j → lengthTurn (K13.rim D.1 n) y (K13.target D.1 n j) = 1 - place D n j y := fun y hy hne => by
    have b1 := P468.coord_mem hs H (a := K13.target D.1 n j) cj y
    have b0 : place D n j y ≠ 0 := fun h => hne (P1860.turn_zero hs H cj hy h).symm
    unfold place at b0 ⊢
    rw [P468.coord_change hs H (a := K13.target D.1 n j) cj hy cj, P1860.turn_self hs H cj, zero_sub, Int.fract_neg (by rwa [Int.fract_eq_self.2 b1]),
      Int.fract_eq_self.2 b1]
  have sL : side D n j .left 0 = s * (1 - place D n j (K13.source D.1 n)) := by
    rw [← back _ co (F.ends.2.2 j).2.symm]; exact (F.left j).trans (P1860.arc_turn hs H _ _)
  unfold rimSpot at h
  split_ifs at h with h1 h2 <;> obtain rfl := Option.some.inj h
  · refine .inl ⟨?_,hR⟩
    have := h1.trans_le (hinf .right)
    rw [hR, sR] at this
    exact lt_of_mul_lt_mul_left this hs.le
  · by_cases hij : i = j
    · subst hij
      exfalso
      have e : height D n i .right i = 0 := by rw [hR]; unfold place; rw [P1860.turn_self hs H cj, mul_zero]
      exact h1 (e ▸ hp)
    · have hL : height D n j .left i = s * (1 - place D n j (K13.target D.1 n i)) := by
        rw [← back _ ci fun h => hij (F.ends.2.1 h)]; exact P1860.arc_turn hs H _ _
      refine .inr ⟨?_,by rw [hL]; ring⟩
      have := h2.trans_le (hinf .left)
      rw [hL, sL] at this
      linarith [lt_of_mul_lt_mul_left this hs.le]

/-- The later label of a target, for an address which is not fresh: 1 if the target is gone, else a fraction which increases with the offset. -/
theorem label_val {w : Full} {V : Visits} (hF : P1553.Finish w V) (a : S12.Address) (hs : (V a).sourceNumber w.2.1 = 0) :
    ∃ L P : ℝ, 0 < P ∧ (∀ i z, rimSpot w.2 (V a).caller (V a).goal (V a).start i = some z → 0 ≤ L + z ∧ L + z < P) ∧
      ∀ i, (V a).label w.2.1 i = match rimSpot w.2 (V a).caller (V a).goal (V a).start i with | none => 1 | some z => (L + z) / P := by
  set n := (V a).caller with hn
  set j := (V a).goal with hj
  set t := (V a).start with ht
  have hv : Visited V n := ⟨a,rfl⟩
  have hl : (t : ℝ≥0∞) < life w.2 n j := hF.starts a
  have hpos : ∀ σ, ∀ x ≤ t, 0 < side w.2 n j σ x := fun σ x hx => hF.positive n hv j σ x (lt_of_le_of_lt (by exact_mod_cast hx) hl)
  have hinf : ∀ σ, sInf (side w.2 n j σ '' Iic t) ≤ side w.2 n j σ t := fun σ =>
    csInf_le ⟨0,by rintro _ ⟨x,hx,rfl⟩; exact (hpos σ x hx).le⟩ (mem_image_of_mem _ (mem_Iic.2 le_rfl))
  have hP : 0 < side w.2 n j .left t + side w.2 n j .right t := add_pos (hpos _ _ le_rfl) (hpos _ _ le_rfl)
  have key : ∀ i z, rimSpot w.2 n j t i = some z → 0 ≤ side w.2 n j .left t + z ∧ side w.2 n j .left t + z < side w.2 n j .left t + side w.2 n j .right t := by
    intro i z hr
    unfold rimSpot at hr
    split_ifs at hr with h1 h2 <;> obtain rfl := Option.some.inj hr
    · exact ⟨add_nonneg (hpos _ _ le_rfl).le (P1553.height_nonneg _ _ _ _ _),by linarith [h1.trans_le (hinf _)]⟩
    · have := h2.trans_le (hinf _)
      exact ⟨by linarith,by linarith [hpos .right t le_rfl,P1553.height_nonneg w.2 n j .left i]⟩
  refine ⟨side w.2 n j .left t,_,hP,key,fun i => ?_⟩
  have hs' : (V a).spot w.2.1 i = (rimSpot w.2 n j t i).map fun z => side w.2 n j .left t + z := by
    unfold K13.Visit.spot rimSpot
    change (if height w.2 n j .right i < sInf (side w.2 n j .right '' Iic t) then some (side w.2 n j .left t + height w.2 n j .right i)
      else if height w.2 n j .left i < sInf (side w.2 n j .left '' Iic t) then some (side w.2 n j .left t - height w.2 n j .left i) else none) = _
    split_ifs <;> simp [sub_eq_add_neg]
  unfold K13.Visit.label
  rw [hs', hs]
  rcases hr : rimSpot w.2 n j t i with _ | z
  · rfl
  · obtain ⟨h1,h2⟩ := key i z hr
    show Int.fract (0 + (side w.2 n j .left t + z) / (side w.2 n j .left t + side w.2 n j .right t)) = _
    rw [zero_add, Int.fract_eq_self.2 ⟨div_nonneg h1 hP.le,(div_lt_one hP).2 h2⟩]
end One

end CriticalFK.P1991

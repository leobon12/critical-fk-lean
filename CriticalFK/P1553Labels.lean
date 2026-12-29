import CriticalFK.P1553Defs

/-! P1553: **the labels which are left**: `P598.kept` of a node, in words of its branch (`kept_eq`). No probability here. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1553
open CriticalFK.I01
open P1552
open P598 (sideOf sourceOf perimOf lifeOf)

theorem height_nonneg (D : K13.Data) (n j : ℕ) (σ : S07.Side) (i : ℕ) : 0 ≤ height D n j σ i := by
  cases σ <;> exact ENNReal.toReal_nonneg

section One
variable {w : Full} {V : Visits} {a : S12.Address} {p : S12.PrimaryNode}

/-- The place of a target at the start of its address. -/
theorem offset_eq (h : (V a).Shows w.2.1 a p) (hF : Finish w V) (i : ℕ) :
    P598.offset p i = rimSpot w.2 (V a).caller (V a).goal (V a).start i := by
  set n := (V a).caller with hn
  set j := (V a).goal with hj
  set t := (V a).start with ht
  have hv : Visited V n := ⟨a,rfl⟩
  have hl : (t : ℝ≥0∞) < life w.2 n j := hF.starts a
  have hle : ∀ x ≤ t, (x : ℝ≥0∞) < life w.2 n j := fun x hx => lt_of_le_of_lt (by exact_mod_cast hx) hl
  have hpos : ∀ σ, ∀ x ≤ t, 0 < side w.2 n j σ x := fun σ x hx => hF.positive n hv j σ x (hle x hx)
  have hinf : ∀ σ, sInf (side w.2 n j σ '' Iic t) ≤ side w.2 n j σ t := fun σ =>
    csInf_le ⟨0,by rintro _ ⟨x,hx,rfl⟩; exact (hpos σ x hx).le⟩ (mem_image_of_mem _ (mem_Iic.2 le_rfl))
  have s0 : sideOf p 0 0 = side w.2 n j .left t := by have := (h.sides 0).1; rwa [add_zero] at this
  have s1 : sideOf p 1 0 = side w.2 n j .right t := by have := (h.sides 0).2; rwa [add_zero] at this
  have hP : perimOf p = side w.2 n j .left t + side w.2 n j .right t := by unfold perimOf; rw [s0, s1]
  have hP0 : 0 < perimOf p := by rw [hP]; exact add_pos (hpos _ _ le_rfl) (hpos _ _ le_rfl)
  have hs : (V a).spot w.2.1 i = (rimSpot w.2 n j t i).map fun z => side w.2 n j .left t + z := by
    unfold K13.Visit.spot rimSpot
    change (if height w.2 n j .right i < sInf (side w.2 n j .right '' Iic t) then some (side w.2 n j .left t + height w.2 n j .right i)
      else if height w.2 n j .left i < sInf (side w.2 n j .left '' Iic t) then some (side w.2 n j .left t - height w.2 n j .left i) else none) = _
    split_ifs <;> simp [sub_eq_add_neg]
  unfold P598.offset
  rw [h.labels i]
  dsimp only
  unfold K13.Visit.label
  rw [hs]
  rcases hr : rimSpot w.2 n j t i with _ | z
  · simp
  -- the place is inside the rim
  have hz : 0 ≤ side w.2 n j .left t + z ∧ z < side w.2 n j .right t := by
    unfold rimSpot at hr
    split_ifs at hr with h1 h2 <;> obtain rfl := Option.some.inj hr
    · exact ⟨add_nonneg (hpos _ _ le_rfl).le (height_nonneg _ _ _ _ _),h1.trans_le (hinf _)⟩
    · have := h2.trans_le (hinf _)
      exact ⟨by linarith,by linarith [hpos .right t le_rfl,height_nonneg w.2 n j .left i]⟩
  simp only [Option.map_some]
  have e1 : (V a).len w.2.1 .left (V a).start + (V a).len w.2.1 .right (V a).start = perimOf p := hP.symm
  have hso : sourceOf p = (V a).sourceNumber w.2.1 := h.source
  rw [ite_eq_left (Int.fract_lt_one _), hso, e1]
  congr 1
  have h01 : (side w.2 n j .left t + z) / perimOf p ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hz.1 hP0.le,(div_lt_one hP0).2 (by rw [hP]; linarith [hz.2])⟩
  have e2 : Int.fract (Int.fract ((V a).sourceNumber w.2.1 + (side w.2 n j .left t + z) / perimOf p) - (V a).sourceNumber w.2.1) =
      (side w.2 n j .left t + z) / perimOf p := by
    rw [Int.fract_eq_iff]
    refine ⟨h01.1,h01.2,-⌊(V a).sourceNumber w.2.1 + (side w.2 n j .left t + z) / perimOf p⌋,?_⟩
    rw [Int.fract]; push_cast; ring
  rw [e2, div_mul_cancel₀ _ hP0.ne', s0]; ring

/-- A target which is on the rim at the time s of the address. -/
theorem remains_eq (h : (V a).Shows w.2.1 a p) (hF : Finish w V) {s : ℝ≥0} (hs : (((V a).start + s : ℝ≥0) : ℝ≥0∞) < life w.2 (V a).caller (V a).goal) (i : ℕ) :
    P598.remains p s i = rimSpot w.2 (V a).caller (V a).goal ((V a).start + s) i := by
  unfold P598.remains
  rw [offset_eq h hF]
  set n := (V a).caller with hn
  set j := (V a).goal with hj
  set t := (V a).start with ht
  have hv : Visited V n := ⟨a,rfl⟩
  have hle : ∀ x ≤ t + s, (x : ℝ≥0∞) < life w.2 n j := fun x hx => lt_of_le_of_lt (by exact_mod_cast hx) hs
  have hpos : ∀ σ, ∀ x ≤ t + s, 0 < side w.2 n j σ x := fun σ x hx => hF.positive n hv j σ x (hle x hx)
  have hts : t ≤ t + s := le_self_add
  have hR : ∀ σ, ∀ y ≤ t + s, height w.2 n j σ i < sInf (side w.2 n j σ '' Iic y) ↔ ∀ x ≤ y, height w.2 n j σ i < side w.2 n j σ x := fun σ y hy =>
    ⟨fun hx x hxy => hx.trans_le (csInf_le ⟨0,by rintro _ ⟨z,hz,rfl⟩; exact (hpos σ z (le_trans hz hy)).le⟩ (mem_image_of_mem _ hxy)),
      hF.below n hv j σ i y (hle y hy)⟩
  have hsp : ∀ x, sideOf p 0 x = side w.2 n j .left (t + x) ∧ sideOf p 1 x = side w.2 n j .right (t + x) := h.sides
  -- both conditions together
  have split : ∀ σ, (∀ x ≤ t + s, height w.2 n j σ i < side w.2 n j σ x) ↔
      (∀ x ≤ t, height w.2 n j σ i < side w.2 n j σ x) ∧ ∀ u ≤ s, height w.2 n j σ i < side w.2 n j σ (t + u) := fun σ =>
    ⟨fun hx => ⟨fun x hxt => hx x (hxt.trans hts),fun u hu => hx _ (by gcongr)⟩,fun hx x hxs => by
      rcases le_total x t with hl | hl
      · exact hx.1 x hl
      · obtain ⟨y,rfl⟩ := exists_add_of_le hl
        exact hx.2 y ((add_le_add_iff_left _).1 hxs)⟩
  unfold rimSpot
  simp only [hR _ t hts, hR _ (t + s) le_rfl, split]
  have hh := height_nonneg w.2 n j
  by_cases h1 : ∀ x ≤ t, height w.2 n j .right i < side w.2 n j .right x
  · rw [ite_eq_left h1]
    by_cases h2 : ∀ u ≤ s, height w.2 n j .right i < side w.2 n j .right (t + u)
    · rw [ite_eq_left ⟨h1,h2⟩, Option.filter_some, ite_eq_left]
      refine decide_eq_true fun u hu => ?_
      rw [(hsp u).1, (hsp u).2]
      exact ⟨by linarith [hh .right i,hpos .left (t + u) (by gcongr)],h2 u hu⟩
    · rw [ite_eq_right fun x => h2 x.2, Option.filter_some, ite_eq_right, ite_eq_right]
      · rintro ⟨h3,-⟩
        obtain ⟨e,-⟩ := hF.apart n hv j i (h1 0 zero_le) (h3 0 zero_le)
        exact h2 fun u hu => by rw [e]; exact hpos _ _ (by gcongr)
      · intro hd
        exact h2 fun u hu => by have := (of_decide_eq_true hd u hu).2; rwa [(hsp u).2] at this
  · have h1' : ¬((∀ x ≤ t, height w.2 n j .right i < side w.2 n j .right x) ∧ ∀ u ≤ s, height w.2 n j .right i < side w.2 n j .right (t + u)) :=
      fun x => h1 x.1
    rw [ite_eq_right h1, ite_eq_right h1']
    by_cases h3 : ∀ x ≤ t, height w.2 n j .left i < side w.2 n j .left x
    · rw [ite_eq_left h3]
      by_cases h4 : ∀ u ≤ s, height w.2 n j .left i < side w.2 n j .left (t + u)
      · rw [ite_eq_left ⟨h3,h4⟩, Option.filter_some, ite_eq_left]
        refine decide_eq_true fun u hu => ?_
        rw [(hsp u).1, (hsp u).2]
        exact ⟨neg_lt_neg (h4 u hu),by linarith [hh .left i,hpos .right (t + u) (by gcongr)]⟩
      · rw [ite_eq_right fun x => h4 x.2, Option.filter_some, ite_eq_right]
        intro hd
        exact h4 fun u hu => by have := (of_decide_eq_true hd u hu).1; rw [(hsp u).1] at this; exact neg_lt_neg_iff.1 this
    · have h3' : ¬((∀ x ≤ t, height w.2 n j .left i < side w.2 n j .left x) ∧ ∀ u ≤ s, height w.2 n j .left i < side w.2 n j .left (t + u)) :=
        fun x => h3 x.1
      rw [ite_eq_right h3, ite_eq_right h3']; rfl

/-- **The labels which are left.** -/
theorem kept_eq (h : (V a).Shows w.2.1 a p) (hF : Finish w V) {s : ℝ≥0} (hs : (((V a).start + s : ℝ≥0) : ℝ≥0∞) < life w.2 (V a).caller (V a).goal) (k : ℕ) :
    P598.kept p s k = nth (rimSpot w.2 (V a).caller (V a).goal ((V a).start + s)) k := by
  have : P598.remains p s = rimSpot w.2 (V a).caller (V a).goal ((V a).start + s) := funext (remains_eq h hF hs)
  unfold P598.kept nth
  rw [this]

/-- Nodes have positive perimeter. -/
theorem perim_pos (h : (V a).Shows w.2.1 a p) (hF : Finish w V) : 0 < perimOf p := by
  have h0 := h.sides 0
  rw [add_zero] at h0
  have e : perimOf p = side w.2 (V a).caller (V a).goal .left (V a).start + side w.2 (V a).caller (V a).goal .right (V a).start :=
    congrArg₂ (· + ·) h0.1 h0.2
  rw [e]
  exact add_pos (hF.positive _ ⟨a,rfl⟩ _ .left _ (hF.starts a)) (hF.positive _ ⟨a,rfl⟩ _ .right _ (hF.starts a))

end One

end CriticalFK.P1553
#print axioms CriticalFK.P1553.kept_eq

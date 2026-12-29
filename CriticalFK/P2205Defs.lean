import CriticalFK.P2025Rows

/-! P2205: branches of single labels (`P2025.Gap7`). The words of the plan: four statements on ONE surface and one chart. The wiring is not used, and no code has to be normal.
A single label is the active slot of the consumer q, or the slot which a bridge pairs with it. `LeadRule`: a passage or terminal q sees a single label only as its number 0, and only where its OTHER side list has a long arc which reaches 0.
`JumpRule`: which single labels a bridge or the root slice of a ring sees; `PairedSpot`: the paired slot stands at the place of the bridge; `SimpleRims`: a created interface is a simple curve. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2205
open I01 P701 P1622 P1624 P1998 P2025

def IsJump (r : MosaicRequest) : Prop := r.isJump = true

section One
variable {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (s : Ω × MosaicMarks)

/-- The positions from α to β lie strictly inside the interface p. -/
def Inner (p : BoundaryPort) (α β : ℝ) : Prop := ∃ α₀ β₀, 0 ≤ α₀ ∧ α₀ < α ∧ β < β₀ ∧ Covers x.primary.scale (face x c s p) α₀ β₀

/-- At the position ω of p an arc of labels of q reaches the number 0 of q. -/
def Touch (p q : BoundaryPort) (ω : ℝ) : Prop :=
  ∃ rev w v α β, ValAt x w v ∧ Arc x c s p q rev w α β ∧ α ≤ ω ∧ ω ≤ β ∧ v + (sgn rev : ℝ) * ω = 0

end One

/-- The same as `Touch`, with places. -/
def Reach {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (s : Ω × MosaicMarks) (p q : BoundaryPort) (ω : ℝ) : Prop :=
  ∃ rev v α β, Overlap x c s p q rev v α β ∧ α ≤ ω ∧ ω ≤ β ∧ v + (sgn rev : ℝ) * ω = 0

/-- Consumer a passage or a terminal: a branch without an arc has the number 0 in the consumer, and the other list of the consumer has an arc which reaches 0 at the same position. One exception: an untouched fresh terminal has ONE list, its rim from slot 0;
the inner side of its ring runs against it, (N - n) mod N, so that the position 0 has the number 0 and is alone; the other list is empty. -/
def LeadRule : SurfaceStatement := fun x _ c b s => ∀ i u l v rev k ω δ, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b] → (HasKind c IsSweep l ∨ HasKind c IsTerminal l) →
  LastAt x c s (i,true,u) (l,false,v) rev k ω → ValAt x (val x c s (i,true,u) (l,false,v) rev k) δ → ¬ LongAt x c s (i,true,u) (l,false,v) rev k ω →
    δ = -((sgn rev : ℝ) * ω) ∧ (Touch x c s (i,true,u) (l,false,1 - v) ω ∨ ω = 0 ∧ ∀ ω', ¬ Reach x c s (i,true,u) (l,false,1 - v) ω')

/-- Rows run from passages and rings to passages, terminals and jumps. -/
def RowKinds : SurfaceStatement := fun _ _ c b _ => ∀ i u l v rev k, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b] →
  (HasKind c IsSweep i ∨ HasKind c IsRing i) ∧ (HasKind c IsSweep l ∨ HasKind c IsTerminal l ∨ HasKind c IsJump l)

/-- Consumer a bridge or a slice of a ring. `A`: the active slot is a label of p, then it has the position 0 and stands in both lists of q. `C`: the slot paired by a bridge is a label of p; it has the position B > 0 and stands in the list σ of q only.
There are no other branches. -/
def JumpRule : SurfaceStatement := fun x _ c b s => ∀ i u l, HasKind c IsJump l → ∃ (A C : Prop) (σ : ℕ) (B : ℝ), 0 < B ∧
  (A → ∀ v < 2, ∃ rev k, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b]) ∧
  ∀ v < 2, ∀ rev, (∃ k, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b]) →
    (∀ k, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b] → ∃ ω, LastAt x c s (i,true,u) (l,false,v) rev k ω ∧ ValAt x (val x c s (i,true,u) (l,false,v) rev k) (-((sgn rev : ℝ) * ω)) ∧
      ¬ LongAt x c s (i,true,u) (l,false,v) rev k ω) ∧
    (∀ k k' ω, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b] → SlotRowQuery.transport (i,true,u) (l,false,v) rev k' ∈ c.rows[b] →
      LastAt x c s (i,true,u) (l,false,v) rev k ω → LastAt x c s (i,true,u) (l,false,v) rev k' ω → k = k') ∧
    ∀ ω, (∃ k, SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b] ∧ LastAt x c s (i,true,u) (l,false,v) rev k ω) ↔ (A ∧ ω = 0) ∨ (C ∧ v = σ ∧ ω = B)

/-- The slot of p which a jump (piece number n of the block) consumes at a positive position lies strictly inside of p, at the place of the piece. -/
def PairedSpot : SurfaceStatement := fun x _ c b s => ∀ (n : ℕ) i u l v rev k ω, (c.groups.getD b.val [])[n]? = some l → HasKind c IsJump l →
  SlotRowQuery.transport (i,true,u) (l,false,v) rev k ∈ c.rows[b] → LastAt x c s (i,true,u) (l,false,v) rev k ω → 0 < ω →
    (HasKind c IsSweep i ∨ HasKind c IsRing i) ∧ Inner x c s (i,true,u) ω ω ∧ (wholePiece x c b s n).Nonempty ∧
      ∀ α β, α < ω → ω < β → Inner x c s (i,true,u) α β → wholePiece x c b s n ⊆ rim x c s (i,true,u) α β

/-- The inner part of a created interface is a simple curve: disjoint windows have disjoint places. -/
def SimpleRims : SurfaceStatement := fun x _ c _ s => ∀ i u, (HasKind c IsSweep i ∨ HasKind c IsRing i) → u < 2 → ∀ α β α' β', α ≤ β → β < α' → α' ≤ β' →
  Inner x c s (i,true,u) α β → Inner x c s (i,true,u) α' β' → (rim x c s (i,true,u) α β).Nonempty ∧ Disjoint (rim x c s (i,true,u) α β) (rim x c s (i,true,u) α' β')

/-! ### One surface: where an arc reaches the number 0 -/
section
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {s : Ω × MosaicMarks} {p q : BoundaryPort}

theorem Touch.reach (hP : Tendsto x.primary.scale atTop atTop) {ω : ℝ} (h : Touch x c s p q ω) : Reach x c s p q ω := by
  obtain ⟨rev, w, v, α, β, h1, h2, h3⟩ := h
  exact ⟨rev, v, α, β, arc_overlap h2 hP h1, h3⟩

/-- Near ω there is a window of p which stands where the numbers from η to 2η of q stand. -/
theorem Reach.window {ω : ℝ} (h : Reach x c s p q ω) : ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ → ∃ α β, α ≤ β ∧ ω - 2 * η ≤ α ∧ β ≤ ω + 2 * η ∧ Inner x c s p α β ∧ rim x c s p α β = rim x c s q η (2 * η) := by
  obtain ⟨rev, v, α, β, ⟨h0, h1, h2, h3, h4, h5⟩, a1, a2, a3⟩ := h
  refine ⟨(β - α) / 2, by linarith, fun η e1 e2 => ?_⟩
  cases rev with
  | false =>
    simp only [P2025.lower, sgn, Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_mul] at h2 h5 a3
    refine ⟨ω + η, ω + 2 * η, by linarith, by linarith, by linarith, ⟨α, β, h0, by linarith, by linarith, h3⟩, ?_⟩
    rw [h5 _ _ (by linarith) (by linarith) (by linarith)]
    congr 1 <;> linarith
  | true =>
    simp only [P2025.lower, sgn, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h2 h5 a3
    refine ⟨ω - 2 * η, ω - η, by linarith, by linarith, by linarith, ⟨α, β, h0, by linarith, by linarith, h3⟩, ?_⟩
    rw [h5 _ _ (by linarith) (by linarith) (by linarith)]
    congr 1 <;> linarith

/-- **The number 0 of a consumer is reached at one position only.** -/
theorem reach_unique (S : ∀ α β α' β', α ≤ β → β < α' → α' ≤ β' → Inner x c s p α β → Inner x c s p α' β' → (rim x c s p α β).Nonempty ∧ Disjoint (rim x c s p α β) (rim x c s p α' β'))
    {ω ω' : ℝ} (h : Reach x c s p q ω) (h' : Reach x c s p q ω') : ω = ω' := by
  have key : ∀ {ω ω' : ℝ}, Reach x c s p q ω → Reach x c s p q ω' → ¬ ω < ω' := by
    intro ω ω' h h' hlt
    obtain ⟨a, a0, ha⟩ := h.window
    obtain ⟨b, b0, hb⟩ := h'.window
    obtain ⟨η, e0, e1⟩ := exists_between (lt_min (lt_min a0 b0) (show (0 : ℝ) < (ω' - ω) / 4 by linarith))
    have e2 := (e1.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
    have e3 := (e1.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
    have e4 := e1.trans_le (min_le_right _ _)
    obtain ⟨α, β, c1, c2, c3, c4, c5⟩ := ha η e0 e2
    obtain ⟨α', β', d1, d2, d3, d4, d5⟩ := hb η e0 e3
    obtain ⟨⟨w, hw⟩, hd⟩ := S α β α' β' c1 (by linarith) d1 c4 d4
    refine Set.disjoint_left.1 hd hw ?_
    rw [d5, ← c5]; exact hw
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))
end

/-! ### Twins -/
section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {c c' : FiniteChartCode} {s : Ω × MosaicMarks} {s' : Ω' × MosaicMarks}
  {p q p' q' : BoundaryPort} {t : ℝ} {z a : ℂ}

theorem reach_convert (ht : 0 < t) (ha : a ≠ 0) (hp : Converts x y t z a s.1 s'.1 (face x c s p) (face y c' s' p')) (hq : Converts x y t z a s.1 s'.1 (face x c s q) (face y c' s' q')) {ω : ℝ} :
    Reach x c s p q ω ↔ Reach y c' s' p' q' (ω / t) := by
  constructor
  · rintro ⟨rev, v, α, β, h1, h2, h3, h4⟩
    refine ⟨rev, v / t, α / t, β / t, (overlap_convert ht ha hp hq).1 h1, by gcongr, by gcongr, ?_⟩
    rw [← mul_div_assoc, ← add_div, h4, zero_div]
  · rintro ⟨rev, v, α, β, h1, h2, h3, h4⟩
    refine ⟨rev, t * v, t * α, t * β, (overlap_convert ht ha hp hq).2 ?_, ?_, ?_, ?_⟩
    · simpa only [mul_div_cancel_left₀ _ ht.ne'] using h1
    · rw [mul_comm]; exact (le_div_iff₀ ht).1 h2
    · rw [mul_comm]; exact (div_le_iff₀ ht).1 h3
    · have := congrArg (t * ·) h4
      simp only [mul_zero] at this
      rw [← this]; field_simp

theorem inner_convert (ht : 0 < t) (hp : Converts x y t z a s.1 s'.1 (face x c s p) (face y c' s' p')) {α β : ℝ} (hαβ : α ≤ β) (h : Inner y c' s' p' α β) :
    Inner x c s p (t * α) (t * β) ∧ rim y c' s' p' α β = affineSphere z a ⁻¹' rim x c s p (t * α) (t * β) := by
  obtain ⟨α₀, β₀, h0, h1, h2, h3⟩ := h
  have e : ∀ r : ℝ, t * r / t = r := fun r => mul_div_cancel_left₀ _ ht.ne'
  have k1 : t * α₀ < t * α := by gcongr
  have k2 : t * β < t * β₀ := by gcongr
  have k3 : t * α ≤ t * β := by gcongr
  have H := hp (t * α₀) (t * β₀) (by positivity) (by linarith)
  rw [e, e] at H
  have H2 := H.2 (H.1.2 h3) _ _ k1 k3 k2
  rw [e, e] at H2
  exact ⟨⟨_, _, by positivity, k1, k2, H.1.2 h3⟩, H2⟩
end

end CriticalFK.P2205

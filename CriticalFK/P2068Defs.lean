import CriticalFK.P2068Density
import CriticalFK.P2068Clock
import CriticalFK.P1867
import CriticalFK.K13Defs

/-! P2068, part 4: the notions of the plan. Rings are read in the parametrization of the rim of a caller by length (`ringPath`), clocks in the spots of P1996. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2068
open I01 P701 P1621 P1622 P598 P1998 P1995 P1996

/-! Rings. -/

/-- The rim of the caller n, run through by length once from the point a, counterclockwise or (`left`) clockwise. -/
def ringPath (D : K13.Data) (n : ℕ) (a : ℂ) (left : Bool) (t : ℝ) : ST1.Sphere := (K13.quantum D.1 n).embed (S04.boundaryLabel (K13.rim D.1 n) a (P1480.turnTo left t))

/-- The disk at the positive address b (or the blue root) is the caller n of the exploration D; a is a point of its circle. -/
structure RingOf (v : SurfaceInput) (D : K13.Data) (b : S12.Address) (n : ℕ) (a : ℂ) : Prop where
  met : K13.Met D.1 n
  circle : a ∈ S04.boundaryCircle
  node : b = [] ∨ P1823.SignAt v.1 b
  cell : core .marks v b = closure (S11.callerRegion (K13.alone D.1) 0 n)
  inner : (interior (core .marks v b)).Nonempty

/-- The direction in which the ring over b is numbered; the central ring runs counterclockwise (`P1867.partShape`). -/
def leftOf (v : SurfaceInput) (b : S12.Address) : Bool := if b = [] then false else P1867.leftBit v.1 b

/-- The request r cuts a ring between t and t'. -/
def CutsRing (r : MosaicRequest) (t t' : MosaicTime) : Prop := (∃ A ε, r = .chunk A ε t t') ∨ r = .central t t'

section
variable {Ω : Type} [MeasurableSpace Ω]

/-- The ring of the request number i is there: for some seeds the piece is valid from some size on, or it shows a point and its child has inner points (a cutoff ≤ 0 selects a jump without size). -/
def RingShown (x : RawSurfaceData Ω) (ω : Ω) (h : ℕ) (l : List ℕ) (i : ℕ) (r : MosaicRequest) : Prop :=
  (∃ w : Seeds, ∀ᶠ j in atTop, (readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) (w,l) i r).Valid (x.primary.scale j) (mosaicRequests h) (w,l)) ∨
  ∃ w : Seeds, (pieceAt x h (ω,(w,l)) i).Nonempty ∧ (r.isJump = true → (interior (P1995.jumpAt x h (ω,(w,l)) i)).Nonempty)

/-- The pieces of the request number i are the arcs of the rim of the caller n, for ALL seeds w. -/
structure ShowsArcs (x : RawSurfaceData Ω) (ω : Ω) (D : K13.Data) (h : ℕ) (l : List ℕ) (i : ℕ) (r : MosaicRequest) (t t' : MosaicTime) (b : S12.Address) (n : ℕ) (a : ℂ) : Prop where
  ring : RingOf (surfaceInput x ω) D b n a
  root : b = [] ↔ r.isJump = false
  child : r.isJump = true → ∀ w : Seeds, P1995.jumpAt x h (ω,(w,l)) i = core .marks (surfaceInput x ω) b
  whole : r.isJump = false → callerAt x ω [] = core .marks (surfaceInput x ω) b
  arc : ∀ w : Seeds, t.Interior (w,l) → t'.Interior (w,l) → mosaicTime (w,l) t < min (mosaicTime (w,l) t') 1 →
    pieceAt x h (ω,(w,l)) i = ringPath D n a (leftOf (surfaceInput x ω) b) '' Icc (mosaicTime (w,l) t) (min (mosaicTime (w,l) t') 1)
  none : ∀ w : Seeds, t.Interior (w,l) → t'.Interior (w,l) → ¬ mosaicTime (w,l) t < min (mosaicTime (w,l) t') 1 → pieceAt x h (ω,(w,l)) i = ∅

/-- **Clocks, read from the pieces, for ALL marks m** (also exceptional ones): a sweep which shows the span of a spot is cut at the two times of the spot, a terminal which shows the rest of a spot is cut at its time. -/
structure ClockRead (x : RawSurfaceData Ω) (ω : Ω) : Prop where
  sweep : ∀ (h : ℕ) (m : MosaicMarks) (i : ℕ) (A : S12.Address) (t t' : MosaicTime) (l : Spot), (mosaicRequests h)[i]? = some (.sweep A t t') → t.Interior m → t'.Interior m →
    IsSpan (surfaceInput x ω) l → pieceAt x h (ω,m) i = span (surfaceInput x ω) l.1 l.2.1 l.2.2 → ∀ (lo hi : ℚ) (k : ℕ),
      (t = .mark lo hi k → mosaicTime m t = l.2.1) ∧ (t' = .mark lo hi k → mosaicTime m t' = l.2.2)
  terminal : ∀ (h : ℕ) (m : MosaicMarks) (i : ℕ) (A : S12.Address) (t : MosaicTime) (l : Spot), (mosaicRequests h)[i]? = some (.terminal A t) → t.Interior m →
    IsRest (surfaceInput x ω) l → pieceAt x h (ω,m) i = rest .marks (surfaceInput x ω) l.1 l.2.1 → ∀ (lo hi : ℚ) (k : ℕ), t = .mark lo hi k → mosaicTime m t = l.2.1
end

/-! Affine functions between marks. -/

/-- From positions to seeds: T = lo + (hi - lo) u, T' = lo' + (hi' - lo') w. -/
def lift (B : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := ⋃ q : ℚ × ℚ × ℚ × ℚ, ⋃ (_ : q.1 < q.2.1 ∧ q.2.2.1 < q.2.2.2),
  (fun c : ℝ × ℝ => (c.1 * ((q.2.1 : ℝ) - q.1) / ((q.2.2.2 : ℝ) - q.2.2.1),(c.1 * (q.1 : ℝ) + c.2 - q.2.2.1) / ((q.2.2.2 : ℝ) - q.2.2.1))) '' B

theorem lift_countable {B : Set (ℝ × ℝ)} (h : B.Countable) : (lift B).Countable := countable_iUnion fun _ => countable_iUnion fun _ => h.image _

theorem lift_slope {B : Set (ℝ × ℝ)} (h : ∀ c ∈ B, c.1 ≠ 0) : ∀ c ∈ lift B, c.1 ≠ 0 := by
  intro c hc
  simp only [lift, mem_iUnion] at hc
  obtain ⟨q,⟨h1,h2⟩,c,hc,rfl⟩ := hc
  have a1 : (q.1 : ℝ) < q.2.1 := by exact_mod_cast h1
  have a2 : (q.2.2.1 : ℝ) < q.2.2.2 := by exact_mod_cast h2
  exact div_ne_zero (mul_ne_zero (h c hc) (sub_pos.2 a1).ne') (sub_pos.2 a2).ne'

theorem mem_lift {B : Set (ℝ × ℝ)} {c : ℝ × ℝ} (hc : c ∈ B) {lo hi lo' hi' : ℚ} (h1 : lo < hi) (h2 : lo' < hi') {u w : ℝ}
    (h : (lo' : ℝ) + ((hi' : ℝ) - lo') * w = c.1 * ((lo : ℝ) + ((hi : ℝ) - lo) * u) + c.2) : ∃ c' ∈ lift B, w = c'.1 * u + c'.2 := by
  refine ⟨_,mem_iUnion.2 ⟨(lo,hi,lo',hi'),mem_iUnion.2 ⟨⟨h1,h2⟩,c,hc,rfl⟩⟩,?_⟩
  have a2 : (hi' : ℝ) - lo' ≠ 0 := (sub_pos.2 (by exact_mod_cast h2 : (lo' : ℝ) < hi')).ne'
  field_simp
  linarith

/-- A mark is not in a given countable set. -/
theorem mark_ae {N : Set ℝ} (hN : N.Countable) (l : List ℕ) {lo hi : ℚ} (h : lo < hi) (k : ℕ) : ∀ᵐ s ∂seedsLaw, mosaicTime (s,l) (.mark lo hi k) ∉ N := by
  have a1 : (hi : ℝ) - lo ≠ 0 := (sub_pos.2 (by exact_mod_cast h : (lo : ℝ) < hi)).ne'
  have hi1 : Function.Injective fun u : ℝ => (lo : ℝ) + ((hi : ℝ) - lo) * u := fun u v h => mul_left_cancel₀ a1 (add_left_cancel h)
  have h0 : ∀ᵐ u ∂seedLaw, (lo : ℝ) + ((hi : ℝ) - lo) * u ∉ N := ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 ((hN.preimage hi1).measure_zero volume))
  have mp : seedsLaw.map (fun s : Seeds => s (4,[],k)) = seedLaw := Measure.infinitePi_map_eval _ _
  rw [← mp] at h0
  exact ae_of_ae_map (measurable_pi_apply _).aemeasurable h0

theorem blockMarks_finite (e : LocalChartType) : (blockMarks e).Finite := by
  have h : ∀ t : MosaicTime, {k | ∃ lo hi, MosaicTime.mark lo hi k = t}.Finite := fun t => by
    refine Set.Subsingleton.finite ?_
    rintro k ⟨lo,hi,h⟩ k' ⟨lo',hi',h'⟩
    have := h.trans h'.symm
    injection this
  refine ((mosaicRequests e.1.key.requests).finite_toSet.biUnion fun r _ => r.times.finite_toSet.biUnion fun t _ => h t).subset ?_
  rintro k ⟨i,-,r,hr,lo,hi,hk⟩
  exact mem_iUnion₂.2 ⟨r,List.mem_of_getElem? hr,mem_iUnion₂.2 ⟨_,hk,lo,hi,rfl⟩⟩

end CriticalFK.P2068

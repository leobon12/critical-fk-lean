import CriticalFK.P1946Birth
import CriticalFK.P1946Track

/-! P1946: **a birth**: the visit which enters the caller of the birth has the invariant `Track`; the caller has the name which `K13.Names` asks for. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Side
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1946
open S07 P1854
open K13 (depth arc)
open S48 (Rim lowest)
open S04 (boundaryLabel boundaryCircle lengthTurn CircleLength)

variable {S : Scene} {τ : Tapes} {D : K13.Data} {A : Adr} {V : K13.Visit} {n : ℕ}

/-- The disk of every address has the length 1. -/
theorem gift_length (hS : Shape S) (hN : NodesAt S τ) (b : Bool) (a : List ℕ) : CircleLength (giftAt S τ (b,a)).disk.1.2.2 1 := by
  induction a using List.reverseRecOn with
  | nil => exact (hS.disk b).2
  | append_singleton a i _ =>
    have h := hN.step (b,a)
    obtain ⟨j, hj, -⟩ := h.sizes i
    have h1 : ((P650.step (smpAt S τ (b,a))).piece (S48.bySize (P650.path (smpAt S τ (b,a))) i)).isSome :=
      h.step.2.2.2.2.2.2.2.2.1 _ (by rw [P650.step_path, hj]; rfl)
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h1
    have h2 := (h.fits _ c hc).2.len
    unfold giftAt; dsimp only
    rw [gift_snoc]; exact h2

theorem scaled_length (hS : Shape S) (hN : NodesAt S τ) (hr : 0 < lenAt S τ A) : ((P1854.diskAt S τ A).2.2 : Measure ℂ) univ = ENNReal.ofReal (lenAt S τ A) := by
  have h := (gift_length hS hN A.1 A.2).2.1
  unfold P1854.diskAt
  rw [P494.scaleDisk_eq (pow_pos hr 2)]
  show (((Real.sqrt (lenAt S τ A ^ 2)).toNNReal • (giftAt S τ A).disk.1.2.2 : FiniteMeasure ℂ) : Measure ℂ) univ = _
  rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply, h, Real.sqrt_sq hr.le, ENNReal.ofReal_one]
  exact mul_one _

/-- Arcs of the rim of a birth between points with given labels. -/
theorem birth_arc (hS : Shape S) (hN : NodesAt S τ) (hr : 0 < lenAt S τ A) (hD : DataFits S τ D) (hb : BornAt S τ A) (h : Named S τ A n) {x' y' : ℂ} {u t : ℝ}
    (hx : x' ∈ boundaryCircle) (hy : y' ∈ boundaryCircle)
    (ex : (K13.quantum D.1 n).embed x' = emb S τ A (boundaryLabel (giftAt S τ A).disk.1.2.2 (giftAt S τ A).disk.2 u))
    (ey : (K13.quantum D.1 n).embed y' = emb S τ A (boundaryLabel (giftAt S τ A).disk.1.2.2 (giftAt S τ A).disk.2 t)) :
    arc (K13.rim D.1 n) x' y' = lenAt S τ A * Int.fract (t - u) := by
  have R := hD.rims A n hb h
  obtain ⟨gd, gr⟩ := born_good hN hb
  obtain ⟨l, hl, H⟩ := R.good
  have lab : ∀ t, boundaryLabel (P1854.diskAt S τ A).2.2 (giftAt S τ A).disk.2 t = boundaryLabel (giftAt S τ A).disk.1.2.2 (giftAt S τ A).disk.2 t :=
    fun t => by unfold P1854.diskAt; exact P495.scaleDisk_length_label (len_ne gd) _ _ t
  rw [← lab] at ex ey
  have m1 := P91.label_mem (P1854.diskAt S τ A).2.2 gr u
  have m2 := P91.label_mem (P1854.diskAt S τ A).2.2 gr t
  rw [← R.arcs _ m1 _ m2 _ hx _ hy ex.symm ey.symm]
  have e1 := P1853.arc_turn (P1854.diskAt S τ A).2.2 (boundaryLabel (P1854.diskAt S τ A).2.2 (giftAt S τ A).disk.2 u)
    (boundaryLabel (P1854.diskAt S τ A).2.2 (giftAt S τ A).disk.2 t)
  have hm : (((P1854.diskAt S τ A).2.2 : Measure ℂ) univ).toReal = lenAt S τ A := by
    rw [scaled_length hS hN hr, ENNReal.toReal_ofReal hr.le]
  rw [P468.coord_change hl H gr m1 m2, P468.coord_label hl H gr, P468.coord_label hl H gr, hm] at e1
  have e2 : Int.fract (Int.fract t - Int.fract u) = Int.fract (t - u) := by
    refine Int.fract_eq_fract.2 ⟨⌊u⌋ - ⌊t⌋, ?_⟩
    have := Int.floor_add_fract t; have := Int.floor_add_fract u
    push_cast; linarith
  rw [e2, eq_div_iff hr.ne'] at e1
  linarith

/-- **The invariant at a birth.** -/
theorem birth_track (hS : Shape S) (hN : NodesAt S τ) (hB : Starts S τ) (hD : DataFits S τ D) (hr : 0 < lenAt S τ A) (hb : BornAt S τ A) (h : Named S τ A n)
    {z : ℂ} (hz : z ∈ boundaryCircle) (ez : (K13.quantum D.1 n).embed z = emb S τ A (giftAt S τ A).disk.2) :
    Track S τ D A ⟨n,0,0,Metric.ball 0 1,true,(giftAt S τ A).plus,upAt S τ A,z⟩ := by
  have w : (giftAt S τ A).rim = Rim.whole A.2 := born_whole hb
  have w' : (giftAt S τ A).rim.birth = A.2 := hb
  have ps : ∀ i, pos S τ A i = (τ A.1).1 A.2 (i+1) := fun i => by unfold pos; rw [w']
  have wh : whole S τ A = lenAt S τ A := by unfold whole; rw [w]; exact mul_one _
  have pl : ∀ i, (giftAt S τ A).place (τ A.1).1 i = pos S τ A i := fun i => by
    rw [ps]; unfold Gift.place; rw [w]; simp [Rim.own, Rim.whole]
  have fo := birth_follows hN hD hb h hr
  have v0 : ∀ i, sidePath (branchPath (K13.branchOf D.1 n i)) .left 0 = lenAt S τ A * pos S τ A i ∧
      sidePath (branchPath (K13.branchOf D.1 n i)) .right 0 = lenAt S τ A * (1 - pos S τ A i) := fun i => by
    have h1 := side (fo i) .left 0
    have h2 := side (fo i) .right 0
    obtain ⟨b1, b2⟩ := hB A i (born_left hN hb i)
    rw [clk_zero] at h1 h2
    rw [h1, h2, b1, b2, pl]
    exact ⟨rfl, rfl⟩
  obtain ⟨s1, s2⟩ := hD.source A n hb h
  refine ⟨hr, by rw [w]; exact one_pos, by rw [w']; exact h, ?_, ⟨fun _ => hb, fun _ => rfl⟩, rfl, rfl, subset_rfl, change_ball hD h.toCell, ?_, fun i _ => fo i,
    fun i k => ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- the first target of a new list
    show 0 = P652.firstIndex _ _
    have h0 : (τ A.1).1 (giftAt S τ A).rim.birth (0+1) ∈ Ioo (giftAt S τ A).rim.lo (giftAt S τ A).rim.hi := born_left hN hb 0
    have hx : ∃ j, (τ A.1).1 (giftAt S τ A).rim.birth (j+1) ∈ Ioo (giftAt S τ A).rim.lo (giftAt S τ A).rim.hi := ⟨0, h0⟩
    unfold P652.firstIndex
    rw [dite_eq_left hx]
    exact ((Nat.find_eq_zero hx).2 h0).symm
  · intro B _ hB B' hB' e
    rw [← hD.areas A n hb h B B' hB hB' e]
    unfold P1854.diskAt
    rw [P494.scaleDisk_eq (pow_pos hr 2)]
    show (((lenAt S τ A ^ 2).toNNReal • (giftAt S τ A).disk.1.2.1 : FiniteMeasure ℂ) : Measure ℂ) B = _
    rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply]; rfl
  · obtain ⟨t1, t2⟩ := hD.target A n i hb h
    obtain ⟨t3, t4⟩ := hD.target A n k hb h
    refine (birth_arc hS hN hr hD hb h t1 t3 t2 t4).trans ?_
    rw [wh, ps, ps]; congr 2; ring
  · intro i k _ _ t ht
    obtain rfl : t = 0 := le_antisymm ht zero_le
    simp only [v0, wh]
    constructor <;> ring
  · intro i _
    have e : (Iic (0 : ℝ≥0)) = {0} := by ext t; simp
    show IsGLB (_ '' Iic (0 : ℝ≥0)) _
    rw [e, image_singleton, (v0 i).1, w, wh]
    simp [Rim.whole]
  · intro i _
    have e : (Iic (0 : ℝ≥0)) = {0} := by ext t; simp
    show IsGLB (_ '' Iic (0 : ℝ≥0)) _
    rw [e, image_singleton, (v0 i).2, w, wh]
    simp [Rim.whole]
  · rw [ite_eq_left hb]
    show lengthTurn (K13.rim D.1 n) z (K13.source D.1 n) = _
    rw [P1853.arc_turn, birth_arc hS hN hr hD hb h (u := 0) hz s1 (by rw [P114.label_zero]; exact ez) s2, sub_zero]
    have hm : ((K13.rim D.1 n) univ).toReal = lenAt S τ A := by
      rw [← (hD.rims A n hb h).mass, scaled_length hS hN hr, ENNReal.toReal_ofReal hr.le]
    rw [hm, mul_div_cancel_left₀ _ hr.ne']
    have := hN.unit A.1 A.2 0
    exact Int.fract_eq_self.2 ⟨this.1.le, this.2⟩

/-- A touching point on the circle of the chart. -/
theorem exists_touch (hN : NodesAt S τ) (hD : DataFits S τ D) (hb : BornAt S τ A) (h : Named S τ A n) :
    ∃ z ∈ boundaryCircle, (K13.quantum D.1 n).embed z = emb S τ A (giftAt S τ A).disk.2 := by
  obtain ⟨z, hz, e⟩ := (hD.rims A n hb h).partner (born_good hN hb).2
  exact ⟨z, hz, e.symm⟩

/-- **The name of a birth.** -/
theorem names_of (hD : DataFits S τ D) (h : Named S τ A n) : K13.Names D.1 (emb S τ A '' Metric.ball 0 1) (giftAt S τ A).plus n := by
  have m := (met_eq hD n).2 h.toCell.bare
  have e : S11.callerRegion (K13.alone D.1) 0 n = emb S τ A '' Metric.ball 0 1 := change_ball hD h.toCell
  refine ⟨⟨m, ?_, e⟩, ?_⟩
  · rw [caller_eq hD]; exact h.kind
  · rintro k hk ⟨a1, a2, a3⟩
    refine h.least k hk ((met_eq hD k).1 a1) (by rw [← caller_eq hD]; exact a2) ?_
    have := P1864.domain_eq (hD.valid k a1) (hD.valid n m) (a3.trans e.symm)
    rw [← caller_eq hD, ← caller_eq hD, this]

end CriticalFK.P1946

import CriticalFK.P2122Arc
import CriticalFK.P2122Tool

/-! P2122: the state behind a moving piece converges, if the scaled numbers of the window converge (`Reads`) and
no label tends to an end of the survivors (`Apart`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2122
open I01 P564 P1192 F14

section
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ) (s : ChartScales)

/-- The filter of the sets which have conditional probability tending to 1 along all keys. -/
def sure : Filter (ℕ × (Ω × MosaicMarks)) where
  sets := {U | Surely p c bound s fun j z => (j,z) ∈ U}
  univ_sets := surely_always fun _ _ => trivial
  sets_of_superset h hs := h.mono fun _ _ hz => hs hz
  inter_sets h h' := h.and h'

theorem sure_iff {A : ℕ → Ω × MosaicMarks → Prop} : (∀ᶠ e in sure p c bound s, A e.1 e.2) ↔ Surely p c bound s A := Iff.rfl

/-- The number f of the sample, divided by P. -/
def scaled (f : (x : PalmSample) → ℝ → MosaicMarks → ℝ) (e : ℕ × (Ω × MosaicMarks)) : ℝ :=
  f (p.finite e.1 e.2.1) (p.scale e.1) e.2.2 / p.scale e.1

/-- Losses and gains of piece t converge in units of P. -/
def Reads (t : ℕ) : Prop := ∃ α β : Side → ℝ, ∀ σ,
  Tendsto (scaled p fun x P m => (lossAt c t σ x P m : ℝ)) (sure p c bound s) (𝓝 (α σ)) ∧
  Tendsto (scaled p fun x P m => (gainAt c t σ x P m : ℝ)) (sure p c bound s) (𝓝 (β σ))

/-- No marked label tends to an end of the survivors. -/
def Apart (t : ℕ) : Prop := ∀ σ, ∃ ε : ℝ, 0 < ε ∧ ¬ Surely p c bound s fun j z =>
  ∃ k b, (b,k+1) ∈ c.key.marks ∧ gapAt c t k σ (p.finite j z.1) (p.scale j) z.2 < ε

/-- The labels in the key converge. -/
def Marks : Prop := ∀ o k, (o,k+1) ∈ c.key.marks → ∃ r : ℝ,
  Tendsto (scaled p fun x _ _ => (birthMarkValue x (o,k+1) : ℝ)) (sure p c bound s) (𝓝 r)

end

section limits
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {bound : ℕ} {s : ChartScales}

/-- First survivor, end of the survivors in the arc, and new length, in units of P. The numbers are the two ends of the arc on
the old rim, its place, slope and size, losses, gains and 1/P. -/
def firstR (y : Fin 10 → ℝ) : ℝ := max (y 2 * y 4) (y 5 + y 9)
def lastR (y : Fin 10 → ℝ) : ℝ := min (y 2 * y 4 + (y 1 - y 0) * y 3 * y 4) (y 4 - y 6)
def lenR (y : Fin 10 → ℝ) : ℝ := y 4 - y 5 - y 6 + y 7 + y 8

theorem firstR_cont : Continuous firstR := by unfold firstR; fun_prop
theorem lastR_cont : Continuous lastR := by unfold lastR; fun_prop
theorem lenR_cont : Continuous lenR := by unfold lenR; fun_prop

/-- The scaled numbers of one window. -/
def numbers (R p n lo st a b u w : ℕ) (P : ℝ) : Fin 10 → ℝ :=
  ![(lo:ℝ)/R, ((lo+n : ℕ):ℝ)/R, (st:ℝ)/p, (R:ℝ)/p, (p:ℝ)/P, (a:ℝ)/P, (b:ℝ)/P, (u:ℝ)/P, (w:ℝ)/P, 1/P]

section num
variable {R q n lo st a b u w : ℕ} {P : ℝ} (hR : 0 < R) (hq : 0 < q) (hP : 0 < P)
include hR hq hP

omit hR in
theorem num_start : numbers R q n lo st a b u w P 2 * numbers R q n lo st a b u w P 4 = (st:ℝ)/P := by
  have : (q:ℝ) ≠ 0 := by positivity
  simp [numbers]; field_simp

theorem num_arc : (numbers R q n lo st a b u w P 1 - numbers R q n lo st a b u w P 0) * numbers R q n lo st a b u w P 3 *
    numbers R q n lo st a b u w P 4 = (n:ℝ)/P := by
  have : (q:ℝ) ≠ 0 := by positivity
  have : (R:ℝ) ≠ 0 := by positivity
  simp [numbers]; field_simp; ring

omit hR in
theorem num_first : firstR (numbers R q n lo st a b u w P) = ((max st (a+1) : ℕ):ℝ)/P := by
  rw [firstR, num_start hq hP, Nat.cast_max, ← max_div_div_right hP.le]
  congr 1
  simp [numbers]; ring

theorem num_last (h : b ≤ q) : lastR (numbers R q n lo st a b u w P) = ((min (st+n) (q-b) : ℕ):ℝ)/P := by
  rw [lastR, num_start hq hP, num_arc hR hq hP, Nat.cast_min, ← min_div_div_right hP.le, Nat.cast_sub h]
  congr 1
  · push_cast; ring
  · simp [numbers]; ring

omit hR hq hP in
theorem num_len {q' : ℕ} (h : q' + a + b = q + u + w) : lenR (numbers R q n lo st a b u w P) = (q':ℝ)/P := by
  have : (q':ℝ) = q - a - b + u + w := by
    have : ((q' + a + b : ℕ):ℝ) = ((q + u + w : ℕ):ℝ) := by rw [h]
    push_cast at this; linarith
  rw [this]; simp [lenR, numbers]; ring
end num

/-- One window with its arc and its numbers. -/
structure Snap (c : FiniteChartCode) (t : ℕ) (g : EntryFrame) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (d : FanCaller (ST1.representative x.2.1.1.1)) (B B' : List ℕ) (T lo n st : ℕ) (y : Fin 10 → ℝ) : Prop where
  win : PieceWindow c t x P m d B B' T
  arc : ArcAt x g.pool d B lo n st
  fresh : d.fresh = g.fresh
  positive : d.positive = g.positive
  scale : 0 < P
  eq : y = numbers d.originalRim.length B.length n lo st (lossAt c t .left x P m) (lossAt c t .right x P m)
    (gainAt c t .left x P m) (gainAt c t .right x P m) P

def limitOf (g : EntryFrame) (α β : Side → ℝ) : Fin 10 → ℝ :=
  ![g.lo,g.hi,g.start,g.slope,g.size,α .left,α .right,β .left,β .right,0]

/-- **All numbers of the window converge together.** -/
theorem snap_limit (hP : Tendsto p.scale atTop atTop)
    (hreal : Surely p c bound s fun j z => c.Realized (p.finite j z.1) (p.scale j) z.2)
    {t : ℕ} (ht : Moves c t) {g : EntryFrame} (hg : PointLimit p c bound s (beforePoint c t) g) {α β : Side → ℝ}
    (hαβ : ∀ σ, Tendsto (scaled p fun x P m => (lossAt c t σ x P m : ℝ)) (sure p c bound s) (𝓝 (α σ)) ∧
      Tendsto (scaled p fun x P m => (gainAt c t σ x P m : ℝ)) (sure p c bound s) (𝓝 (β σ)))
    {U : Set (Fin 10 → ℝ)} (hU : U ∈ 𝓝 (limitOf g α β)) :
    ∀ᶠ e in sure p c bound s, ∃ d B B' T lo n st y,
      Snap c t g (p.finite e.1 e.2.1) (p.scale e.1) e.2.2 d B B' T lo n st y ∧ y ∈ U := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.1 hU
  have hj : Tendsto (fun e : ℕ × (Ω × MosaicMarks) => e.1) (sure p c bound s) atTop := by
    intro V hV
    refine fun κ hκ => tendsto_const_nhds.congr' ?_
    filter_upwards [hV] with j hj
    have : {z : Ω × MosaicMarks | ¬ (j,z) ∈ (fun e : ℕ × (Ω × MosaicMarks) => e.1) ⁻¹' V} = ∅ :=
      eq_empty_of_forall_notMem fun z hz => hz hj
    rw [this, measure_empty]
  have h0 : Tendsto (fun e : ℕ × (Ω × MosaicMarks) => 1 / p.scale e.1) (sure p c bound s) (𝓝 0) := by
    simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hP).comp hj
  have near : ∀ {f : ℕ × (Ω × MosaicMarks) → ℝ} {l}, Tendsto f (sure p c bound s) (𝓝 l) →
      ∀ᶠ e in sure p c bound s, |f e - l| < ε := fun hf => by
    simpa [Real.dist_eq] using hf.eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [(sure_iff p c bound s).2 (hg.2.2 ε hε), (sure_iff p c bound s).2 hreal, near (hαβ .left).1, near (hαβ .right).1,
    near (hαβ .left).2, near (hαβ .right).2, near h0, hj.eventually (hP.eventually_gt_atTop 0)] with e e1 e2 e3 e4 e5 e6 e7 e8
  obtain ⟨d,B,B',T,W⟩ := piece_window e2 ht
  obtain ⟨v,hv,v1,v2,v3,v4,lo,n,st,w1,w2,w3,w4,w5,w6,w7,w8⟩ := e1
  obtain rfl : v = (d,B) := Option.some.inj (hv.symm.trans W.before)
  refine ⟨d,B,B',T,lo,n,st,_,⟨W,⟨v4,w1,w2,w3,w4⟩,v1,v2,e8,rfl⟩,hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq]
  fin_cases i <;> simp only [numbers, limitOf]
  · exact w5
  · exact w6
  · exact w7
  · exact w8
  · exact v3
  · exact e3
  · exact e4
  · exact e5
  · exact e6
  · exact e7

end limits
end CriticalFK.P2122

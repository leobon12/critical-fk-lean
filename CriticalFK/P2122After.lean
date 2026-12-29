import CriticalFK.P2122Limit

/-! P2122: the state behind a moving piece converges (`after_converges`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2122
open I01 P564 P1192 F14

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {bound : ℕ} {s : ChartScales}

def loR (y : Fin 10 → ℝ) : ℝ := y 0 + (firstR y - y 2 * y 4) / (y 3 * y 4)
def hiR (y : Fin 10 → ℝ) : ℝ := y 0 + (lastR y - y 2 * y 4) / (y 3 * y 4)
def stR (y : Fin 10 → ℝ) : ℝ := (firstR y - y 5 + y 7) / lenR y
def slR (y : Fin 10 → ℝ) : ℝ := y 3 * y 4 / lenR y
def edgeR (σ : Side) (y : Fin 10 → ℝ) : ℝ := match σ with | .left => y 5 | .right => y 4 - y 6

theorem edgeR_cont (σ) : Continuous (edgeR σ) := by cases σ <;> · unfold edgeR; fun_prop

theorem loR_cont {l : Fin 10 → ℝ} (h : l 3 * l 4 ≠ 0) : ContinuousAt loR l := by
  have := firstR_cont
  exact (continuous_apply 0).continuousAt.add (ContinuousAt.div (by fun_prop) (by fun_prop) h)
theorem hiR_cont {l : Fin 10 → ℝ} (h : l 3 * l 4 ≠ 0) : ContinuousAt hiR l := by
  have := lastR_cont
  exact (continuous_apply 0).continuousAt.add (ContinuousAt.div (by fun_prop) (by fun_prop) h)
theorem stR_cont {l : Fin 10 → ℝ} (h : lenR l ≠ 0) : ContinuousAt stR l := by
  have := firstR_cont; have := lenR_cont
  exact ContinuousAt.div (by fun_prop) (by fun_prop) h
theorem slR_cont {l : Fin 10 → ℝ} (h : lenR l ≠ 0) : ContinuousAt slR l := by
  have := lenR_cont
  exact ContinuousAt.div (by fun_prop) (by fun_prop) h

section snap
variable {t : ℕ} {g : EntryFrame} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
  {d : FanCaller (ST1.representative x.2.1.1.1)} {B B' : List ℕ} {T lo n st : ℕ} {y : Fin 10 → ℝ}

theorem Snap.pos (h : Snap c t g x P m d B B' T lo n st y) (hy : 0 < y 3) : 0 < d.originalRim.length ∧ 0 < B.length := by
  rw [h.eq] at hy
  have h1 : (0:ℝ) < (d.originalRim.length : ℝ) / B.length := hy
  constructor <;> · rw [Nat.pos_iff_ne_zero]; intro h0; rw [h0] at h1; simp at h1

theorem Snap.edge (h : Snap c t g x P m d B B' T lo n st y) (σ : Side) : edgeAt c t σ x P m / P = edgeR σ y := by
  rw [h.eq]
  cases σ
  · rfl
  · simp only [edgeAt, h.win.length, edgeR, numbers]
    rw [sub_div]; rfl

/-- The target lies between the ends. -/
theorem Snap.target (h : Snap c t g x P m d B B' T lo n st y) (hy : 0 < y 3) : firstR y ≤ (T:ℝ)/P ∧ (T:ℝ)/P ≤ lastR y := by
  obtain ⟨hR,hq⟩ := h.pos hy
  obtain ⟨h1,h2⟩ := h.win.window.before
  obtain ⟨k,v,b,-,-,h3,h4⟩ := h.win.target
  have h5 := (h.arc.elig T v (by omega) h3).1 h4
  rw [h.eq, num_first hq h.scale, num_last hR hq h.scale (by omega)]
  have := h.scale
  constructor <;> gcongr <;> omega

/-- The gap of the target. -/
theorem Snap.target_gap (h : Snap c t g x P m d B B' T lo n st y) (σ : Side) :
    ∃ k b, (b,k+1) ∈ c.key.marks ∧ gapAt c t k σ x P m = |(T:ℝ)/P - edgeR σ y| := by
  obtain ⟨k,v,b,h1,h2,h3,h4⟩ := h.win.target
  refine ⟨k,b,h1,?_⟩
  rw [gap_of_spot (h.win.spot h2 h4 h3), ← h.edge σ, ← sub_div, abs_div, abs_of_pos h.scale]

theorem Snap.label (h : Snap c t g x P m d B B' T lo n st y) (hy : 0 < y 3) (k : ℕ) :
    poolLabel x g.pool k = (birthMarkValue x (g.pool,k+1) : ℝ) / P / (y 3 * y 4) := by
  obtain ⟨hR,hq⟩ := h.pos hy
  obtain ⟨D,hD,-,-,p2⟩ := h.arc.pool
  rw [poolLabel_eq hD, p2, h.eq]
  have := h.scale
  have : (B.length:ℝ) ≠ 0 := by positivity
  have : (d.originalRim.length:ℝ) ≠ 0 := by positivity
  simp [numbers]; field_simp

/-- The gap of a label inside of the arc. -/
theorem Snap.label_gap (h : Snap c t g x P m d B B' T lo n st y) (hy : 0 < y 3) {k : ℕ}
    (h1 : y 0 < poolLabel x g.pool k) (h2 : poolLabel x g.pool k < y 1) (σ : Side) :
    gapAt c t k σ x P m = |y 2 * y 4 + (birthMarkValue x (g.pool,k+1) : ℝ) / P - y 0 * (y 3 * y 4) - edgeR σ y| := by
  obtain ⟨hR,hq⟩ := h.pos hy
  obtain ⟨D,hD,-,-,p2⟩ := h.arc.pool
  have hP := h.scale
  obtain ⟨r,hr⟩ : ∃ r : ℕ, birthMarkValue x (g.pool,k+1) = r := ⟨_,label_value hD k⟩
  have hR' : (0:ℝ) < d.originalRim.length := by exact_mod_cast hR
  rw [poolLabel_eq hD, p2, hr, h.eq] at h1 h2
  have h1' : (lo:ℝ)/d.originalRim.length < ((r:ℤ):ℝ)/d.originalRim.length := h1
  have h2' : ((r:ℤ):ℝ)/d.originalRim.length < ((lo+n : ℕ):ℝ)/d.originalRim.length := h2
  rw [div_lt_div_iff_of_pos_right hR'] at h1' h2'
  have q1 : lo < r := by exact_mod_cast h1'
  have q2 : r < lo + n := by exact_mod_cast h2'
  rw [gap_of_spot (spot_of_label h.win h.arc hr q1 q2), ← h.edge σ, hr]
  have e1 : y 2 * y 4 = (st:ℝ)/P := by rw [h.eq]; exact num_start hq hP
  have e2 : y 0 * (y 3 * y 4) = (lo:ℝ)/P := by
    rw [h.eq]
    have : (B.length:ℝ) ≠ 0 := by positivity
    simp [numbers]; field_simp
  rw [e1, e2, ← abs_of_pos hP, ← abs_div, abs_of_pos hP]
  congr 1
  push_cast [Nat.cast_sub q1.le]
  ring

/-- The new state, if the arc does not vanish. -/
theorem Snap.near (h : Snap c t g x P m d B B' T lo n st y) (hy : 0 < y 3) (hlt : firstR y < lastR y) {g' : EntryFrame} {ε : ℝ}
    (e1 : g'.fresh = g.fresh) (e2 : g'.positive = g.positive) (e3 : g'.pool = g.pool) (k1 : |lenR y - g'.size| < ε)
    (k2 : |loR y - g'.lo| < ε) (k3 : |hiR y - g'.hi| < ε) (k4 : |stR y - g'.start| < ε) (k5 : |slR y - g'.slope| < ε) :
    ∃ v, afterPoint c t x P m = some v ∧ PointNear ε P x v g' := by
  obtain ⟨hR,hq⟩ := h.pos hy
  have hP := h.scale
  have W := h.win.window
  have hT := W.before
  set a := lossAt c t .left x P m with ha
  set b := lossAt c t .right x P m with hb
  set u := gainAt c t .left x P m with hu
  set w := gainAt c t .right x P m with hw
  have f1 : firstR y = ((max st (a+1) : ℕ):ℝ)/P := by rw [h.eq]; exact num_first hq hP
  have f2 : lastR y = ((min (st+n) (B.length-b) : ℕ):ℝ)/P := by rw [h.eq]; exact num_last hR hq hP (by omega)
  have f3 : lenR y = (B'.length:ℝ)/P := by rw [h.eq]; exact num_len W.len
  have f4 : y 2 * y 4 = (st:ℝ)/P := by rw [h.eq]; exact num_start hq hP
  have hq0 : (B.length:ℝ) ≠ 0 := by positivity
  have hR0 : (d.originalRim.length:ℝ) ≠ 0 := by positivity
  have f5 : y 3 * y 4 = (d.originalRim.length:ℝ)/P := by rw [h.eq]; simp [numbers]; field_simp
  have f6 : y 0 = (lo:ℝ)/d.originalRim.length := by rw [h.eq]; rfl
  have f7 : y 5 = (a:ℝ)/P := by rw [h.eq]; rfl
  have f8 : y 7 = (u:ℝ)/P := by rw [h.eq]; rfl
  have hlt' : max st (a+1) < min (st+n) (B.length-b) := by
    rw [f1, f2, div_lt_div_iff_of_pos_right hP] at hlt; exact_mod_cast hlt
  have A := arc_after W h.win.valid h.arc hlt'
  have m1 := le_max_left st (a+1); have m2 := le_max_right st (a+1)
  set L := max st (a+1); set H := min (st+n) (B.length-b)
  have hB' : 0 < B'.length := by have := A.len; omega
  have hB0 : (B'.length:ℝ) ≠ 0 := by positivity
  refine ⟨(d,B'),h.win.after,h.fresh.trans e1.symm,h.positive.trans e2.symm,by rw [← f3]; exact k1,by rw [e3]; exact A.pool,
    _,_,_,A.rim,A.len,A.elig,A.idx,?_,?_,?_,?_⟩
  · rw [show ((lo + (L - st) : ℕ):ℝ) / d.originalRim.length = loR y from ?_]; · exact k2
    rw [loR, f1, f4, f5, f6]; push_cast [Nat.cast_sub m1]; field_simp
  · rw [show ((lo + (L - st) + (H - L) : ℕ):ℝ) / d.originalRim.length = hiR y from ?_]; · exact k3
    rw [hiR, f2, f4, f5, f6]; push_cast [Nat.cast_sub m1, Nat.cast_sub hlt'.le]; field_simp; ring
  · rw [show ((L - a + u : ℕ):ℝ) / B'.length = stR y from ?_]; · exact k4
    rw [stR, f1, f3, f7, f8]; push_cast [Nat.cast_sub (show a ≤ L by omega)]; field_simp
  · rw [show (d.originalRim.length:ℝ) / B'.length = slR y from ?_]; · exact k5
    rw [slR, f3, f5]; field_simp
end snap

end CriticalFK.P2122

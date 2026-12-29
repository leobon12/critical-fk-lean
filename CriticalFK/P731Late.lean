import CriticalFK.P468LoopRoot

/-! Pockets with a far base, and a point of their arc inside the half-plane. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal NNReal Classical
namespace CriticalFK.P731
open P25 S44 P468

theorem far_off_null (q : Side) {N : Set ℝ} (hN : volume N = 0) {x : ℝ} (hx : x ∈ q.ray) :
    ∃ y ∈ q.ray, |x| < |y| ∧ y ∉ N := by
  have key : ∀ a b : ℝ, a < b → ∃ y ∈ Ioo a b, y ∉ N := by
    intro a b hab
    by_contra hn
    push Not at hn
    have h := measure_mono_null (μ := volume) hn hN
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h
    linarith
  cases q with
  | left =>
    have hx' : x < 0 := by simpa [Side.ray, Side.sign] using hx
    obtain ⟨y, hy, hn⟩ := key (x - 1) x (by linarith)
    have hy0 : y < 0 := hy.2.trans hx'
    refine ⟨y, by simpa [Side.ray, Side.sign] using hy0, ?_, hn⟩
    rw [abs_of_neg hx', abs_of_neg hy0]; linarith [hy.2]
  | right =>
    have hx' : 0 < x := by simpa [Side.ray, Side.sign] using hx
    obtain ⟨y, hy, hn⟩ := key x (x + 1) (by linarith)
    have hy0 : 0 < y := hx'.trans hy.1
    refine ⟨y, by simpa [Side.ray, Side.sign] using hy0, ?_, hn⟩
    rw [abs_of_pos hx', abs_of_pos hy0]; exact hy.1

theorem sign_abs (q : Side) {x : ℝ} (hx : x ∈ q.ray) : x = q.sign * |x| := by
  cases q with
  | left =>
    have hx' : x < 0 := by simpa [Side.ray, Side.sign] using hx
    simp [Side.sign, abs_of_neg hx']
  | right =>
    have hx' : 0 < x := by simpa [Side.ray, Side.sign] using hx
    simp [Side.sign, abs_of_pos hx']

/-- A chord which returns to the ray `q` has pockets on `q` with an arbitrarily far base. -/
theorem far_pocket {w : Side → ℝ} {c : Curve} (hG : S12G.ChordGeom 4 w c) {q : Side}
    (hw : w q < avoid 4) (R : ℝ) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = q ∧ ∃ X, R < X ∧ 0 < X ∧
      c.run p.first = realPt (q.sign * X) := by
  obtain ⟨-, hm, -, hfar⟩ := hG.many q hw
  obtain ⟨x, hx, hR, hxt⟩ := hfar R
  obtain ⟨y, hy, hxy, hyt⟩ := far_off_null q hG.null hx
  have hmem : realPt y ∈ ⋃ p : Pocket, ⋃ _ : p.ofChord c ∧ p.side = q, p.base := by
    rw [hG.cover q]
    exact ⟨mem_image_of_mem _ hy, hyt⟩
  simp only [mem_iUnion] at hmem
  obtain ⟨p, ⟨hp, rfl⟩, hyb⟩ := hmem
  obtain ⟨h0, h1, -⟩ := hm p hp rfl
  obtain ⟨X, Y, hX, -, hf, -, hb, -⟩ := pocket_finite_base ⟨hG.simple, hG.chord⟩ hp h0 h1
  refine ⟨p, hp, rfl, X, ?_, hX, hf⟩
  rw [hb] at hyb
  obtain ⟨r, hr, hry⟩ := hyb
  have hry' : p.side.sign * r = y := by
    have h := OnePoint.coe_injective hry
    exact_mod_cast h
  have hr' : r = |y| := by
    rw [← hry', abs_mul, abs_of_pos (hX.trans hr.1)]
    cases p.side <;> simp [Side.sign]
  by_contra hlt
  have hxb : realPt x ∈ p.base := by
    rw [hb]
    exact ⟨|x|, ⟨(not_lt.1 hlt).trans_lt hR, (hr' ▸ hxy).trans hr.2⟩,
      congrArg realPt (sign_abs p.side hx).symm⟩
  exact disjoint_left.1 hp.2.2.2.2.2.2.1 hxb hxt

/-- The open arc of a pocket on `s.opp` is inside, if the chord misses `s`. -/
theorem arc_inside {w : Side → ℝ} {c : Curve} (hG : S12G.ChordGeom 4 w c) {s : Side}
    (hw : avoid 4 ≤ w s) {p : Pocket} (hp : p.ofChord c) (hs : p.side = s.opp) {t : ℝ}
    (ht : t ∈ Ioo p.first p.last) : c.run t ∈ half := by
  have ht0 : t ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans ht.1.le, ht.2.le.trans hp.2.2.1⟩
  have hc : c.run t ∈ c.trace := ⟨t, ht0, rfl⟩
  have hno : c.run t ∉ closure s.opp.physicalRay := fun h =>
    disjoint_left.1 (N5_3.gap_side ⟨hG.simple, hG.chord⟩ hp hs) ht ⟨ht0, h⟩
  rcases cl_cases s (hG.chord.2.2 hc) with h | h | h | ⟨x, hx, h⟩ | ⟨x, hx, h⟩
  · exact h
  · exact (hno (h ▸ ChartChoice.pole_mem_closure_ray _)).elim
  · exact (hno (h ▸ ChartChoice.zero_mem_closure_ray _)).elim
  · exact (disjoint_left.1 (hG.one s hw).1 hc ⟨x, hx, h.symm⟩).elim
  · exact (hno (subset_closure ⟨x, hx, h.symm⟩)).elim

end CriticalFK.P731
#print axioms CriticalFK.P731.far_pocket

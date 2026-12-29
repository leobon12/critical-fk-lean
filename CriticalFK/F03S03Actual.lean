import CriticalFK.P77Hilbert

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

/-- The elliptic equations themselves exclude the totalized fallback cut. -/
lemma S03_resolvent_of_elliptic (h : S03.E3_5) : S03.U3_resolvent := by
  intro x hx hxX
  by_cases hC : ∃ C, S03.IsResolvent x C
  · exact P76.spectralCut_isResolvent_of_exists hC
  · obtain ⟨ha, hb⟩ := P77.fallback hC
    have hn : S03.c x ≠ 0 := (P77.c_pos hx).ne'
    have hs : S03.sigma x = 1 := by simp [S03.sigma, ha, hb, hn]
    have := (h.1 x hx hxX).2.1
    rw [hs] at this
    exact (lt_irrefl _ this).elim

lemma S03_actual_of_elliptic (h : S03.E3_5) {x : ℝ} (hx : 0 < x) (hxX : x < S03.X) :
    P77.Actual x := P77.actual (S03_resolvent_of_elliptic h) hx hxX

lemma S03_c_reciprocal {q : ℝ} (hq : 0 < q) : S03.c (1 / (2 * q)) = q := by
  unfold S03.c
  field_simp

lemma S03_reciprocal_mem {q : ℝ} (hq : cStar < q) :
    1 / (2 * q) ∈ Ioo 0 S03.X := by
  have hp : 0 < q := P77.cStar_pos.trans hq
  refine ⟨by positivity, ?_⟩
  have hc := P77.c_X
  change 1 / (2 * S03.X) = cStar at hc
  apply (div_lt_iff₀ (mul_pos two_pos hp)).mpr
  have hm := (div_lt_iff₀ (mul_pos two_pos P77.X_pos)).mp (hc.trans_lt hq)
  nlinarith

lemma S03_actual_reciprocal (h : S03.E3_5) {q : ℝ} (hq : cStar < q) :
    0 < S03.A (1 / (2 * q)) ∧ S03.A (1 / (2 * q)) < S03.betaSq (1 / (2 * q)) ∧
    moment (S03.A (1 / (2 * q))) (S03.betaSq (1 / (2 * q))) 1 = q ∧
    q ^ 2 - S03.A (1 / (2 * q)) * S03.betaSq (1 / (2 * q)) *
      moment (S03.A (1 / (2 * q))) (S03.betaSq (1 / (2 * q))) (-1) ^ 2 = 8 := by
  have hx := S03_reciprocal_mem hq
  have ha := S03_actual_of_elliptic h hx.1 hx.2
  have hc := S03_c_reciprocal (P77.cStar_pos.trans hq)
  exact ⟨ha.A_pos, ha.lt, by simpa only [hc] using ha.mean, by simpa only [hc] using ha.norm⟩

lemma S03_density_eq (h : S03.E3_5) {x t : ℝ} (hx : 0 < x) (hxX : x < S03.X)
    (ht : t ∈ Icc (S03.A x) (S03.betaSq x)) :
    S03.r x t = inversionDensity (S03.A x) (S03.betaSq x) t := by
  have hD := (P76.isResolvent_hilbert (S03_resolvent_of_elliptic h x hx hxX)).1
  exact (P77.E3_4_of _ _ _ _ hD).2 t ht

/-- The inversion assertion is unconditional; only the earlier endpoint node is needed. -/
theorem L3_3_of (h : S03.U3_endpoint) : S03.L3_3 := ⟨P77.E3_4_of, h⟩

end CriticalFK.F03

import CriticalFK.S41DefsWeld
import MoT.S13VG

/-! P438, part D: the length on the two real rays of a good cut: no atoms, full support. Read from the pieces: off the contacts every point of a
ray is on the outer bank of a piece. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13V
open IGBlueprint.Lib.N5_3Fin (Good shore)
open IGBlueprint.Lib.N3_2 (heightOf)
open CriticalFK.S41 (bank lenM)
open scoped ENNReal Classical

namespace CriticalFK.P438

variable {c : Curve} {s : Side} {p : Piece}

theorem lenM_zero (γ : ℝ) (h : HField) : lenM γ h {0} = 0 := by
  unfold lenM S04.halfLength S04.boundaryInitial
  rw [Measure.smul_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  split_ifs with hγ
  · unfold S04.boundaryCritical
    split_ifs with H
    · have h1 := H.choose_spec.1; rwa [compl_compl] at h1
    · rfl
  · unfold S04.boundaryBelow
    rw [Measure.smul_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    unfold Anc.edgeLen
    split_ifs with H
    · have h1 := H.choose_spec.1; rwa [compl_compl] at h1
    · rfl

theorem runs_out (hp : PieceOn c s p) : RunsAlong p.F s (rayCurve s) (p.a s) (p.b s) (p.u s) := by
  have := (hp.2 s).2; rwa [wall_out] at this

/-- Every time at which the ray is not on the chord is in the interval of a piece (`S12E1.ray_cover`, for a good chord). -/
theorem ray_cover (hc : Good c) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (h : (rayCurve s).run v ∉ c.trace) :
    ∃ p, PieceOn c s p ∧ v ∈ Ioo (p.a s) (p.b s) := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact h (by rw [ray_zero, ← show c.run 0 = pt 0 from hc.2.1]; exact Lib.N9_8.run_mem_trace c 0)
  have hv1 : v ≠ 1 := by
    rintro rfl
    exact h (by rw [ray_one, ← show c.run 1 = pole from hc.2.2.1]; exact Lib.N9_8.run_mem_trace c 1)
  obtain ⟨a, ha, e⟩ : (rayCurve s).run v ∈ s.physicalRay :=
    ray_open s ▸ mem_image_of_mem _ ⟨lt_of_le_of_ne hv.1 hv0.symm, lt_of_le_of_ne hv.2 hv1⟩
  have hG : Lib.N4_5I.Good c := ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
    Lib.N6_6Rec.rec_of_simple hc.1 hc.2.1 hc.2.2.1 hc.2.2.2⟩
  obtain ⟨q, hq, rfl, hb⟩ := S12G.exists_base hG ha (e ▸ h)
  obtain ⟨p, hp, -, h1, h2⟩ := S13C1.pocket_piece_times hc hq
  refine ⟨p, hp, ?_⟩
  have hp' : PieceOf (⟨0, c, 0, 0⟩ : Weld) q.side p := hp
  have h3 := mem_image_of_mem heightOf hb
  rw [Lib.N5_3Fin.height_base hc hq rfl, ← h1, ← h2, (piece_marks hp').1, (piece_marks hp').2, e] at h3
  obtain ⟨o0, o1, o2⟩ := times hp q.side
  exact ⟨((ray_height _).lt_iff_lt ⟨o0, o1.le.trans o2⟩ hv).1 h3.1,
    ((ray_height _).lt_iff_lt hv ⟨o0.trans o1.le, o2⟩).1 h3.2⟩

/-- A real point off the chord is an outer bank point of a piece. -/
theorem real_cover (hc : Good c) {x : ℝ} (hx : 0 < s.sign * x) (h : x ∉ c.realTrace) :
    ∃ p, PieceOn c s p ∧ ∃ y, 0 < y ∧ p.F (realPt (s.sign * y)) = realPt x := by
  obtain ⟨v, hv, e⟩ : realPt x ∈ (rayCurve s).run '' Ioo 0 1 := by rw [ray_open]; exact ⟨x, hx, rfl⟩
  obtain ⟨p, hp, hvp⟩ := ray_cover (s := s) hc (Ioo_subset_Icc_self hv) (by rw [e]; exact h)
  rw [← (runs_out hp).2.2.2.2.2.1] at hvp
  obtain ⟨y, hy, rfl⟩ := hvp
  exact ⟨p, hp, y, hy, ((runs_out hp).2.2.2.2.2.2 y hy).trans e⟩

/-- What is used of the outer banks of the pieces. -/
def OuterOK (γ : ℝ) (h : HField) (c : Curve) : Prop := ∀ s p, PieceOn c s p →
  diffuseSupport (Ioi 0) (bank γ (chg γ hWin (localCoord p.F) h) s) ∧
  ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B → bank γ (chg γ hWin (localCoord p.F) h) s B = lenM γ h (outerImage p.F s B)

theorem side_of {x : ℝ} (hx : x ≠ 0) : ∃ s : Side, 0 < s.sign * x := by
  rcases hx.lt_or_gt with h | h
  · exact ⟨.left, by simpa [Side.sign] using h⟩
  · exact ⟨.right, by simpa [Side.sign] using h⟩

/-- **The length on the rays has no atoms and full support.** -/
theorem ray_diffuse {γ : ℝ} {h : HField} (hc : Good c) (h0 : volume c.realTrace = 0) (hO : OuterOK γ h c) (hn : lenM γ h c.realTrace = 0) :
    diffuseSupport {0}ᶜ (lenM γ h) := by
  constructor
  · intro x
    by_cases hx : x = 0
    · subst hx; exact lenM_zero γ h
    by_cases hxc : x ∈ c.realTrace
    · exact measure_mono_null (singleton_subset_iff.2 hxc) hn
    obtain ⟨s, hs⟩ := side_of hx
    obtain ⟨p, hp, y, hy, e⟩ := real_cover hc hs hxc
    have h1 := (hO s p hp).2 {y} (singleton_subset_iff.2 hy) (measurableSet_singleton y)
    rw [(hO s p hp).1.1 y] at h1
    exact measure_mono_null (t := outerImage p.F s {y}) (singleton_subset_iff.2 ⟨y, rfl, e⟩) h1.symm
  · intro B hB hBo hBn
    obtain ⟨x, hx, hxc⟩ : ∃ x ∈ B, x ∉ c.realTrace := by
      by_contra! H
      exact (hBo.measure_pos volume hBn).ne' (measure_mono_null H h0)
    obtain ⟨s, hs⟩ := side_of (hB hx)
    obtain ⟨p, hp, y, hy, e⟩ := real_cover hc hs hxc
    have hr := runs_out hp
    set W : Set Sph := pt '' (Complex.re ⁻¹' B)
    have hW : IsOpen W := OnePoint.isOpenEmbedding_coe.isOpenMap _ (hBo.preimage Complex.continuous_re)
    set O : Set ℝ := Ioi 0 ∩ p.u s ⁻¹' ((rayCurve s).run ⁻¹' W)
    have hO1 : IsOpen O := hr.2.2.2.1.isOpen_inter_preimage isOpen_Ioi (hW.preimage (Lib.N17_2Window.continuous_run _))
    have hO2 : y ∈ O := ⟨hy, by
      show (rayCurve s).run (p.u s y) ∈ W
      rw [← hr.2.2.2.2.2.2 y hy, e]; exact ⟨(x : ℂ), by simpa using hx, rfl⟩⟩
    have h1 := (hO s p hp).1.2 O inter_subset_left hO1 ⟨y, hO2⟩
    rw [(hO s p hp).2 O inter_subset_left hO1.measurableSet] at h1
    refine h1.trans_le (measure_mono ?_)
    rintro v ⟨z, hz, ez⟩
    have h2 : (rayCurve s).run (p.u s z) ∈ W := hz.2
    rw [← hr.2.2.2.2.2.2 z hz.1, ez] at h2
    obtain ⟨w, hw, ew⟩ := h2
    have : w = (v : ℂ) := OnePoint.coe_injective ew
    subst this
    simpa using hw

end CriticalFK.P438

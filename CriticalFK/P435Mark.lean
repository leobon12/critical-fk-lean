import CriticalFK.P435Piece
import CriticalFK.P435Area
import MoT.S13R3J

/-! P435, second cut, part 8: the values of the readings at one point of the surface: `pv` at a point of the outer ray (the piece which contains it, in
the chart where the point is at distance 1), `av` at a point of the half-plane (only the first piece counts). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open CriticalFK.P291 (CG rf rf_apply sgn sgn_ne)
open MoT.S15B2 (On on_order on_apart)
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

variable {c : Curve} {s : Side} {p q : Piece} {V : HField} {Θ : HField → ℝ≥0∞} {G : ℝ → ℝ}

/-- The piece in the dilated chart. -/
abbrev pd (a : ℝ) (p : Piece) : Piece := S12E1.dil a p

theorem on_pd {a : ℝ} (ha : 0 < a) (hp : On c s p) : On c s (pd a p) := S12E1.piece_dil (x := ⟨0, c, 0, 0⟩) ha hp

theorem pd_field {a : ℝ} (ha : 0 < a) (hp : On c s p) (h : HField) :
    chg 2 hWin (localCoord (pd a p).F) h = dl a (chg 2 hWin (localCoord p.F) h) := S12E1.field_dil (x := ⟨0, c, 0, 0⟩) ha hp h

theorem pd_real (a x : ℝ) : (pd a p).F (realPt x) = p.F (realPt (a * x)) := congrArg p.F (S12E1.dil_real a x)
theorem pd_pt (a : ℝ) (z : ℂ) : (pd a p).F (pt z) = p.F (pt (a * z)) := rfl

/-- Two charts of one piece. -/
theorem two_charts (hc : Good c) (hp : On c s p) (hq : On c s q) (hU : p.U = q.U) : ∃ a : ℝ, 0 < a ∧ (∀ z ∈ H, p.F (pt z) = q.F (pt (a * z))) ∧
    (∀ t : ℝ, p.F (realPt t) = q.F (realPt (a * t))) ∧ p.a = q.a ∧ p.b = q.b ∧
    ∀ h : HField, chg 2 hWin (localCoord p.F) h = dl a (chg 2 hWin (localCoord q.F) h) := by
  obtain ⟨a, ha, h1, h2, -, h3, h4⟩ := S13C0.determined (S13R3.wl_good ⟨hc.1, hc.2⟩ s) hp hq hU S13C1.pole_notMem_half
  refine ⟨a, ha, h1, h2, h3, h4, fun h => ?_⟩
  rw [← pd_field ha hq h]
  refine S13C0.chg_congr h fun z hz => ?_
  show value (p.F (pt z)) = value (q.F (pt (a * z)))
  rw [h1 z hz]

/-- A common inner point: the same piece. -/
theorem same_dom (hp : On c s p) (hq : On c s q) {x : Sph} (hx : x ∈ p.U) (hx' : x ∈ q.U) : p.U = q.U := by
  by_contra h
  exact disjoint_left.1 (S13P1.dom_disjoint hp hq h) hx hx'

/-- The same field in both charts if the charts are normalized at the same outer point. -/
theorem norm_ray (hc : Good c) (hp : On c s p) (hq : On c s q) {x : ℝ} (h1 : p.F (realPt (s.sign * 1)) = realPt (s.sign * x))
    (h2 : q.F (realPt (s.sign * 1)) = realPt (s.sign * x)) (h : HField) :
    chg 2 hWin (localCoord p.F) h = chg 2 hWin (localCoord q.F) h := by
  have hU : p.U = q.U := by
    by_contra hne
    exact disjoint_left.1 (S13P1.outer_disjoint hc hp hq hne) (show s.sign * x ∈ outerImage p.F s (Ioi 0) from ⟨1, show (0 : ℝ) < 1 from one_pos, h1⟩) ⟨1, show (0 : ℝ) < 1 from one_pos, h2⟩
  obtain ⟨a, ha, -, h3, -, -, h4⟩ := two_charts hc hp hq hU
  obtain ⟨G, hG⟩ := exists_og hq
  have h5 := h3 (s.sign * 1)
  rw [h1, show a * (s.sign * 1) = s.sign * a by ring, hG.eq a ha, ← h2, hG.eq 1 one_pos] at h5
  have h6 : a = 1 := (hG.mono.injOn (show (0 : ℝ) < 1 from one_pos) ha (mul_left_cancel₀ (sgn_ne s) (S13O.realPt_inj h5))).symm
  rw [h4, h6, dl_one]

theorem norm_dom (hc : Good c) (hp : On c s p) (hq : On c s q) {z : ℂ} (h1 : ∃ w ∈ H, ‖w‖ = 1 ∧ p.F (pt w) = pt z)
    (h2 : ∃ w ∈ H, ‖w‖ = 1 ∧ q.F (pt w) = pt z) (h : HField) : chg 2 hWin (localCoord p.F) h = chg 2 hWin (localCoord q.F) h := by
  obtain ⟨w, hw, nw, e⟩ := h1
  obtain ⟨w', hw', nw', e'⟩ := h2
  have bij : ∀ {p : Piece}, On c s p → BijOn p.F half p.U := fun hp => (hp.2 .left).1.1.1.2.2.1
  have hm : ∀ {z : ℂ}, z ∈ H → pt z ∈ half := fun hz => S13C0.pt_mem.2 hz
  have hU : p.U = q.U := same_dom hp hq (e ▸ (bij hp).mapsTo (hm hw)) (e' ▸ (bij hq).mapsTo (hm hw'))
  obtain ⟨a, ha, h3, -, -, -, h4⟩ := two_charts hc hp hq hU
  have h5 := h3 w hw
  rw [e, ← e'] at h5
  have h6 : (w' : ℂ) = a * w := OnePoint.coe_injective ((bij hq).injOn (hm hw') (hm ((conf_mul_half ha).maps hw)) h5)
  have h7 : a = 1 := by
    have := congrArg (‖·‖) h6
    simp only [norm_mul, nw, nw', Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, mul_one] at this
    exact this.symm
  rw [h4, h7, dl_one]

/-- The piece with the outer point at distance `x`, normalized there. -/
def Pm (c : Curve) (s : Side) (x : ℝ) (p : Piece) : Prop := On c s p ∧ p.F (realPt (s.sign * 1)) = realPt (s.sign * x)

/-- **The value at an outer point.** -/
def pv (s : Side) (c : Curve) (V : HField) (Θ : HField → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  if h : ∃ p, Pm c s x p then Θ (chg 2 hWin (localCoord h.choose.F) V) else 0

theorem pv_eq (hc : Good c) {x : ℝ} (h : Pm c s x p) : pv s c V Θ x = Θ (chg 2 hWin (localCoord p.F) V) := by
  have h' : ∃ p, Pm c s x p := ⟨p, h⟩
  unfold pv
  rw [dite_eq_left h', norm_ray hc h'.choose_spec.1 h.1 h'.choose_spec.2 h.2]

theorem Og.pm (hG : Og s p G) (hp : On c s p) {y : ℝ} (hy : 0 < y) : Pm c s (G y) (pd y p) :=
  ⟨on_pd hy hp, by rw [pd_real, show y * (s.sign * 1) = s.sign * y by ring, hG.eq y hy]⟩

theorem Og.pv (hc : Good c) (hG : Og s p G) (hp : On c s p) {y : ℝ} (hy : 0 < y) :
    pv s c V Θ (G y) = Θ (dl y (chg 2 hWin (localCoord p.F) V)) := by
  rw [pv_eq hc (hG.pm hp hy), pd_field hy hp]

/-- No piece on this side is earlier. -/
def Fs (c : Curve) (s : Side) (p : Piece) : Prop := ∀ q, On c s q → ¬ q.a s.opp < p.a s.opp

/-- The first piece, if it contains `z`, normalized there. -/
def Am (c : Curve) (s : Side) (z : ℂ) (p : Piece) : Prop := On c s p ∧ Fs c s p ∧ ∃ w ∈ H, ‖w‖ = 1 ∧ p.F (pt w) = pt z

/-- **The value at a point of the half-plane.** -/
def av (s : Side) (c : Curve) (V : HField) (Θ : HField → ℝ≥0∞) (z : ℂ) : ℝ≥0∞ :=
  if h : ∃ p, Am c s z p then Θ (chg 2 hWin (localCoord h.choose.F) V) else 0

theorem av_eq (hc : Good c) {z : ℂ} (h : Am c s z p) : av s c V Θ z = Θ (chg 2 hWin (localCoord p.F) V) := by
  have h' : ∃ p, Am c s z p := ⟨p, h⟩
  unfold av
  rw [dite_eq_left h', norm_dom hc h'.choose_spec.1 h.1 h'.choose_spec.2.2 h.2.2]

theorem am_of (hp : On c s p) (hf : Fs c s p) {w : ℂ} (hw : w ∈ H) : Am c s (localCoord p.F w) (pd ‖w‖ p) := by
  have h0 := norm_pos_of hw
  refine ⟨on_pd h0 hp, hf, ((‖w‖⁻¹ : ℝ) : ℂ) * w, (conf_mul_half (inv_pos.2 h0)).maps hw, ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h0), inv_mul_cancel₀ h0.ne']
  · rw [pd_pt, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h0.ne', Complex.ofReal_one, one_mul]
    exact (S13O.piece_fin (c := fun _ => c) hp).2 w hw

theorem av_of (hc : Good c) (hp : On c s p) (hf : Fs c s p) {w : ℂ} (hw : w ∈ H) :
    av s c V Θ (localCoord p.F w) = Θ (dl ‖w‖ (chg 2 hWin (localCoord p.F) V)) := by
  rw [av_eq hc (am_of hp hf hw), pd_field (norm_pos_of hw) hp]

/-- Outside the first piece the value is 0. -/
theorem av_zero {z : ℂ} (h : ∀ p, On c s p → Fs c s p → pt z ∉ p.U) : av s c V Θ z = 0 := by
  unfold av
  rw [dite_eq_right]
  rintro ⟨p, hp, hf, w, hw, -, e⟩
  exact h p hp hf (e ▸ (hp.2 .left).1.1.1.2.2.1.mapsTo (S13C0.pt_mem.2 hw))

end CriticalFK.P435

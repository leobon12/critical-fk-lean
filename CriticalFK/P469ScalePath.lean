import CriticalFK.P469ScaleTree
import CriticalFK.P469Decoder
import CriticalFK.P230Run

/-! Scaling the path decoded by a pair of nested length trees. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S07

def scaleCorner (a : ℝ≥0) (ha : 0 < a) (v : CornerPath) : CornerPath :=
  ((a : ℝ≥0∞) * v.1,
    ⟨fun t => (a : ℝ) • v.2.val (a⁻¹ * t),
      P230.cadlag_mul v.2.property (inv_pos.2 ha) a⟩)

theorem scaleCorner_rescaled (a : ℝ≥0) (ha : 0 < a) (v : CornerPath) :
    P230.Rescaled a v (scaleCorner a ha v) := by
  refine ⟨rfl, fun t => ?_⟩
  change (a : ℝ) • v.2.val (a⁻¹ * (a * t)) = _
  rw [inv_mul_cancel_left₀ ha.ne']

theorem measurable_scaleCorner (a : ℝ≥0) (ha : 0 < a) :
    Measurable (scaleCorner a ha) := by
  apply Measurable.prodMk (measurable_const.mul measurable_fst)
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  change Measurable (fun v : CornerPath => (a : ℝ) • v.2.val (a⁻¹ * t))
  have he : Measurable (fun v : CornerPath => v.2.val (a⁻¹ * t)) :=
    (measurable_pi_apply (a⁻¹ * t)).comp (measurable_subtype_coe.comp measurable_snd)
  exact (measurable_const : Measurable (fun _ : CornerPath => (a : ℝ))).smul he

theorem rescaled_trunkPath {a : ℝ≥0} (_ha : 0 < a) {v w : CornerPath}
    (h : P230.Rescaled a v w) (s : Side) (t : ℝ) :
    S42.trunkPath w s (a * t) = a * S42.trunkPath v s t := by
  have he : (2 / Real.pi * ((a : ℝ) * t)).toNNReal =
      a * (2 / Real.pi * t).toNNReal := by
    rw [show 2 / Real.pi * ((a : ℝ) * t) = a * (2 / Real.pi * t) by ring,
      Real.toNNReal_mul a.coe_nonneg, Real.toNNReal_coe]
  simpa only [S42.trunkPath, he] using h.side s (2 / Real.pi * t).toNNReal

theorem rescaled_trunkLeft {a : ℝ≥0} (ha : 0 < a) {v w : CornerPath}
    (h : P230.Rescaled a v w) (s : Side) (t : ℝ) :
    Function.leftLim (S42.trunkPath w s) (a * t) =
      a * Function.leftLim (S42.trunkPath v s) t := by
  rw [trunkPath_leftLim, trunkPath_leftLim]
  have he : (2 / Real.pi * ((a : ℝ) * t)).toNNReal =
      a * (2 / Real.pi * t).toNNReal := by
    rw [show 2 / Real.pi * ((a : ℝ) * t) = a * (2 / Real.pi * t) by ring,
      Real.toNNReal_mul a.coe_nonneg, Real.toNNReal_coe]
  rw [he]
  exact h.left ha s _

theorem FitsNests.rescaled {N : Side → S42.Nest} {v w : CornerPath}
    (hN : FitsNests N v) {a : ℝ≥0} (ha : 0 < a)
    (h : P230.Rescaled a v w) :
    FitsNests (fun s => scaleNest a (N s)) w := by
  obtain ⟨b, T, h0, hF, hS, hT, htime, hz⟩ := hN
  have ha' : (0 : ℝ) < a := ha
  refine ⟨fun s => a * b s, a * T, ?_,
    fun s => fills_scaleNest ha' (hF s),
    fun s => shrinks_scaleNest ha' (hS s),
    fun s => traces_scaleNest ha' (hT s)
      (rescaled_trunkPath ha h s) (rescaled_trunkLeft ha h s), ?_, ?_⟩
  · intro s
    simp only [scaleNest, h0 s, Option.map_some, mul_zero]
  · rw [h.1, htime, show 2 / Real.pi * ((a : ℝ) * T) =
      a * (2 / Real.pi * T) by ring, ENNReal.ofReal_mul a.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
  · intro t ht
    have he : a * (a⁻¹ * t) = t := mul_inv_cancel_left₀ ha.ne' t
    have ht' : v.1 ≤ ((a⁻¹ * t : ℝ≥0) : ℝ≥0∞) := by
      apply le_of_not_gt
      intro hh
      have hlt := (h.lt_life ha (a⁻¹ * t)).2 hh
      rw [he] at hlt
      exact (not_lt_of_ge ht) hlt
    have hv := h.2 (a⁻¹ * t)
    rw [he, hz _ ht', smul_zero] at hv
    exact hv

theorem FitsNests.scale {N : Side → S42.Nest} {v : CornerPath}
    (hN : FitsNests N v) (a : ℝ≥0) (ha : 0 < a) :
    FitsNests (fun s => scaleNest a (N s)) (scaleCorner a ha v) :=
  hN.rescaled ha (scaleCorner_rescaled a ha v)

theorem decodeNests_scale {N : Side → S42.Nest} {v : CornerPath}
    (hN : FitsNests N v) (a : ℝ≥0) (ha : 0 < a) :
    decodeNests (fun s => scaleNest a (N s)) = scaleCorner a ha (decodeNests N) := by
  rw [decodeNests_eq hN]
  exact decodeNests_eq (hN.scale a ha)

end CriticalFK.P469

#print axioms CriticalFK.P469.decodeNests_scale

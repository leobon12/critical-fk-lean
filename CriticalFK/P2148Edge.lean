import CriticalFK.P2148Path
import CriticalFK.P2081Circle
import CriticalFK.P223LengthEq

/-! P2148, part 2 (two charts): the domains of two charts agree in the window O, and so do the real fields. Then common arcs in O have the same length (`arc_same`), and rims which run counterclockwise in their charts run in the same
direction along a common arc (`not_reversed`): the change of charts on the half-plane has a positive derivative at the edge. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2148
open S11 P223 MoT MoT.Anc
open S04 (boundaryCircle CircleLength boundaryLabel circleFrom)
open P91 (cdf)

/-! ### One circle -/
section One
variable {ν : Measure ℂ} {s : ℝ} {x : ℂ} (hs : 0 < s) (H : CircleLength ν s) (hx : x ∈ boundaryCircle)
include hs H hx

theorem label_len {S T : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ T) (h2 : T ≤ 1) : (ν (boundaryLabel ν x '' Icc S T)).toReal = s * (T - S) := by
  obtain ⟨p, hp, rfl⟩ := P91.cdf_surj hs H hx (t := S) ⟨h0, h1.trans h2⟩
  obtain ⟨y, hy, rfl⟩ := P91.cdf_surj hs H hx (t := T) ⟨h0.trans h1, h2⟩
  have hpy := ((P91.cdf_strict hs H hx).le_iff_le hp hy).1 h1
  rw [P2081.label_image hs H hx hp hy, ← P2081.arc_length hs H hx hp.1 hpy hy.2, ← Ico_insert_right hpy, image_insert_eq]
  congr 1
  refine le_antisymm ((measure_union_le {circleFrom x y} _).trans (by rw [H.2.2.1, zero_add])) (measure_mono (subset_insert _ _))

theorem label_once {S T : ℝ} (hS : S ∈ Ioo (0 : ℝ) 1) (hT : T ∈ Ioo (0 : ℝ) 1) (e : boundaryLabel ν x S = boundaryLabel ν x T) : S = T := by
  obtain ⟨p, hp, rfl⟩ := P91.cdf_surj hs H hx (Ioo_subset_Icc_self hS)
  obtain ⟨y, hy, rfl⟩ := P91.cdf_surj hs H hx (Ioo_subset_Icc_self hT)
  have lt1 : ∀ {p}, p ∈ Icc (0 : ℝ) 1 → cdf ν s x p ∈ Ioo (0 : ℝ) 1 → p ∈ Ico (0 : ℝ) 1 := fun {p} hp h => ⟨hp.1, hp.2.lt_of_ne fun k => by
    rw [k, P91.cdf_one hs H] at h; exact lt_irrefl _ h.2⟩
  rw [P91.label_cdf hs H hx hp, P91.label_cdf hs H hx hy] at e
  rw [P91.circleFrom_inj hx (lt1 hp hS) (lt1 hy hT) e]
end One

/-- A positive derivative at one point. -/
theorem pos_side {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt f d a) (hd : 0 < d) : ∃ ε > 0, ∀ y, |y - a| < ε → (a < y → f a < f y) ∧ (y < a → f y < f a) := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨ε, hε, h2⟩ := h1
  refine ⟨ε, hε, fun y hy => ⟨fun k => ?_, fun k => ?_⟩⟩
  · have := h2 (show dist y a < ε from hy) k.ne'
    rw [slope_def_field] at this
    exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 k)).1 this)
  · have := h2 (show dist y a < ε from hy) k.ne
    rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub] at this
    exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 k)).1 this)

/-- The half-plane coordinate of the angle grows. -/
def angleX (x : ℂ) (v : ℝ) : ℝ := (S04.uncayley (circleFrom x v)).re

theorem angle_deriv {x : ℂ} (hx : x ∈ boundaryCircle) {v : ℝ} (hv : circleFrom x v ≠ 1) : ∃ d > 0, HasDerivAt (angleX x) d v := by
  set z := circleFrom x v with hz
  have hz1 : ‖z‖ = 1 := P91.circleFrom_mem hx v
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 hv.symm
  have d1 : HasDerivAt (circleFrom x) (z * (2 * Real.pi * Complex.I)) v := by
    have a1 : HasDerivAt (fun t : ℝ => ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) (2 * Real.pi * Complex.I) v := by
      have := ((hasDerivAt_id v).const_mul (2 * Real.pi)).ofReal_comp.mul_const Complex.I
      simpa using this
    have := (a1.cexp).const_mul x
    rw [← mul_assoc] at this
    exact this
  have d2 : HasDerivAt S04.uncayley (2 * Complex.I / (1 - z) ^ 2) z := by
    have a1 : HasDerivAt (fun w : ℂ => Complex.I * (1 + w)) (Complex.I * 1) z := ((hasDerivAt_id z).const_add 1).const_mul _
    have a2 : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
    have := a1.div a2 h1
    refine this.congr_deriv ?_
    field_simp; ring
  have d3 : HasDerivAt (fun t => S04.uncayley (circleFrom x t)) (2 * Complex.I / (1 - z) ^ 2 * (z * (2 * Real.pi * Complex.I))) v := HasDerivAt.comp v (h₂ := S04.uncayley) d2 d1
  have hre : z.re < 1 := by
    refine lt_of_le_of_ne ((Complex.re_le_norm z).trans_eq hz1) fun k => hv ?_
    have h2 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z; rw [hz1, Complex.normSq_apply] at this; nlinarith
    have : z.im = 0 := by rw [k] at h2; nlinarith
    exact Complex.ext k this
  have e : 2 * Complex.I / (1 - z) ^ 2 * (z * (2 * Real.pi * Complex.I)) = ((2 * Real.pi / (1 - z.re) : ℝ) : ℂ) := by
    have hb : ((1 - z.re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 hre).ne'
    have h3 : z * (starRingEnd ℂ) z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; simp
    have h4 : z + (starRingEnd ℂ) z = 2 * z.re := Complex.add_conj z |>.trans (by push_cast; ring)
    have h5 : (1 - z) ^ 2 = -(2 * z * ((1 - z.re : ℝ) : ℂ)) := by
      push_cast
      linear_combination z * h4 - h3
    have hz0 : z ≠ 0 := fun k => by rw [k, norm_zero] at hz1; exact zero_ne_one hz1
    rw [h5]; push_cast at hb ⊢
    field_simp
    linear_combination (-1 : ℂ) * Complex.I_sq
  refine ⟨2 * Real.pi / (1 - z.re), div_pos (by positivity) (sub_pos.2 hre), ?_⟩
  have := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt v d3)
  rw [e] at this
  exact this

theorem angle_back {x : ℂ} (hx : x ∈ boundaryCircle) {v : ℝ} (hv : circleFrom x v ≠ 1) : S04.cayley ((angleX x v : ℝ) : ℂ) = circleFrom x v := by
  unfold angleX
  rw [unc_real hv (P91.circleFrom_mem hx v)]; exact P88.cayley_uncayley hv

/-! ### Two charts -/
section Two
variable {q q' : QuantumChart} {D D' O : Window} (f : Fits q D) (f' : Fits q' D') (hO : points D ∩ points O = points D' ∩ points O)
variable {s s' : ℝ} {x x' : ℂ} (hs : 0 < s) (H : CircleLength (q.disk.2.2 : Measure ℂ) s) (hx : x ∈ boundaryCircle) (hs' : 0 < s') (H' : CircleLength (q'.disk.2.2 : Measure ℂ) s') (hx' : x' ∈ boundaryCircle)

/-- The rim, counterclockwise by length. -/
def turnPath (q : QuantumChart) (x : ℂ) (T : ℝ) : Sph := q.embed (boundaryLabel (q.disk.2.2 : Measure ℂ) x T)

theorem circle_cB {z : ℂ} (h : z ∈ boundaryCircle) : z ∈ cB := mem_cB.2 (le_of_eq h)

include f f' hO hs H hx hs' H' hx' in
/-- **A common arc has one length.** -/
theorem arc_same {L L' : PlaneField} (p : q.Pulls 2 L (S05.unitField 2 q.disk)) (p' : q'.Pulls 2 L' (S05.unitField 2 q'.disk)) (hL : restrictField O L = restrictField O L')
    (g : GoodDisk q.disk) (g' : GoodDisk q'.disk) {S T S' T' : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ T) (h2 : T ≤ 1) (h0' : 0 ≤ S') (h1' : S' ≤ T') (h2' : T' ≤ 1)
    (e : turnPath q x '' Icc S T = turnPath q' x' '' Icc S' T') (hin : turnPath q x '' Icc S T ⊆ onSphere O) : s * (T - S) = s' * (T' - S') := by
  have key : ∀ {q : QuantumChart} {D : Window} {s : ℝ} {x : ℂ} (_ : Fits q D) (_ : 0 < s) (_ : CircleLength (q.disk.2.2 : Measure ℂ) s) (_ : x ∈ boundaryCircle) {S T : ℝ}, 0 ≤ S → S ≤ T → T ≤ 1 →
      turnPath q x '' Icc S T ⊆ onSphere O → ((((q.disk.2.2 : Measure ℂ).map q.embed).restrict (onSphere O)) (turnPath q x '' Icc S T)).toReal = s * (T - S) := by
    intro q D s x f hs H hx S T h0 h1 h2 hin
    have cp : IsCompact (turnPath q x '' Icc S T) := isCompact_Icc.image (q.continuous_embed.comp (P91.label_cont hs H hx))
    rw [Measure.restrict_apply cp.isClosed.measurableSet, inter_eq_left.2 hin, Measure.map_apply q.continuous_embed.measurable cp.isClosed.measurableSet, ← label_len hs H hx h0 h1 h2]
    congr 1
    refine measure_congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 H.1] with w hw
    have hw : w ∈ boundaryCircle := not_not.1 hw
    refine propext ⟨?_, ?_⟩
    · rintro ⟨u, hu, e⟩
      exact ⟨u, hu, f.2 (circle_cB (P91.label_mem _ hx u)) (circle_cB hw) e⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  rw [← key f hs H hx h0 h1 h2 hin, ← key f' hs' H' hx' h0' h1' h2' (e ▸ hin), length_local f f' hO p p' hL g g', e]

include f f' hO hs H hx hs' H' hx' in
/-- **The direction is not reversed.** -/
theorem not_reversed {S T c κ : ℝ} (hκ : 0 < κ) (h0 : 0 < S) (h1 : S < T) (h2 : T < 1) (hin : ∀ u ∈ Ioo S T, turnPath q x u ∈ onSphere O)
    (hr : ∀ u ∈ Ioo S T, c - κ * u ∈ Ioo (0 : ℝ) 1 ∧ turnPath q' x' (c - κ * u) = turnPath q x u) : False := by
  set P := boundaryLabel (q.disk.2.2 : Measure ℂ) x with hP
  set P' := boundaryLabel (q'.disk.2.2 : Measure ℂ) x' with hP'
  have in1 : ∀ {u}, u ∈ Ioo S T → u ∈ Ioo (0 : ℝ) 1 := fun hu => ⟨h0.trans hu.1, hu.2.trans h2⟩
  have tr : ∀ u ∈ Ioo S T, transit q q' (P u) = P' (c - κ * u) := fun u hu => by
    have t := transit_spec f f' hO (circle_cB (P91.label_mem _ hx u)) (hin u hu)
    exact f'.2 t.1 (circle_cB (P91.label_mem _ hx' _)) (t.2.1.trans (hr u hu).2.symm)
  -- a time without exceptions
  obtain ⟨u₀, hu₀, a1, a2, a3, a4⟩ : ∃ u₀ ∈ Ioo S T, P u₀ ≠ 1 ∧ P u₀ ≠ S04.cayley (0 : ℝ) ∧ P' (c - κ * u₀) ≠ 1 ∧ P' (c - κ * u₀) ≠ S04.cayley (0 : ℝ) := by
    have fin1 : ∀ w : ℂ, {u | u ∈ Ioo S T ∧ P u = w}.Finite := fun w => Set.Subsingleton.finite fun u hu v hv => label_once hs H hx (in1 hu.1) (in1 hv.1) (hu.2.trans hv.2.symm)
    have fin2 : ∀ w : ℂ, {u | u ∈ Ioo S T ∧ P' (c - κ * u) = w}.Finite := fun w => Set.Subsingleton.finite fun u hu v hv => by
      have := label_once hs' H' hx' (hr u hu.1).1 (hr v hv.1).1 (hu.2.trans hv.2.symm)
      exact mul_left_cancel₀ hκ.ne' (by linarith)
    obtain ⟨u, hu, hn⟩ := (Ioo_infinite h1).exists_notMem_finite ((((fin1 1).union (fin1 (S04.cayley (0 : ℝ)))).union (fin2 1)).union (fin2 (S04.cayley (0 : ℝ))))
    exact ⟨u, hu, fun k => hn (.inl (.inl (.inl ⟨hu, k⟩))), fun k => hn (.inl (.inl (.inr ⟨hu, k⟩))), fun k => hn (.inl (.inr ⟨hu, k⟩)), fun k => hn (.inr ⟨hu, k⟩)⟩
  obtain ⟨v₀, hv₀, ev⟩ := P91.cdf_surj hs H hx (Ioo_subset_Icc_self (in1 hu₀))
  obtain ⟨w₀, hw₀, ew⟩ := P91.cdf_surj hs' H' hx' (Ioo_subset_Icc_self (hr u₀ hu₀).1)
  have eP : P u₀ = circleFrom x v₀ := by rw [← ev]; exact P91.label_cdf hs H hx hv₀
  have eP' : P' (c - κ * u₀) = circleFrom x' w₀ := by rw [← ew]; exact P91.label_cdf hs' H' hx' hw₀
  have n1 : circleFrom x v₀ ≠ 1 := eP ▸ a1
  have n2 : circleFrom x' w₀ ≠ 1 := eP' ▸ a3
  -- the change of charts on the line
  have hI0 : angleX x v₀ ∈ hI q q' O := by
    refine ⟨fun k => a2 ?_, ?_, ?_, ?_⟩
    · rw [eP, ← angle_back hx n1, k]
    all_goals rw [angle_back hx n1, ← eP]
    · exact hin u₀ hu₀
    · rw [tr u₀ hu₀]; exact a3
    · rw [tr u₀ hu₀]; exact a4
  obtain ⟨d, hd, D1⟩ := angle_deriv hx n1
  obtain ⟨d', hd', D2⟩ := angle_deriv hx' n2
  have E := S03A4.edge_strict S08L.flat_zero (hψ_edge f f' hO) hI0
  have D3 : HasDerivAt (fun v => (hψ q q' (angleX x v : ℝ)).re) (deriv (fun y : ℝ => (hψ q q' y).re) (angleX x v₀) * d) v₀ := HasDerivAt.comp v₀ (h₂ := fun y : ℝ => (hψ q q' y).re) E.1.hasDerivAt D1
  obtain ⟨ε, hε, s1⟩ := pos_side D3 (mul_pos E.2 hd)
  obtain ⟨ε', hε', s2⟩ := pos_side D2 hd'
  have val : ∀ v ∈ Icc (0 : ℝ) 1, circleFrom x v ≠ 1 → cdf (q.disk.2.2 : Measure ℂ) s x v ∈ Ioo S T → ∀ w ∈ Icc (0 : ℝ) 1, cdf (q'.disk.2.2 : Measure ℂ) s' x' w = c - κ * cdf (q.disk.2.2 : Measure ℂ) s x v → (hψ q q' (angleX x v : ℝ)).re = angleX x' w := by
    intro v hv hv1 hu w hw e
    unfold hψ
    rw [angle_back hx hv1, ← P91.label_cdf hs H hx hv, show boundaryLabel _ x (cdf _ s x v) = P (cdf _ s x v) from rfl, tr _ hu, ← e]
    unfold angleX
    rw [← P91.label_cdf hs' H' hx' hw]
  -- go a little to the right
  have v1 : v₀ < 1 := hv₀.2.lt_of_ne fun k => by rw [k, P91.cdf_one hs H] at ev; exact (in1 hu₀).2.ne ev.symm
  have w1 : 0 < w₀ := hw₀.1.lt_of_ne fun k => by rw [← k, P91.cdf_zero] at ew; exact (hr u₀ hu₀).1.1.ne ew
  have near : ∀ᶠ v in 𝓝[>] v₀, |v - v₀| < ε ∧ v < 1 ∧ circleFrom x v ≠ 1 ∧ cdf (q.disk.2.2 : Measure ℂ) s x v ∈ Ioo S T ∧ c - κ * cdf (q.disk.2.2 : Measure ℂ) s x v > cdf (q'.disk.2.2 : Measure ℂ) s' x' (max 0 (w₀ - ε')) := by
    have cc := P91.cdf_cont hs H hx
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine (show ∀ᶠ v in 𝓝 v₀, |v - v₀| < ε from Metric.ball_mem_nhds v₀ hε).and ((show ∀ᶠ v in 𝓝 v₀, v < 1 from gt_mem_nhds v1).and (((P91.continuous_circleFrom x).continuousAt.eventually_ne n1).and
      ((cc.continuousAt.eventually_mem (by rw [ev]; exact Ioo_mem_nhds hu₀.1 hu₀.2)).and ?_)))
    refine (show Continuous fun v => c - κ * cdf (q.disk.2.2 : Measure ℂ) s x v from by fun_prop).continuousAt.eventually (lt_mem_nhds ?_)
    dsimp only
    rw [ev, ← ew]
    exact P91.cdf_strict hs' H' hx' ⟨le_max_left _ _, max_le zero_le_one (by linarith [hw₀.2])⟩ hw₀ (max_lt w1 (by linarith))
  obtain ⟨v, ⟨b1, b2, b3, b4, b5⟩, b6⟩ := (near.and self_mem_nhdsWithin).exists
  have b6 : v₀ < v := b6
  have hv : v ∈ Icc (0 : ℝ) 1 := ⟨hv₀.1.trans b6.le, b2.le⟩
  obtain ⟨w, hw, e⟩ := P91.cdf_surj hs' H' hx' (Ioo_subset_Icc_self (hr _ b4).1)
  have m' := P91.cdf_strict hs' H' hx'
  have hvu : u₀ < cdf (q.disk.2.2 : Measure ℂ) s x v := by rw [← ev]; exact P91.cdf_strict hs H hx hv₀ hv b6
  have c1 : w < w₀ := (m'.lt_iff_lt hw hw₀).1 (by rw [e, ew]; linarith [mul_lt_mul_of_pos_left hvu hκ])
  have c2 : max 0 (w₀ - ε') < w := (m'.lt_iff_lt ⟨le_max_left _ _, max_le zero_le_one (by linarith [hw₀.2])⟩ hw).1 (by rw [e]; exact b5)
  have k1 := (s1 v b1).1 b6
  rw [val v hv b3 b4 w hw e, val v₀ hv₀ n1 (by rw [ev]; exact hu₀) w₀ hw₀ (by rw [ew, ev])] at k1
  exact absurd ((s2 w (by rw [abs_lt]; constructor <;> linarith [le_max_right 0 (w₀ - ε')])).2 c1) (not_lt.2 k1.le)
end Two

end CriticalFK.P2148

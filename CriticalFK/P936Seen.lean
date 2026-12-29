import CriticalFK.P936Turn
import CriticalFK.P936Length

/-! P936: the charts of a disk which agrees with the sphere around the loop are charts of the sphere. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P936
open S49 ST3 S04 P616

/-- Near the circle a map with edge in `|z| < R` stays there. -/
theorem collar_small {r R : ℝ} (r1 : r < 1) (r0 : 0 ≤ r) {f : ℂ → ℂ} (hf : ContinuousOn f (ring r ∪ boundaryCircle))
    (he : MapsTo f boundaryCircle (ball 0 R)) : ∃ n, r ≤ radius n ∧ ∀ z ∈ ring (radius n), ‖f z‖ < R := by
  obtain ⟨t, ht, ht1⟩ := exists_between r1
  have hsub : P615.cring t ⊆ ring r ∪ boundaryCircle := fun z hz => (P615.mem_edge r1).2 ⟨ht.trans_le hz.1, hz.2⟩
  have hK : IsCompact (P615.cring t ∩ {z | R ≤ ‖f z‖}) :=
    (P615.isCompact_cring t).of_isClosed_subset
      ((hf.mono hsub).norm.preimage_isClosed_of_isClosed (P615.isCompact_cring t).isClosed isClosed_Ici) inter_subset_left
  obtain ⟨m, hm1, hm⟩ : ∃ m < 1, ∀ z ∈ P615.cring t ∩ {z | R ≤ ‖f z‖}, ‖z‖ ≤ m := by
    rcases (P615.cring t ∩ {z | R ≤ ‖f z‖}).eq_empty_or_nonempty with h | h
    · exact ⟨0, one_pos, by simp [h]⟩
    · obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn h continuous_norm.continuousOn
      refine ⟨‖w‖, lt_of_le_of_ne hw.1.2 fun h1 => ?_, fun z hz => hmax hz⟩
      exact absurd (mem_ball_zero_iff.1 (he (show w ∈ boundaryCircle from h1))) (not_lt.2 hw.2)
  obtain ⟨q, hq, hq1⟩ := exists_rat_btwn (max_lt ht1 hm1)
  obtain ⟨n, hn⟩ := radius_surj q (by exact_mod_cast (r0.trans (ht.le.trans (le_max_left t m))).trans hq.le) (by exact_mod_cast hq1)
  refine ⟨n, by rw [hn]; exact ht.le.trans ((le_max_left _ _).trans hq.le), fun z hz => ?_⟩
  rw [hn] at hz
  by_contra h
  exact absurd (hm z ⟨⟨((le_max_left _ _).trans_lt (hq.trans hz.1)).le, hz.2.le⟩, not_lt.1 h⟩)
    (not_le.2 ((le_max_right _ _).trans_lt (hq.trans hz.1)))

/-- The field of the sphere through `c⁻¹ g` is the field of the disk through `g`. -/
theorem seen_field {K : ℝ} {c : ℂ} {x : Core} {y : Ball} (S : Seen K c x y) {s : ℝ} {g : ℂ → ℂ} (hg : Conf g (ringWin s) pWin)
    (hR : ∀ z ∈ ring s, ‖g z‖ < ‖c‖ * Real.exp K) :
    chg 2 (ringWin s) (fun z => c⁻¹ * g z) y.1 = chg 2 (ringWin s) g x.1 := by
  obtain ⟨hc, hcK⟩ := S.scale
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hcore (z : ℂ) : z ∈ points (coreWin K) ↔ z ≠ 0 ∧ ‖z‖ < Real.exp K := by
    have ho : IsOpen {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp K} := isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
    change z ∈ interior {z : ℂ | z ≠ 0 ∧ ‖z‖ < Real.exp K} ↔ _
    rw [ho.interior_eq]; rfl
  have hle : coreWin K ≤ deletedPlane := fun z hz => by
    change z ∈ points deletedPlane
    rw [P626.points_deleted]; exact ((hcore z).1 hz).1
  have hf : Conf (fun z => c⁻¹ * g z) (ringWin s) (coreWin K) := by
    refine ⟨hg.diff.const_mul _, fun z hz w hw h => hg.inj hz hw (mul_left_cancel₀ (inv_ne_zero hc) h), fun z hz => ?_⟩
    have h1 := hg.maps hz
    rw [P615.points_ringWin] at hz
    rw [P615.points_ringWin, P615.ring_zero] at h1
    refine (hcore _).2 ⟨mul_ne_zero (inv_ne_zero hc) h1.2, ?_⟩
    rw [norm_mul, norm_inv, inv_mul_lt_iff₀ hcn]
    exact hR z hz
  have hm : Conf (fun z => c * z) (coreWin K) pWin := by
    refine ⟨by fun_prop, fun z _ w _ h => mul_left_cancel₀ hc h, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := (hcore z).1 hz
    rw [P615.points_ringWin]
    change 0 < ‖c * z‖ ∧ ‖c * z‖ < 1
    rw [norm_mul]
    exact ⟨mul_pos hcn (norm_pos_iff.2 h1), (mul_lt_mul_of_pos_left h2 hcn).trans hcK⟩
  have h1 : chg 2 (ringWin s) (fun z => c⁻¹ * g z) (restrictField (coreWin K) y.1) = chg 2 (ringWin s) (fun z => c⁻¹ * g z) y.1 := by
    rw [← S03S2.chg_incl 2 hle, chg_comp 2 (S03S2.conf_incl hle) hf]; rfl
  rw [← h1, S.field, chg_comp 2 hm hf]
  apply S03S2.chg_congr'
  exact fun z _ => mul_inv_cancel_left₀ hc _

/-- A chart in the disk, on a collar where it stays in the common part, gives the length on the loop of the sphere. -/
theorem seen_length {K : ℝ} {c : ℂ} {x : Core} {y : Ball} (S : Seen K c x y) {L M : Loop} (hM : M.trace = P616.turn c '' L.trace)
    {V U : Set ℂ} {p q : ℂ} {a g : ℂ → ℂ} {r s : ℝ} (ha : RingChart 0 V (flat L.trace) p a) (hV : V ⊆ points deletedPlane)
    (hinv : ContinuousOn (Function.invFunOn a (ring 0 ∪ boundaryCircle)) (a '' (ring 0 ∪ boundaryCircle)))
    (hC : Charted (chg 2 pWin a y.1)) (hg : RingChart r U (flat M.trace) q g) (hU : U ⊆ points pWin) (hUV : ∀ z, c * z ∈ U → z ∈ V)
    (hrs : r ≤ s) (s1 : s < 1) (hR : ∀ z ∈ ring s, ‖g z‖ < ‖c‖ * Real.exp K) :
    (circleLen 2 (chg 2 (ringWin s) g x.1)).map (fun z => c⁻¹ * g z) = (circleLen 2 (chg 2 pWin a y.1)).map a := by
  have hc := S.scale.1
  have hsub : ring s ⊆ ring r := fun z hz => ⟨hrs.trans_lt hz.1, hz.2⟩
  have hsub' : ring s ∪ boundaryCircle ⊆ ring r ∪ boundaryCircle := union_subset_union_left _ hsub
  rw [← seen_field S (P626.ringChart_conf_collar hg hU hrs) hR]
  refine physical ha hV hinv hC (hg.radius.1.trans hrs) s1 ((hg.hol.mono hsub).const_mul _) (continuousOn_const.mul (hg.cont.mono hsub'))
    (fun z hz w hw h => hg.inj (hsub' hz) (hsub' hw) (mul_left_cancel₀ (inv_ne_zero hc) h)) (fun z hz => hUV _ ?_) ?_
  · rw [mul_inv_cancel_left₀ hc]; exact hg.image ▸ mem_image_of_mem g (hsub hz)
  · ext z
    rw [← turn_flat hc hM, ← hg.edge]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, (mul_inv_cancel_left₀ hc _).symm⟩
    · rintro ⟨w, hw, h⟩; exact ⟨w, hw, by show c⁻¹ * g w = z; rw [h, inv_mul_cancel_left₀ hc]⟩

end CriticalFK.P936

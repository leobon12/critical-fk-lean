import CriticalFK.P626Clock
import CriticalFK.P104Arc
import IGBlueprint.Lib.N18_1FinStb
import InteractingSLE.Foundations.OrientationDisc

/-! Opposite winding numbers force opposite boundary length coordinates. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Classical Real

namespace CriticalFK.P626
open S04 InteractingSLE.Orientation

theorem circleFrom_add_one (t : ℝ) : circleFrom 1 (t + 1) = circleFrom 1 t := by
  simp only [circleFrom, one_mul]
  have he : ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I := by push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem circle_lift_reverse_order {f : ℂ → ℂ} {θ : ℝ → ℝ}
    (h0 : θ 0 = 0) (h1 : θ 1 = -1)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, circleFrom 1 (θ t) = f (circleFrom 1 t))
    (ha : StrictAntiOn θ (Icc (0 : ℝ) 1)) :
    ∀ z ∈ boundaryCircle, z ≠ 1 → ∀ w ∈ boundaryCircle, w ≠ 1 →
      (turn 1 (f z) < turn 1 (f w) ↔ turn 1 w < turn 1 z) := by
  have ht (z : ℂ) (hz : z ∈ boundaryCircle) (hn : z ≠ 1) :
      turn 1 (f z) = θ (turn 1 z) + 1 := by
    have hu := P104.turn_pos norm_one hz hn
    have hu' : turn 1 z ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
    have hlo := ha hu' (by simp) hu.2
    have hhi := ha (by simp) hu' hu.1
    rw [h1] at hlo
    rw [h0] at hhi
    have hr : θ (turn 1 z) + 1 ∈ Ico (0 : ℝ) 1 := by constructor <;> linarith
    have hf : circleFrom 1 (θ (turn 1 z) + 1) = f z := by
      rw [circleFrom_add_one, he _ hu', P91.circleFrom_turn norm_one hz]
    rw [← hf, P91.turn_circleFrom norm_one hr]
  intro z hz hzn w hw hwn
  rw [ht z hz hzn, ht w hw hwn, add_lt_add_iff_right]
  have hz' := P91.turn_mem 1 z
  have hw' := P91.turn_mem 1 w
  constructor
  · intro h
    by_contra! hn
    exact (ha.antitoneOn ⟨hz'.1, hz'.2.le⟩ ⟨hw'.1, hw'.2.le⟩ hn).not_gt h
  · exact ha ⟨hw'.1, hw'.2.le⟩ ⟨hz'.1, hz'.2.le⟩

theorem winding_congr {γ δ : ℝ → ℂ} {w : ℂ}
    (hc : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hd : ContinuousOn δ (Icc (0 : ℝ) 1))
    (hl : γ 0 = γ 1) (hl' : δ 0 = δ 1)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, δ t ≠ w)
    (he : EqOn γ δ (Icc (0 : ℝ) 1)) : windNum γ w = windNum δ w := by
  apply windNum_eq_of_norm_sub_lt' hc hd hl hl'
  intro t ht
  rw [he ht, sub_self, norm_zero]
  exact norm_pos_iff.2 (sub_ne_zero.2 (hw t ht))

/-- The common boundary is traversed backwards when its two charts have
different winding numbers. No regularity away from the circle is used. -/
theorem boundary_reverse_of_winding {a b : ℂ → ℂ} {w : ℂ}
    (ha : ContinuousOn a boundaryCircle) (hb : ContinuousOn b boundaryCircle)
    (hia : InjOn a boundaryCircle) (hib : InjOn b boundaryCircle)
    (he : a '' boundaryCircle = b '' boundaryCircle) (hr : b 1 = a 1)
    (hw : ∀ z ∈ boundaryCircle, a z ≠ w)
    (hn : windNum (b ∘ circleFrom 1) w ≠ windNum (a ∘ circleFrom 1) w) :
    ∀ z ∈ boundaryCircle, z ≠ 1 → ∀ v ∈ boundaryCircle, v ≠ 1 →
      (turn 1 (Function.invFunOn a boundaryCircle (b z)) <
        turn 1 (Function.invFunOn a boundaryCircle (b v)) ↔ turn 1 v < turn 1 z) := by
  let f := Function.invFunOn a boundaryCircle ∘ b
  obtain ⟨hc, hbij, hab⟩ := boundary_transition ha hb hia hib he
  have hf1 : f 1 = 1 := by
    dsimp only [f, Function.comp_apply]
    rw [hr]
    exact hia.leftInvOn_invFunOn norm_one
  obtain ⟨θ, hθ, h0, hθe, hdir⟩ := circle_lift_direction hc hbij.mapsTo hbij.injOn hf1
  rcases hdir with ⟨hmono, h1⟩ | ⟨hanti, h1⟩
  · exfalso
    apply hn
    have hm : MapsTo θ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
      intro t ht
      exact ⟨h0 ▸ hmono.monotoneOn (by simp) ht ht.1,
        h1 ▸ hmono.monotoneOn ht (by simp) ht.2⟩
    have hca : ContinuousOn (a ∘ circleFrom 1) (Icc (0 : ℝ) 1) :=
      ha.comp (P91.continuous_circleFrom 1).continuousOn
        (fun _ _ => P91.circleFrom_mem norm_one _)
    have hcb : ContinuousOn (b ∘ circleFrom 1) (Icc (0 : ℝ) 1) :=
      hb.comp (P91.continuous_circleFrom 1).continuousOn
        (fun _ _ => P91.circleFrom_mem norm_one _)
    have hwa (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : a (circleFrom 1 t) ≠ w :=
      hw _ (P91.circleFrom_mem norm_one t)
    have hla : (a ∘ circleFrom 1) 0 = (a ∘ circleFrom 1) 1 := by
      simp [Function.comp_def, P91.circleFrom_zero, P91.circleFrom_one]
    calc
      _ = windNum ((a ∘ circleFrom 1) ∘ θ) w := by
        apply winding_congr hcb (hca.comp hθ hm)
          (by simp [Function.comp_def, P91.circleFrom_zero, P91.circleFrom_one])
          (by simpa only [Function.comp_apply, h0, h1] using hla)
          (fun t ht => hwa _ (hm ht))
        intro t ht
        change b (circleFrom 1 t) = a (circleFrom 1 (θ t))
        rw [hθe t ht]
        exact (hab (P91.circleFrom_mem norm_one t)).symm
      _ = _ := IGBlueprint.Lib.N18_1Fin.windNum_comp hca hwa hla hθ hm h0 h1
  · exact circle_lift_reverse_order h0 h1 hθe hanti

theorem winding_inverse {γ : ℝ → ℂ}
    (hc : ContinuousOn γ (Icc (0 : ℝ) 1))
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) (hl : γ 0 = γ 1) :
    windNum (fun t => (γ t)⁻¹) 0 = -windNum γ 0 := by
  obtain ⟨L, hL, he⟩ := exists_lift hc hw
  have h := windNum_spec hc hw hl hL he
  have h' := windNum_spec (hc.inv₀ hw) (fun t ht => inv_ne_zero (hw t ht))
    (congrArg Inv.inv hl) hL.neg (fun t ht => by
      change Complex.exp (-L t) = (γ t)⁻¹ - 0
      rw [Complex.exp_neg, he t ht, sub_zero, sub_zero])
  change -L 1 - -L 0 = (windNum (fun t => (γ t)⁻¹) 0 : ℂ) *
    (2 * π * Complex.I) at h'
  have hh : (windNum (fun t => (γ t)⁻¹) 0 : ℂ) * (2 * π * Complex.I) =
      (-windNum γ 0 : ℂ) * (2 * π * Complex.I) := by
    rw [← h', neg_mul, ← h]
    ring
  exact_mod_cast mul_right_cancel₀ QuantumZipper.CA.Topo.two_pi_I_ne_zero' hh

theorem boundary_same_winding {a b : ℂ → ℂ} {w : ℂ}
    (ha : ContinuousOn a boundaryCircle) (hb : ContinuousOn b boundaryCircle)
    (hia : InjOn a boundaryCircle) (hib : InjOn b boundaryCircle)
    (he : a '' boundaryCircle = b '' boundaryCircle) (hr : b 1 = a 1)
    (hw : ∀ z ∈ boundaryCircle, a z ≠ w)
    (ho : ∀ z ∈ boundaryCircle, ∀ v ∈ boundaryCircle,
      (turn 1 (Function.invFunOn a boundaryCircle (b z)) <
        turn 1 (Function.invFunOn a boundaryCircle (b v)) ↔ turn 1 z < turn 1 v)) :
    windNum (b ∘ circleFrom 1) w = windNum (a ∘ circleFrom 1) w := by
  by_contra hn
  have hrev := boundary_reverse_of_winding ha hb hia hib he hr hw hn
  have hz := P91.circleFrom_mem (x := (1 : ℂ)) norm_one (1/4)
  have hv := P91.circleFrom_mem (x := (1 : ℂ)) norm_one (3/4)
  have htz : turn 1 (circleFrom 1 (1/4)) = 1/4 :=
    P91.turn_circleFrom norm_one (by norm_num)
  have htv : turn 1 (circleFrom 1 (3/4)) = 3/4 :=
    P91.turn_circleFrom norm_one (by norm_num)
  have hnz : circleFrom 1 (1/4) ≠ 1 := by
    intro h
    rcases (circleFrom_one_iff (by norm_num)).1 h with h | h <;> norm_num at h
  have hnv : circleFrom 1 (3/4) ≠ 1 := by
    intro h
    rcases (circleFrom_one_iff (by norm_num)).1 h with h | h <;> norm_num at h
  have hh := (hrev _ hz hnz _ hv hnv).1 ((ho _ hz _ hv).2 (by rw [htz, htv]; norm_num))
  rw [htz, htv] at hh
  norm_num at hh

theorem winding_disk {g : ℂ → ℂ}
    (hc : ContinuousOn g (closedBall 0 1))
    (hd : DifferentiableOn ℂ g (ball 0 1)) (hi : InjOn g (closedBall 0 1)) :
    windNum (g ∘ circleFrom 1) (g 0) = 1 := by
  have h := windNum_comp_circleMap_one_eq_one hc hd hi (mem_ball_self zero_lt_one)
  simpa only [Function.comp_def, circleFrom, one_mul, circleMap, zero_add,
    Complex.ofReal_one, one_mul] using h

end CriticalFK.P626

#print axioms CriticalFK.P626.boundary_reverse_of_winding
#print axioms CriticalFK.P626.winding_inverse
#print axioms CriticalFK.P626.winding_disk

import CriticalFK.P1195Nodes
import CriticalFK.P1195Ring
import CriticalFK.P1183Geo

/-! P1195: one chart of the outer side of a window, Borel in the window. The outer side is
inverted at a point of the window; then the normalised Riemann map is used. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical
namespace CriticalFK.P1195
open S10 P201 P205 P1194 MoT.S05M2 IGBlueprint.Lib.N36_3 IGBlueprint.Lib.SphereTopology

/-- The outer side after the inversion at `o`. -/
def invW (o : ℂ) (W : Window) : Window :=
  ⟨pt ⁻¹' (toPole o '' outer W), (((toPole o).isOpenMap _ isClosed_closure.isOpen_compl).preimage
    OnePoint.continuous_coe)⟩

theorem mem_outer {W : Window} (hb : Bornology.IsBounded (points W)) {x : ℂ} :
    pt x ∈ outer W ↔ x ∉ closure (points W) := by
  show pt x ∉ closure (onSphere W) ↔ _
  rw [closure_sphere hb]
  exact not_congr (Function.Injective.mem_set_image OnePoint.coe_injective)

theorem pole_outer {W : Window} (hb : Bornology.IsBounded (points W)) : pole ∈ outer W := by
  show pole ∉ closure (onSphere W)
  rw [closure_sphere hb]
  rintro ⟨w, -, hw⟩
  exact OnePoint.coe_ne_infty w hw

theorem mem_invW {o : ℂ} {W : Window} (hb : Bornology.IsBounded (points W)) {w : ℂ} (hw : w ≠ 0) :
    w ∈ points (invW o W) ↔ P1183.bk o w ∉ closure (points W) := by
  show pt w ∈ toPole o '' outer W ↔ _
  rw [P1183.mem_image_iff o hw, mem_outer hb]

theorem zero_invW (o : ℂ) {W : Window} (hb : Bornology.IsBounded (points W)) :
    (0 : ℂ) ∈ points (invW o W) := (P1183.zero_mem_iff o _).2 (pole_outer hb)

/-- The inverted window is Borel in the window. -/
theorem meas_invW {X : Type} [MeasurableSpace X] (o : ℂ) {W : X → Window} (hW : Measurable W)
    (hb : ∀ x, Bornology.IsBounded (points (W x))) : Measurable fun x => invW o (W x) := by
  refine meas_win_iff fun n => ?_
  let O : Set ℂ := {o}ᶜ ∩ (fun x => (x - o)⁻¹) ⁻¹' (bl n : Set ℂ)
  have hO : IsOpen O := ContinuousOn.isOpen_inter_preimage
    ((continuousOn_id.sub continuousOn_const).inv₀ fun x hx => sub_ne_zero.2 hx)
    isClosed_singleton.isOpen_compl (bl n).isOpen
  have e : {x | (bl n : Set ℂ) ⊆ points (invW o (W x))} =
      ⋂ i : {i : ℕ // rationalPoint i ∈ O}, {x | rationalPoint i.1 ∈ points (W x)}ᶜ := by
    ext x
    simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq, Subtype.forall]
    constructor
    · intro h i hi h2
      have h3 : rationalPoint i - o ≠ 0 := sub_ne_zero.2 hi.1
      have h4 := (mem_invW (hb x) (inv_ne_zero h3)).1 (h hi.2)
      rw [P1183.bk_inv] at h4
      exact h4 (subset_closure h2)
    · intro h w hw
      by_cases h0 : w = 0
      · rw [h0]; exact zero_invW o (hb x)
      · refine (mem_invW (hb x) h0).2 fun h2 => ?_
        have hwO : P1183.bk o w ∈ O := ⟨P1183.bk_ne o h0, by
          show (P1183.bk o w - o)⁻¹ ∈ (bl n : Set ℂ)
          rw [P1183.bk, add_sub_cancel_right, inv_inv]; exact hw⟩
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h2 O hO hwO
        obtain ⟨ε, hε, hb'⟩ := Metric.isOpen_iff.1 (hO.inter (W x).isOpen) y ⟨hy1, hy2⟩
        obtain ⟨i, hi⟩ := rat_dense (z := y) hε
        exact h i (hb' hi).1 (hb' hi).2
  rw [e]
  exact MeasurableSet.iInter fun i => (hW (meas_mem _)).compl

/-- The chart of the outer side: finite off the centre of the disk. -/
def out (o : ℂ) (W : Window) (z : ℂ) : ℂ := P1183.bk o (rmap (invW o W) 0 z)

theorem meas_out {X : Type} [MeasurableSpace X] (o : ℂ) {W : X → Window} (hW : Measurable W)
    (hb : ∀ x, Bornology.IsBounded (points (W x))) (z : ℂ) : Measurable fun x => out o (W x) z := by
  have h1 : Measurable fun x => MoT.S05M2.rmap (invW o (W x)) 0 z :=
    measurable_rmap.comp ((meas_invW o hW hb).prodMk (measurable_const.prodMk measurable_const))
  exact h1.inv.add_const o

section
variable {o : ℂ} {W : Window} (hb : Bornology.IsBounded (points W)) (ho : o ∈ points W)
include hb ho

theorem sphere_invW : onSphere (invW o W) = toPole o '' outer W := by
  show pt '' (pt ⁻¹' (toPole o '' outer W)) = _
  refine image_preimage_eq_of_subset fun x hx => ?_
  induction x using OnePoint.rec with
  | infty =>
    exact absurd (subset_closure (show pt o ∈ onSphere W from ⟨o, ho, rfl⟩)) ((P1183.pole_mem_iff o _).1 hx)
  | coe z => exact ⟨z, rfl⟩

theorem disk_invW {f : SphereMap} (hf : Extended f disc (outer W)) : S43.BoundedDisk (invW o W) := by
  refine ⟨⟨toPole o ∘ f, by rw [sphere_invW hb ho]; exact (P1183.ext_push o hf).1⟩, ?_⟩
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 W.isOpen o ho
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := ε⁻¹)).subset fun w hw => ?_
  by_contra hn
  have h1 : ε⁻¹ < ‖w‖ := by rwa [mem_closedBall_zero_iff, not_le] at hn
  have hw0 : w ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hε).trans h1)
  refine (mem_invW hb hw0).1 hw (subset_closure (h ?_))
  rw [P1183.bk, mem_ball, dist_eq_norm, add_sub_cancel_right, norm_inv]
  exact inv_lt_of_inv_lt₀ hε h1

/-- The basic properties of the chart, when the inverted window is a disk. -/
theorem out_basic (hφ : IsConformalBijection (rmap (invW o W) 0) (points dWin) (points (invW o W)))
    (hφ0 : MoT.S05M2.rmap (invW o W) 0 0 = 0) :
    (∀ z ∈ points (ann 0), MoT.S05M2.rmap (invW o W) 0 z ≠ 0) ∧
    DifferentiableOn ℂ (out o W) (points (ann 0)) ∧ InjOn (out o W) (points (ann 0)) ∧
    out o W '' points (ann 0) = (closure (points W))ᶜ := by
  have hsub : points (ann 0) ⊆ points dWin := fun z hz => by
    rw [P205.points_dWin]; exact mem_ball_zero_iff.2 hz.2
  have h0D : (0 : ℂ) ∈ points dWin := by rw [P205.points_dWin]; exact mem_ball_self one_pos
  have hne : ∀ z ∈ points (ann 0), MoT.S05M2.rmap (invW o W) 0 z ≠ 0 := fun z hz h => by
    have h1 : z = 0 := hφ.2.injOn (hsub hz) h0D (h.trans hφ0.symm)
    have h2 := hz.1
    rw [h1, norm_zero] at h2
    exact lt_irrefl _ h2
  refine ⟨hne, ?_, ?_, ?_⟩
  · exact ((hφ.1.mono hsub).inv fun z hz => hne z hz).add_const o
  · intro z hz w hw h
    refine hφ.2.injOn (hsub hz) (hsub hw) (inv_injective (add_right_cancel (b := o) ?_))
    exact h
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (mem_invW hb (hne z hz)).1 (hφ.2.mapsTo (hsub hz))
    · intro hx
      have hxo : x - o ≠ 0 := sub_ne_zero.2 fun h => hx (h ▸ subset_closure ho)
      have h1 : (x - o)⁻¹ ∈ points (invW o W) :=
        (mem_invW hb (inv_ne_zero hxo)).2 (by rwa [P1183.bk_inv])
      obtain ⟨z, hz, he⟩ := hφ.2.surjOn h1
      have hz1 : ‖z‖ < 1 := by rw [P205.points_dWin] at hz; exact mem_ball_zero_iff.1 hz
      refine ⟨z, ⟨norm_pos_iff.2 fun h => ?_, hz1⟩, ?_⟩
      · rw [h, hφ0] at he; exact inv_ne_zero hxo he.symm
      · show P1183.bk o (MoT.S05M2.rmap (invW o W) 0 z) = x
        rw [he, P1183.bk_inv]

/-- **The chart**: conformal off the centre onto the plane part of the outer side; every other
chart differs from it by a disc automorphism. -/
theorem out_spec {f : SphereMap} (hf : Extended f disc (outer W)) :
    DifferentiableOn ℂ (out o W) (points (ann 0)) ∧ InjOn (out o W) (points (ann 0)) ∧
    out o W '' points (ann 0) = (closure (points W))ᶜ ∧
    ∃ l a : ℂ, ‖l‖ = 1 ∧ ‖a‖ < 1 ∧ ∀ z ∈ points (ann 0),
      coord f (out o W z) = l * diskMob a z ∧ pt (out o W z) ∈ outer W := by
  have hV := disk_invW hb ho hf
  have h0V := zero_invW o hb
  have hφ := rmap_conf hV h0V
  have hφ0 : MoT.S05M2.rmap (invW o W) 0 0 = 0 := (rmap_isNorm (P38.boundedDisk_disky hV h0V)).2.1
  have hsub : points (ann 0) ⊆ points dWin := fun z hz => by
    rw [P205.points_dWin]; exact mem_ball_zero_iff.2 hz.2
  obtain ⟨hne, b1, b2, b3⟩ := out_basic hb ho hφ hφ0
  have hg := P1183.ext_push o hf
  rw [← sphere_invW hb ho] at hg
  obtain ⟨l, a, hl, ha, htr⟩ := transition hφ hg
  refine ⟨b1, b2, b3, l, a, hl, ha, fun z hz => ?_⟩
  · have hzD : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz.2
    set y := MoT.S05M2.rmap (invW o W) 0 z with hy
    have hyV : pt y ∈ onSphere (invW o W) := ⟨y, hφ.2.mapsTo (hsub hz), rfl⟩
    have h1 := coord_spec hg hyV
    have h2 : f (pt (coord (toPole o ∘ f) y)) = pt (P1183.bk o y) :=
      (toPole o).injective (h1.2.trans (P1183.toPole_bk o (hne z hz)).symm)
    have h3 : coord f (P1183.bk o y) = coord (toPole o ∘ f) y := coord_eq hf h1.1 h2
    refine ⟨h3.trans (htr z hzD), ?_⟩
    show pt (P1183.bk o y) ∈ outer W
    rw [← h2]; exact disc_in hf h1.1

/-- Near the circle the chart lives in a given neighbourhood of the boundary. -/
theorem out_near {f : SphereMap} (hf : Extended f disc (outer W)) (hi : InjOn f (closure disc))
    {O : Set ℂ} (hO : IsOpen O) (hW : closure (points W) ⊆ O) :
    ∃ m : ℕ, ∀ z ∈ points (ann (1 - 1 / ((m : ℝ) + 2))), out o W z ∈ O := by
  obtain ⟨ρ, hq⟩ := collar_of_chart hb hf hi
  obtain ⟨s, -, hs1, hs⟩ := rim_nhds hq hO
    ((frontier_subset_closure.trans isClosed_closure.closure_eq.subset).trans hW)
  obtain ⟨-, -, -, l, a, hl, ha, htr⟩ := out_spec hb ho hf
  have ha0 := norm_nonneg a
  have h1a : 0 < 1 - ‖a‖ := by linarith
  obtain ⟨m, hm⟩ := exists_nat_ge (4 / ((1 - ‖a‖) ^ 2 * (1 - s)))
  have h1s : 0 < 1 - s := by linarith
  have hm0 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  refine ⟨m, fun z hz => ?_⟩
  have hz0 : 0 < ‖z‖ := by
    have h2 : 1 / ((m : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    linarith [hz.1]
  obtain ⟨h1, h2⟩ := htr z ⟨hz0, hz.2⟩
  have h3 : localCoord f (l * diskMob a z) = out o W z := by
    rw [← h1]; exact local_coord hf h2
  have h4 := one_sub_mob hl ha hz.2.le
  have hnu : 1 - ‖a‖ ≤ nu a z := by
    have h5 := norm_sub_norm_le (1 : ℂ) ((starRingEnd ℂ) a * z)
    rw [norm_one, norm_mul, RCLike.norm_conj] at h5
    have h6 : ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hz.2.le ha0
    unfold nu; linarith
  have hr0 : 0 ≤ rho a z := norm_nonneg _
  have hnu0 : 0 < nu a z := h1a.trans_le hnu
  have hgain : gain a z ≤ 1 / (1 - ‖a‖) ^ 2 := by
    unfold gain
    refine div_le_div₀ zero_le_one (by nlinarith) (by positivity) ?_
    calc (1 - ‖a‖) ^ 2 ≤ nu a z ^ 2 := pow_le_pow_left₀ h1a.le hnu 2
      _ ≤ nu a z * (nu a z + rho a z) := by nlinarith
  have hg0 : 0 ≤ gain a z := by
    have h5 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith
    unfold gain; positivity
  have h7 : 1 - ‖z‖ ^ 2 ≤ 2 / ((m : ℝ) + 2) := by
    have h8 := hz.1
    have h9 : 2 / ((m : ℝ) + 2) = 2 * (1 / ((m : ℝ) + 2)) := by ring
    rw [h9]; nlinarith [hz.2]
  have h8 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [hz.2]
  have h9 : 1 - ‖l * diskMob a z‖ < 1 - s := by
    rw [h4]
    calc (1 - ‖z‖ ^ 2) * gain a z ≤ 2 / ((m : ℝ) + 2) * (1 / (1 - ‖a‖) ^ 2) :=
          mul_le_mul h7 hgain hg0 (by positivity)
      _ < 1 - s := by
          rw [div_mul_div_comm, mul_one, div_lt_iff₀ (by positivity)]
          have h10 := (div_le_iff₀ (by positivity)).1 hm
          nlinarith [mul_pos (pow_pos h1a 2) h1s]
  rw [← h3]
  exact hs _ (by linarith) (by rw [← h1]; exact (coord_spec hf h2).1.le)

end
end CriticalFK.P1195

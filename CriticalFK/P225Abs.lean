import CriticalFK.P225Mean
import CriticalFK.P225Region
import CriticalFK.P225Go4
import IGBlueprint.S04Local

/-!
# P225: the observed field in the new coordinate

`abs_cont`: in a bounded region, up to the line, the field of the second word read through the coordinate change has a law equivalent to
the law of the field of the first word (4.1, second clause, for `κ = 4`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib

theorem points_hWin : points hWin = H := rfl

theorem chart_data {f : SphereMap} {R : Region} (hf : Extended f half R) (hp : pole ∉ R) :
    DifferentiableOn ℂ (fun z => value (f (pt z))) H ∧ InjOn (fun z => value (f (pt z))) H := by
  obtain ⟨U, rfl⟩ := exists_window hf hp
  obtain ⟨h1, h2, -⟩ := N49_2Fin.chart_ext hf
  exact ⟨h1, h2.injOn⟩

theorem argOf_sub {a b : ℝ} {z w : ℂ} (hz : ArgOf a z) (hw : ArgOf b w) : ArgOf (a - b) (z / w) := by
  refine ⟨div_ne_zero hz.1 hw.1, ?_⟩
  have e : cis (a - b) = cis a / cis b := by
    unfold cis
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  rw [e, norm_div, Complex.ofReal_div]
  conv_lhs => rw [hz.2, hw.2]
  rw [mul_div_mul_comm]

namespace Chg

variable {φ ψ : SphereMap} {D R : Region} {W : Set ℂ} {J : Set ℝ} (C : Chg φ ψ D R W J)
include C

theorem mv_maps : MapsTo (mv φ ψ W) W H := fun _ hz => (C.pt_mv hz).2

/-- An argument of the derivative. -/
theorem lift_mv : ∃ a, Lift W (mv φ ψ W) a := by
  obtain ⟨hd₁, hi₁⟩ := chart_data C.A C.poleA
  obtain ⟨hd₂, hi₂⟩ := chart_data C.B C.poleB
  obtain ⟨τ₁, h₁⟩ := N31_5Fin.Com.exists_lift_H hd₁ hi₁
  obtain ⟨τ₂, h₂⟩ := N31_5Fin.Com.exists_lift_H hd₂ hi₂
  have hc := C.mv_diff.continuousOn
  refine ⟨fun z => τ₁ z - τ₂ (mv φ ψ W z), (h₁.1.mono C.up).sub (h₂.1.comp hc C.mv_maps), fun z hz => ?_⟩
  have e : ∀ z ∈ W, value (φ (pt z)) = value (ψ (pt (mv φ ψ W z))) := fun z hz => by
    rw [(C.pt_mv hz).1, (C.pre_mem hz).2]
  have hW := C.opn.mem_nhds hz
  have h3 : deriv (fun z => value (φ (pt z))) z = deriv (fun z => value (ψ (pt z))) (mv φ ψ W z) * deriv (mv φ ψ W) z := by
    rw [(Filter.eventuallyEq_of_mem hW e).deriv_eq]
    exact deriv_comp z (h₂ := fun z => value (ψ (pt z))) (hd₂.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (C.mv_maps hz)))
      (C.mv_diff.differentiableAt hW)
  have h4 := h₁.2 z (C.up hz)
  have h5 := h₂.2 _ (C.mv_maps hz)
  have h6 := argOf_sub h4 h5
  rwa [h3, mul_div_cancel_left₀ _ h5.1] at h6

/-- The image leaves every compact set at the line. -/
theorem leaves {x : ℝ} (hx : x ∈ J) {K : Set ℂ} (hK : K ⊆ H) (hKc : IsCompact K) : ∀ᶠ z in 𝓝[H] (x : ℂ), mv φ ψ W z ∉ K := by
  have h1 : IsClosed (pt '' K) := (hKc.image OnePoint.continuous_coe).isClosed
  have h2 : mvS φ ψ W x ∉ pt '' K := fun h => C.not_half hx (image_mono hK h)
  obtain ⟨r, hr, h3, -⟩ := C.nhd x hx
  filter_upwards [(C.lim hx).1.eventually (h1.isOpen_compl.mem_nhds h2),
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr))] with z hz hz' h
  exact hz (by rw [← (C.pt_mv (h3 hz')).1]; exact mem_image_of_mem _ h)

end Chg

theorem hWin_greenian : Greenian hWin :=
  ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩, LQGMetric.zbAdmissible_of_subset_H subset_rfl⟩

/-- **The observed field.** -/
theorem abs_cont {φ ψ : SphereMap} {D R : Region} {O O' : Set ℂ} (hO : IsOpen O) (hO' : IsOpen O') (h0 : (0 : ℂ) ∈ O) (hb : Bornology.IsBounded O)
    (h : closure O ⊆ O') (C : Chg φ ψ D R (Wr O') (Jr O')) {v u : Word} (hDM : Chg.DM φ ψ (Wr O') (Jr O') v u) (hv : v.ordered) :
    Equivalent ((u.field 4).map (pullAdd (win (Wr O)) (mv φ ψ (Wr O')) (fun _ => 0)))
      ((v.field 4).map (restrictField (win (Wr O)))) := by
  obtain ⟨a, ha⟩ := C.lift_mv
  obtain ⟨i1, i2, i3⟩ := inner hO' h
  have hO0 : (0 : ℂ) ∈ O' := h (subset_closure h0)
  have e1 : points (win (Wr O')) = Wr O' := win_eq (Wr_open hO')
  have e2 : points (win (Wr O)) = Wr O := win_eq (Wr_open hO)
  have eH : points hWin = H := rfl
  obtain ⟨r, hr, hr'⟩ := Wr_root hO h0
  have hne : ∀ U : Set ℂ, IsOpen U → (0 : ℂ) ∈ U → (Wr U).Nonempty := fun U hU hU0 => by
    obtain ⟨ρ, hρ, h2⟩ := Wr_root hU hU0
    exact (half_ball_ne le_rfl hρ).mono h2
  let CC : Corridor := ⟨win (Wr O'), win (Wr O), -(r / 2), r / 2, mv φ ψ (Wr O'), a⟩
  have hx0 : ∀ x ∈ Ioo (-r) r, (x : ℂ) ∈ ball (0 : ℂ) r := fun x hx => by
    have h2 : x ∈ Ioo ((0 : ℝ) - r) (0 + r) := by rwa [zero_sub, zero_add]
    have := ball_real.2 h2
    rwa [Complex.ofReal_zero] at this
  have hcon : ∀ x ∈ Ioo (-r) r, x ∈ CC.contacts := fun x hx => by
    show (x : ℂ) ∈ closure (points (win (Wr O)))
    rw [e2]
    refine closure_mono hr' ?_
    rw [inter_comm]
    exact isOpen_ball.inter_closure ⟨hx0 x hx, real_closure_H x⟩
  have hcJ : ∀ x ∈ CC.contacts, x ∈ Jr O' := fun x hx => i3 x (by rw [← e2]; exact hx)
  have hfit : CC.fits hWin := by
    refine ⟨hWin_greenian, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1]; exact ⟨Wr_open hO', hne _ hO' hO0, Wr_pre hO' hO0⟩
    · rw [e1]; exact Wr_sub.trans inter_subset_left
    · rw [e2]; exact ⟨Wr_open hO, hne _ hO h0, Wr_pre hO h0⟩
    · rw [e2]; exact (hb.subset (Wr_sub.trans inter_subset_right)).isCompact_closure
    · rw [e1, e2]; exact i2
    · rw [e1, e2]; exact i1
    · show -(r / 2) ≠ r / 2; linarith
    · exact mem_interior.2 ⟨_, hcon, isOpen_Ioo, by show -r < -(r / 2) ∧ -(r / 2) < r; constructor <;> linarith⟩
    · exact mem_interior.2 ⟨_, hcon, isOpen_Ioo, by show -r < r / 2 ∧ r / 2 < r; constructor <;> linarith⟩
    · rw [e1]; exact C.mv_diff
    · rw [e1]; exact C.mv_inj
    · rw [e1, eH]; exact C.mv_maps
    · rw [e1]; exact ha
    · intro x hx
      obtain ⟨ρ, hρ, h1, h2⟩ := Jr_nhd hO' x (hcJ x hx)
      refine ⟨ρ, hρ, by rw [e1, inter_comm]; exact h1, fun t ht K hK hKc => C.leaves (h2 ht) (by rwa [eH] at hK) hKc⟩
  have hm : CC.matched 4 v (u.mean 4) := fun x hx => by
    obtain ⟨ρ, hρ, h1, h2⟩ := Jr_nhd hO' x (hcJ x hx)
    refine ⟨ρ, hρ, fun t ht => (C.mean_match hDM (h2 ht)).congr fun z => ?_⟩
    rw [P226.chi_four, zero_mul, sub_zero]
  have hhar : Harmonic (points hWin) (u.mean 4) := by rw [eH]; exact (N7_1F.mean_spec 4 u).1
  have := (n4_1 4 (by norm_num)).2 CC hWin v (u.mean 4) hfit hv hhar hm
  unfold Corridor.comparison at this
  have e3 : coordField CC.obs CC.f CC.a (chi 4) (U := hWin) = pullAdd (win (Wr O)) (mv φ ψ (Wr O')) (fun _ => 0) := by
    funext g; exact coordField_four _ _ _ _
  rw [e3] at this
  exact this

end CriticalFK.P225

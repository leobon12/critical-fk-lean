import CriticalFK.S44StatementsMap
import CriticalFK.P112Basic
import CriticalFK.P103Topology
import InteractingSLE.Foundations.Complex.RiemannMap
import IGBlueprint.Lib.N8_2Normal
import IGBlueprint.Lib.N28_2AccessBoundary
import IGBlueprint.Lib.N23_1RadialCover
import IGBlueprint.Lib.N1_1Curve

/-! P461, part 1: the component chart of a Jordan domain is a homeomorphism of the closed disk. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint Complex
open scoped NNReal ENNReal ComplexConjugate
open QuantumZipper.CA (diskMobius)
namespace CriticalFK.P461
open S05

/-- A closed Jordan domain with its Riemann map. -/
structure Jor (U : Set ℂ) (φ : ℂ → ℂ) : Prop where
  cont : ContinuousOn φ (closedBall 0 1)
  inj : InjOn φ (closedBall 0 1)
  diff : DifferentiableOn ℂ φ (ball 0 1)
  img : φ '' ball 0 1 = U

theorem closure_unit : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero

namespace Jor
variable {U : Set ℂ} {φ : ℂ → ℂ}

theorem isOpen (h : Jor U φ) : IsOpen U :=
  h.img ▸ (Lib.N8_2Normal.open_connected_image h.diff (h.inj.mono ball_subset_closedBall)).1

theorem isConnected (h : Jor U φ) : IsConnected U :=
  h.img ▸ (Lib.N8_2Normal.open_connected_image h.diff (h.inj.mono ball_subset_closedBall)).2

theorem closure_eq (h : Jor U φ) : closure U = φ '' closedBall 0 1 := by
  rw [← h.img, ← closure_unit]
  exact (image_closure_of_isCompact (closure_unit ▸ isCompact_closedBall _ _) (closure_unit.symm ▸ h.cont)).symm

theorem frontier_eq (h : Jor U φ) : frontier U = φ '' sphere 0 1 := by
  rw [h.isOpen.frontier_eq, h.closure_eq, ← h.img, ← closedBall_sdiff_ball]
  exact (h.inj.image_sdiff_subset ball_subset_closedBall).symm

theorem isCompact_closure (h : Jor U φ) : IsCompact (closure U) :=
  h.closure_eq ▸ (isCompact_closedBall _ _).image_of_continuousOn h.cont

theorem isJordanCurve (h : Jor U φ) : LQGMetric.JordanMap.IsJordanCurve (frontier U) :=
  ⟨φ, h.cont.mono sphere_subset_closedBall, h.inj.mono sphere_subset_closedBall, h.frontier_eq.symm⟩

theorem isBounded (h : Jor U φ) : Bornology.IsBounded U := h.isCompact_closure.isBounded.subset subset_closure

/-- Change of the parameter by an automorphism of the disk which extends to the closed disk. -/
theorem comp (h : Jor U φ) {m : ℂ → ℂ} (hc : ContinuousOn m (closedBall 0 1)) (hi : InjOn m (closedBall 0 1))
    (hm : MapsTo m (closedBall 0 1) (closedBall 0 1)) (hd : DifferentiableOn ℂ m (ball 0 1))
    (hs : m '' ball 0 1 = ball 0 1) : Jor U (φ ∘ m) :=
  ⟨h.cont.comp hc hm, h.inj.comp hi hm, h.diff.comp hd fun z hz => hs ▸ mem_image_of_mem m hz, by rw [image_comp, hs, h.img]⟩

end Jor

theorem mob_closed {a : ℂ} (ha : ‖a‖ < 1) : MapsTo (diskMobius a) (closedBall 0 1) (closedBall 0 1) := by
  rw [← closure_unit]
  refine MapsTo.closure_of_continuousOn (fun z hz => QuantumZipper.CA.diskMobius_mem_ball ha hz) ?_
  rw [closure_unit]
  exact (QuantumZipper.CA.differentiableOn_diskMobius ha).continuousOn

theorem Jor.mob {U : Set ℂ} {φ : ℂ → ℂ} (h : Jor U φ) {a : ℂ} (ha : ‖a‖ < 1) : Jor U (φ ∘ diskMobius a) := by
  refine h.comp (QuantumZipper.CA.differentiableOn_diskMobius ha).continuousOn ?_ (mob_closed ha)
    ((QuantumZipper.CA.differentiableOn_diskMobius ha).mono ball_subset_closedBall)
    (InteractingSLE.isConformalBijection_diskMobius (mem_ball_zero_iff.2 ha)).2.image_eq
  intro z hz w hw hzw
  rw [← QuantumZipper.CA.diskMobius_neg_diskMobius ha (mem_closedBall_zero_iff.1 hz), hzw,
    QuantumZipper.CA.diskMobius_neg_diskMobius ha (mem_closedBall_zero_iff.1 hw)]

theorem Jor.rot {U : Set ℂ} {φ : ℂ → ℂ} (h : Jor U φ) {u : ℂ} (hu : ‖u‖ = 1) : Jor U (fun z => φ (u * z)) := by
  refine h.comp (m := fun z => u * z) (by fun_prop) ?_ ?_ (by fun_prop)
    (InteractingSLE.isConformalBijection_const_mul_ball hu).2.image_eq
  · intro z _ w _ hzw
    exact mul_left_cancel₀ (fun h0 => by simp [h0] at hu) hzw
  · intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    rwa [norm_mul, hu, one_mul]

theorem rational_dense {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) : ∃ n, rationalPoint n ∈ U := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show z.re < z.re + ε / 2 by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show z.im < z.im + ε / 2 by linarith)
  refine ⟨Encodable.encode (p, q), he ?_⟩
  have e : rationalPoint (Encodable.encode (p, q)) = ((p : ℝ) : ℂ) + ((q : ℝ) : ℂ) * I := by
    simp [rationalPoint]
  rw [e, mem_ball, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  have h1 : (((p : ℝ) : ℂ) + ((q : ℝ) : ℂ) * I - z).re = p - z.re := by simp
  have h2 : (((p : ℝ) : ℂ) + ((q : ℝ) : ℂ) * I - z).im = q - z.im := by simp
  rw [h1, h2, abs_of_pos (by linarith), abs_of_pos (by linarith)]
  linarith

theorem firstProbe_mem {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) : rationalPoint (firstProbe U) ∈ U := by
  classical
  have h := rational_dense hU hne
  unfold firstProbe
  rw [dite_eq_left h]
  exact Nat.find_spec h

/-- **The component chart of a Jordan domain** is its Riemann map with the boundary values. -/
theorem jor_componentChart {U : Set ℂ} {φ : ℂ → ℂ} (h : Jor U φ) : Jor U (componentChart U) := by
  have hp := firstProbe_mem h.isOpen h.isConnected.nonempty
  set p := rationalPoint (firstProbe U) with hpdef
  obtain ⟨z0, hz0, hz0p⟩ : p ∈ φ '' ball 0 1 := h.img ▸ hp
  have hn : ‖-z0‖ < 1 := by rw [norm_neg]; exact mem_ball_zero_iff.1 hz0
  have h1 := h.mob hn
  obtain ⟨u, hu, hder⟩ := Lib.N8_2Normal.exists_rotation h1.diff (h1.inj.mono ball_subset_closedBall)
  have h2 := h1.rot hu
  set ψ : ℂ → ℂ := fun z => (φ ∘ diskMobius (-z0)) (u * z) with hψ
  have h20 : ψ 0 = p := by simp [hψ, diskMobius, hz0p]
  have hex : ∃ f : ℂ → ℂ, IsComponentChart U f ∧ f 0 = p ∧ (deriv f 0).im = 0 ∧ 0 < (deriv f 0).re :=
    ⟨ψ, ⟨h2.diff, by rw [← h2.img]; exact (h2.inj.mono ball_subset_closedBall).bijOn_image⟩, h20,
      ((Complex.pos_iff.1 hder).2).symm, (Complex.pos_iff.1 hder).1⟩
  unfold componentChart
  rw [dite_eq_left hex]
  obtain ⟨hf, hf0, -, -⟩ := hex.choose_spec
  set f := hex.choose
  -- `f = ψ ∘ rotation`
  have hψi : InjOn ψ (ball 0 1) := h2.inj.mono ball_subset_closedBall
  set g : ℂ → ℂ := Function.invFunOn ψ (ball 0 1) ∘ f with hg
  have hfm : MapsTo f (ball 0 1) (ψ '' ball 0 1) := h2.img.symm ▸ hf.2.mapsTo
  have hgs : ∀ z ∈ ball (0 : ℂ) 1, g z ∈ ball (0 : ℂ) 1 ∧ ψ (g z) = f z := fun z hz =>
    ⟨Function.invFunOn_mem (hfm hz), Function.invFunOn_eq (hfm hz)⟩
  have hgd : DifferentiableOn ℂ g (ball 0 1) := (Lib.N28_2.differentiableOn_invFunOn_ball h2.diff hψi).comp hf.1 hfm
  have hgb : BijOn g (ball 0 1) (ball 0 1) := by
    refine ⟨fun z hz => (hgs z hz).1, fun z hz w hw hzw => hf.2.injOn hz hw ?_, fun w hw => ?_⟩
    · rw [← (hgs z hz).2, ← (hgs w hw).2, hzw]
    · obtain ⟨z, hz, hzw⟩ := hf.2.surjOn (h2.img ▸ mem_image_of_mem ψ hw)
      exact ⟨z, hz, hψi (hgs z hz).1 hw ((hgs z hz).2.trans hzw)⟩
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg0 : g 0 = 0 := hψi (hgs 0 h00).1 h00 (by rw [(hgs 0 h00).2, hf0, h20])
  obtain ⟨v, hv, hrot⟩ := QuantumZipper.CA.exists_rotation_of_bijOn_ball hgd hgb hg0
  have h3 := h2.rot hv
  have hfe : EqOn (fun z => ψ (v * z)) f IGBlueprint.D := fun z hz => by
    show ψ (v * z) = f z
    rw [← (hgs z hz).2, hrot hz]
  have he := P103.radial_eq h3.cont hfe
  exact ⟨h3.cont.congr he, h3.inj.congr he.symm, h3.diff.congr (he.mono ball_subset_closedBall),
    by rw [(he.mono ball_subset_closedBall).image_eq, h3.img]⟩

/-- A bounded Jordan window with its Riemann map. -/
theorem exists_jor (U : Window) (hU : S10.IsJordanWindow U) : ∃ φ, Jor (points U) φ := by
  obtain ⟨F, hF, hFi⟩ := hU.1
  have hcl : closure disc = pt '' closedBall 0 1 := by
    change closure (pt '' ball (0 : ℂ) 1) = _
    rw [← closure_unit]
    exact (image_closure_of_isCompact (closure_unit ▸ isCompact_closedBall _ _) OnePoint.continuous_coe.continuousOn).symm
  have hm : ∀ z ∈ closedBall (0 : ℂ) 1, pt z ∈ closure disc := fun z hz => hcl ▸ mem_image_of_mem pt hz
  have hg : ContinuousOn (F ∘ pt) (closedBall 0 1) := hF.2.comp OnePoint.continuous_coe.continuousOn hm
  have him : (F ∘ pt) '' ball 0 1 = pt '' points U := by
    rw [image_comp]
    exact hF.1.2.2.1.image_eq
  have hclosed : IsClosed (pt '' closure (points U)) :=
    ((isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hU.2.closure⟩).image OnePoint.continuous_coe).isClosed
  have hsub : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ w, F (pt z) = pt w := fun z hz => by
    have h1 : (F ∘ pt) z ∈ closure ((F ∘ pt) '' ball 0 1) :=
      ContinuousOn.image_closure (closure_unit.symm ▸ hg) (mem_image_of_mem _ (closure_unit.symm ▸ hz))
    rw [him] at h1
    obtain ⟨w, -, hw⟩ := closure_minimal (image_mono subset_closure) hclosed h1
    exact ⟨w, hw.symm⟩
  have hval : ∀ z ∈ closedBall (0 : ℂ) 1, F (pt z) = pt (value (F (pt z))) := fun z hz => by
    obtain ⟨w, hw⟩ := hsub z hz
    rw [hw]; rfl
  refine ⟨value ∘ F ∘ pt, fun z hz => ?_, fun z hz w hw hzw => ?_, fun z hz => ?_, ?_⟩
  · have hv : ContinuousAt value ((F ∘ pt) z) := by
      rw [Function.comp_apply, hval z hz]
      exact Lib.N1_1.continuousAt_value _
    exact hv.comp_continuousWithinAt (hg z hz)
  · have : F (pt z) = F (pt w) := by rw [hval z hz, hval w hw]; exact congrArg pt hzw
    exact OnePoint.coe_injective (hFi (hm z hz) (hm w hw) this)
  · have hz' := ball_subset_closedBall hz
    refine (hF.1.2.2.2.2 z (mem_image_of_mem pt hz) ?_).differentiableWithinAt
    rw [hval z hz']
    exact OnePoint.coe_ne_infty _
  · rw [image_comp, him, ← image_comp]
    exact image_id _

end CriticalFK.P461

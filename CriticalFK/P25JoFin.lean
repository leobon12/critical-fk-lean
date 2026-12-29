import CriticalFK.P25JoStr
import CriticalFK.P25Exist

/-! P25: for the two values `-2λ` and `2λ` every cell is a Jordan domain. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open SupercriticalConformalCovariance (IsConformalBijection)
open CriticalFK.P431 (trunk trunk_legal)
open scoped ENNReal Classical
namespace CriticalFK.P25
attribute [-instance] IGBlueprint.curveTopology
open S10

section
variable {φ : ℂ → ℂ} {U : Window} (hφ : IsConformalBijection φ (points hWin) (points U))
include hφ

/-- A cell which does not touch the boundary is a Jordan domain, also in the domain `U`. -/
theorem jd_cell {g : SphereMap} (hg : Gd g) (hcl : MapsTo g (closure half) half) :
    JordanDisk (IGBlueprint.pt '' (φ '' V g)) := by
  have hv : ∀ z ∈ closure half, value (g z) ∈ H ∧ g z = IGBlueprint.pt (value (g z)) := fun z hz => by
    obtain ⟨y, hy, e⟩ := hcl hz
    rw [← e]; exact ⟨hy, rfl⟩
  have hc : ContinuousOn (fun z => value (g z)) (closure half) := fun z hz => by
    have h1 : ContinuousAt value (g z) := by
      rw [(hv z hz).2]; exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact h1.comp_continuousWithinAt (hg.cont z hz)
  have hφc : ContinuousOn φ H := hφ.1.continuousOn
  set f : SphereMap := fun z => IGBlueprint.pt (φ (value (g z))) with hf
  have hfc : ContinuousOn f (closure half) :=
    OnePoint.continuous_coe.comp_continuousOn (hφc.comp hc fun z hz => (hv z hz).1)
  have hfi : InjOn f (closure half) := fun a ha b hb e => by
    have h1 := hφ.2.injOn (hv a ha).1 (hv b hb).1 (OnePoint.coe_injective e)
    exact hg.inj ha hb (by rw [(hv a ha).2, (hv b hb).2, h1])
  have him : f '' half = IGBlueprint.pt '' (φ '' V g) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hR : IsRegion half := HydroBdry.isRegion_half'
  have hT : IsRegion (IGBlueprint.pt '' (φ '' V g)) := by
    refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_, ?_⟩
    · exact Disc.isOpen_image hg.V_open (hφ.1.mono hg.V_sub) (hφ.2.injOn.mono hg.V_sub)
    · rw [← him]; exact hR.2.image f (hfc.mono subset_closure)
  have hE : Extended f half (IGBlueprint.pt '' (φ '' V g)) := by
    refine ⟨⟨hR, hT, ⟨fun z hz => him ▸ mem_image_of_mem f hz, hfi.mono subset_closure, him.symm.subset⟩,
      hfc.mono subset_closure, fun z hz _ => ?_⟩, hfc⟩
    obtain ⟨z', hz', e⟩ := hz
    obtain rfl : z' = z := OnePoint.coe_injective e
    have h1 : DifferentiableAt ℂ (localCoord g) z' := hg.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz')
    have h2 : DifferentiableAt ℂ φ (localCoord g z') :=
      hφ.1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hg.coe hz').1)
    exact h2.comp z' h1
  refine ⟨f ∘ HydroBdry.T.symm, N46_2Fin.disc_ext hE, fun a ha b hb e => ?_⟩
  have h : ∀ {a : Sph}, a ∈ closure disc → HydroBdry.T.symm a ∈ closure half := fun {a} ha => by
    rw [← HydroBdry.T_image_half, ← HydroBdry.T.image_closure] at ha
    obtain ⟨w, hw, rfl⟩ := ha
    rw [Homeomorph.symm_apply_apply]; exact hw
  exact HydroBdry.T.symm.injective (hfi (h ha) (h hb) e)

variable (hU : BoundedDisk U)
include hU

/-- **No final cell touches the boundary of the half-plane.** -/
theorem no_touch {F : Fld U → Layer} (hF : TwoValuedMap U 0 p4.a p4.b F) : ∀ᵐ ω ∂(T0 p4).P, ∀ ν,
    (T0 p4).bd (Typed.Nf p4 (ty0 p4)) ω ν → MapsTo ((T0 p4).ch ν ω) (closure half) half := by
  have h1 : ∀ (t : ℝ) {w : ℂ}, w ∈ H → uT p4 (bh .left t) w = 0 := fun t w hw => by
    have key : ∀ (t : ℝ) {v : ℂ}, v ∈ H → v - ((Side.left.sign * t : ℝ) : ℂ) ∈ H := fun t v hv => by
      show 0 < (v - ((Side.left.sign * t : ℝ) : ℂ)).im
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hv
    have h0 : ∀ {v : ℂ}, v ∈ H → uT p4 (bh .left 0) v = 0 := fun {v} hv => by
      have hv' : v + ((Side.left.sign * 1 : ℝ) : ℂ) ∈ H := by
        show 0 < (v + ((Side.left.sign * 1 : ℝ) : ℂ)).im
        rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hv
      have := uT_shift hφ p4_ht0 hU .left 1 hv'
      rw [add_sub_cancel_right] at this
      rw [this]; exact uT_zero hφ hU hF hv'
    rw [← uT_shift hφ p4_ht0 hU .left t hw]; exact h0 (key t hw)
  have h2 : ∀ᵐ ω ∂(T0 p4).P, ∀ (k n : ℕ), rationalPoint n ∈ H →
      ω ∉ (T0 p4).ts (Typed.Nf p4 (ty0 p4)) (bh .left (-(k : ℝ))) (rationalPoint n) := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun n => ?_
    by_cases hn : rationalPoint n ∈ H
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h1 (-(k : ℝ)) hn)] with ω hω _ using hω
    · exact ae_of_all _ fun ω h => absurd h hn
  filter_upwards [h2] with ω hω ν hν z hz
  have hg := (T0_ok p4).gd ν ω
  have hne : (V ((T0 p4).ch ν ω)).Nonempty := ⟨_, Complex.I, by show (0 : ℝ) < Complex.I.im; simp, rfl⟩
  obtain ⟨n, hn⟩ := P202.denseRange_rationalPoint.exists_mem_open hg.V_open hne
  have hcl : (T0 p4).ch ν ω z ∈ closure ((T0 p4).cs ν ω) := hg.cont.image_closure ⟨z, hz, rfl⟩
  have hno : ∀ k : ℕ, (T0 p4).ch ν ω z ∉ bh .left (-(k : ℝ)) := fun k hk =>
    hω k n (hg.V_sub hn) ⟨ν, hν, hn, _, hcl, hk⟩
  have hreal : ∀ x : ℝ, (T0 p4).ch ν ω z ≠ realPt x := fun x e => by
    obtain ⟨k, hk⟩ := exists_nat_ge x
    refine hno k ?_
    rw [e, mem_bh]
    show -(k : ℝ) ≤ (-1 : ℝ) * x
    linarith
  rcases cl_cases .left (hg.maps_cl hz) with a | a | a | ⟨x, -, a⟩ | ⟨x, -, a⟩
  · exact a
  · exact absurd (a ▸ pole_bh .left (-((0 : ℕ) : ℝ))) (hno 0)
  · exact absurd (a.trans (congrArg IGBlueprint.pt (by simp : (0 : ℂ) = ((0 : ℝ) : ℂ)))) (hreal 0)
  · exact absurd a (hreal x)
  · exact absurd a (hreal x)

end

/-- **For `a = b = 2λ` every cell is a Jordan domain.** -/
theorem jordan (U : Window) (hU : BoundedDisk U) (c : ℝ) (F : Fld U → Layer)
    (hF : TwoValuedMap U c (2 * heightGap) (2 * heightGap) F) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ n, CellIndex U (F h) n →
      JordanDisk (onSphere (cell U (F h) n)) := by
  obtain ⟨φ, hφ⟩ := exists_chart hU
  obtain ⟨F0, hF0⟩ := exists_twoValuedMap U hU 0 p4.a p4.b p4.ha p4.hb p4.hab
  have hF' : TwoValuedMap U c p4.a p4.b F := hF
  have h1 := (T0_gt p4_ht0).ae_eq hφ hU hF' (P := fun _ A => ∀ n, CellIndex U A n →
    JordanDisk (onSphere (cell U A n))) (fun _ A A' hA h n hn => by
      have := h n ((cell_congr hA n).1.2 hn)
      rwa [(cell_congr hA n).2] at this) (by
    filter_upwards [no_touch hφ hU hF0] with ω hω n hn
    obtain ⟨ν, hν, e, -⟩ := layer_cell hφ (T0_ok p4) _ ω c hn
    show JordanDisk (IGBlueprint.pt '' points _)
    rw [e]
    exact jd_cell hφ ((T0_ok p4).gd ν ω) (hω ν hν))
  have i1 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have i2 : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  rw [← (T0_gt p4_ht0).law_eq hφ hU hF']
  have hPG : IsFiniteMeasure (trunk.field 4) := by
    obtain ⟨Q, hQ, -, q2, -⟩ := (T0_gt p4_ht0).joint hφ hU hF'
    rw [← q2]; infer_instance
  exact ae_map_of_ae (measurable_fU hφ c) h1

end CriticalFK.P25

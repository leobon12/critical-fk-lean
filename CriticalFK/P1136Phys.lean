import CriticalFK.P1136Geo
import CriticalFK.P1098Interfaces
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Lib.N4_6FieldCompose
import InteractingSLE.Foundations.Topology.SimplyConnected

/-! P1136: geometry and harmonic mean of the surviving side in the plane. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open SupercriticalConformalCovariance.Reversal
open scoped Classical ENNReal
namespace CriticalFK.P1136
open IGBlueprint.Lib S10

variable {U W V : Window} {f : ℂ → ℂ}

theorem points_img' (hf : IsConformalBijection f (points hWin) (points W)) (hV : V ≤ hWin) :
    points (img f V) = f '' points V := by
  rw [points_img hf, inter_eq_left.2 (show points V ⊆ H from hV)]

theorem img_connected (hf : IsConformalBijection f (points hWin) (points W)) (hV : V ≤ hWin)
    (hc : IsConnected (points V)) : IsConnected (points (img f V)) := by
  rw [points_img' hf hV]
  exact hc.image _ (hf.1.continuousOn.mono hV)

theorem img_cells (hf : IsConformalBijection f (points hWin) (points W)) (hV : V ≤ hWin)
    (hc : IsConnected (points V)) (hs : IsSimplyConnected (points V)) :
    ∀ y ∈ points (img f V), IsSimplyConnected (connectedComponentIn (points (img f V)) y) := by
  intro y hy
  have h1 := img_connected hf hV hc
  rw [h1.isPreconnected.connectedComponentIn hy]
  refine InteractingSLE.isSimplyConnected_of_isConformalBijection V.isOpen (φ := f) ⟨hf.1.mono hV, ?_⟩ hs
  rw [points_img' hf hV]
  exact (hf.2.injOn.mono hV).bijOn_image

/-- The inverse chart. -/
def inv (f : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn f (hWin : Set ℂ)

theorem inv_apply (hf : IsConformalBijection f (points hWin) (points W)) {x : ℂ} (hx : x ∈ H) :
    inv f (f x) = x := hf.2.injOn.leftInvOn_invFunOn hx

/-- The harmonic mean of the surviving side. -/
def vnew (f : ℂ → ℂ) (v : ℂ → ℝ) (σ : ℝ) (w : ℂ) : ℝ :=
  v w + σ * (2 * heightGap - P25.two 0 (2 * heightGap) (inv f w))

theorem harmonic_two (L R : ℝ) : Harmonic (points hWin) (P25.two L R) :=
  (P25.two_ext L R).1

theorem harmonic_vnew (hf : IsConformalBijection f (points hWin) (points W)) {v : ℂ → ℝ}
    (hv : Harmonic (points W) v) (σ : ℝ) : Harmonic (points (img f V)) (vnew f v σ) := by
  intro w hw
  have hwW : w ∈ points W := img_le hf V hw
  have hi := inverse_conformal (U := hWin) (V := W) hf
  have h1 : AnalyticAt ℂ (inv f) w := hi.1.analyticAt (W.isOpen.mem_nhds hwW)
  have hwH : inv f w ∈ points hWin := hi.2.mapsTo hwW
  have h2 : InnerProductSpace.HarmonicAt (P25.two 0 (2 * heightGap) ∘ inv f) w :=
    N4_1.harmonicAt_comp (harmonic_two _ _ _ hwH) h1
  have h3 : InnerProductSpace.HarmonicAt (fun _ : ℂ => 2 * heightGap) w :=
    InnerProductSpace.harmonicAt_const _
  exact (hv w hwW).add ((h3.sub h2).const_smul (c := σ))

/-- The mean of the new record on the surviving side. -/
theorem mean_vnew (hW : W ≤ U) (hf : IsConformalBijection f (points hWin) (points W))
    (hV : V ≤ hWin) {v : ℂ → ℝ} (hv : Harmonic (points W) v) {σ : ℝ} {g M : Fld U} {g' : HField}
    (hg : ∀ φ : Test U, tsupport φ ⊆ points W → g φ = ∫ z, v z * φ z)
    (hg' : ∀ ψ : HTest, tsupport ψ ⊆ points V → g' ψ = ∫ z, (2 * heightGap) * ψ z)
    (hM : ∀ ψ : HTest, M (up U hf ψ) =
      g (up U hf ψ) + σ * (g' ψ - ∫ z, P25.two 0 (2 * heightGap) z * ψ z))
    (φ : Test U) (hφ : tsupport φ ⊆ points (img f V)) : M φ = ∫ z, vnew f v σ z * φ z := by
  have hφW : tsupport φ ⊆ points W := hφ.trans (img_le hf V)
  obtain ⟨ψ, rfl, hψ⟩ := exists_up hW hf φ hφW
  have hψV : tsupport ψ ⊆ points V := fun x hx => by
    have h1 := hφ (hψ hx).2
    rw [points_img' hf hV] at h1
    obtain ⟨x', hx', he⟩ := h1
    exact hf.2.injOn (hV hx') (hψ hx).1 he ▸ hx'
  rw [hM, hg _ hφW, hg' _ hψV, integral_up hW hf, integral_up hW hf]
  have hvc : ContinuousOn (fun x => v (f x)) (points hWin) :=
    (show ContinuousOn v (points W) from fun z hz => (hv z hz).1.continuousAt.continuousWithinAt).comp
      hf.1.continuousOn hf.2.mapsTo
  have i1 := N4_6FieldCompose.integrable_mul_test hvc ψ
  have i2 := N4_6FieldCompose.integrable_mul_test (U := hWin) (a := fun _ => 2 * heightGap)
    continuousOn_const ψ
  have i3 := N4_6FieldCompose.integrable_mul_test (U := hWin) (P25.continuousOn_two 0 (2 * heightGap)) ψ
  have i4 : Integrable (fun z => σ * (2 * heightGap * ψ z - P25.two 0 (2 * heightGap) z * ψ z)) volume :=
    (i2.sub i3).const_mul σ
  rw [← integral_sub i2 i3, ← integral_const_mul, ← integral_add i1 i4]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change _ = (v (f x) + σ * (2 * heightGap - P25.two 0 (2 * heightGap) (inv f (f x)))) * ψ x
  by_cases hx : x ∈ H
  · rw [inv_apply hf hx]; ring
  · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (ψ.tsupport_subset h)
    simp [h0]

/-- The bound on the surviving side. -/
theorem bound_vnew (hf : IsConformalBijection f (points hWin) (points W)) {v e : ℂ → ℝ} {σ c : ℝ}
    (hσ : σ ^ 2 = 1) (hs : ∀ z ∈ H, 0 ≤ e z ∧
      σ * (v (f z) - c) = P25.two 0 (2 * heightGap) z + e z) :
    ∀ y ∈ points (img f V), 2 * heightGap ≤ σ * (vnew f v σ y - c) := by
  intro y hy
  rw [points_img hf] at hy
  obtain ⟨x, ⟨-, hx⟩, rfl⟩ := hy
  obtain ⟨h1, h2⟩ := hs x hx
  unfold vnew
  rw [inv_apply hf hx]
  have h3 : σ * (v (f x) + σ * (2 * heightGap - P25.two 0 (2 * heightGap) x) - c) =
      σ * (v (f x) - c) + σ ^ 2 * (2 * heightGap - P25.two 0 (2 * heightGap) x) := by ring
  rw [h3, h2, hσ]; linarith

end CriticalFK.P1136
